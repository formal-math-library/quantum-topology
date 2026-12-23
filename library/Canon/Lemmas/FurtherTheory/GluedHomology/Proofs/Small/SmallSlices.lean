import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.HomologyTheories.Proofs.Small.SiftedRetract
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Small.MemberSlices

/-!
# A small full part of the disks over a manifold

The disjoint unions of finitely many copies of `ℝ^n` have a small set of representatives up to
homeomorphism.  As the projection of a slice is a right fibration, every object of the disks over
a manifold is equivalent to one over a representative, and the full part on these objects is
small, right anodyne and a retract.

## Main results

* `FurtherTheory.GluedHomology.exists_small_diskRepresentatives`
* `FurtherTheory.GluedHomology.exists_equivalenceEdge_of_iso`
* `FurtherTheory.GluedHomology.exists_small_retract_memberSlice`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve HomologyTheories
open SSet.overVertex (forget)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- Homeomorphic manifolds of a class are isomorphic. -/
theorem Mfld.nonempty_iso {M N : Mfld P} (e : M ≃ₜ N) : Nonempty (M ≅ N) :=
  ⟨{ hom := ⟨⟨e, e.continuous⟩, e.isEmbedding⟩
     inv := ⟨⟨e.symm, e.symm.continuous⟩, e.symm.isEmbedding⟩
     hom_inv_id := Mfld.Hom.ext e.symm_apply_apply
     inv_hom_id := Mfld.Hom.ext e.apply_symm_apply }⟩

variable (P) in
/-- The disjoint unions of finitely many copies of `ℝ^n` among the manifolds of a class have a
small set of representatives up to isomorphism. -/
theorem exists_small_diskRepresentatives :
    ∃ (ι : Type u) (S : ι → Mfld P), (∀ i, (S i).IsDiskUnion) ∧
      ∀ D : Mfld P, D.IsDiskUnion → ∃ i, Nonempty (S i ≅ D) := by
  let T := {m : ℕ // ∃ D : Mfld P, Nonempty ((D : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))}
  refine ⟨ULift.{u} T, fun i => i.down.2.choose, fun i => ⟨_, i.down.2.choose_spec⟩,
    fun D hD => ?_⟩
  obtain ⟨m, hm⟩ := hD
  let i : T := ⟨m, D, hm⟩
  exact ⟨⟨i⟩, Mfld.nonempty_iso (i.2.choose_spec.some.trans hm.some.symm)⟩

/-- The edge of an isomorphism of manifolds is an equivalence in the underlying ∞-category. -/
theorem exists_equivalenceEdge_of_iso {A B : Mfld P} (e : A ≅ B) :
    ∃ f : SSet.Edge (mfldVertex A) (mfldVertex B), SSet.IsEquivalenceEdge_o f := by
  let N := ofNerveUnderlying (U := Mfld.forget P) (hC := Mfld.continuous_comp)
    fun _ _ => Mfld.injective_forget_map
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 A)).2 e.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 B)).2 e.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  let I : (nerve.edgeMk e.hom).InvStruct := ⟨nerve.edgeMk e.inv, h₁, h₂⟩
  exact ⟨SSet.Edge.mk ((nerve.edgeMk e.hom).map N).edge ((nerve.edgeMk e.hom).map N).src_eq
    ((nerve.edgeMk e.hom).map N).tgt_eq, SSet.isEquivalenceEdge_of_edge_eq rfl ⟨I.map N⟩⟩

/-- The disks over a manifold have a small part whose inclusion is right anodyne and has a
retraction. -/
theorem exists_small_retract_memberSlice (M : Mfld P) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (memberSlice M : SSet.{u + 1}))
      (r : (memberSlice M : SSet.{u + 1}) ⟶ K),
      (∀ m, Small.{u} (K.obj m)) ∧ SSet.rightAnodyne i ∧ i ≫ r = 𝟙 K := by
  obtain ⟨ι, S, hS, hrep⟩ := exists_small_diskRepresentatives P
  let U : SSet.{u + 1} := underlying (MfldOp.proj P)
  let p : SSet.overVertex (mfldVertex M) ⟶ U := forget (mfldVertex M)
  have : SSet.InnerFibration (MfldOp.proj P) :=
    (isSymmetricMonoidal_proj P).isCoCartesianFibration.1
  have : SSet.Quasicategory U := quasicategory_fibre _ _
  have := SSet.quasicategory_overVertex (X := U) (mfldVertex M)
  let R := fun v : (SSet.overVertex (mfldVertex M)) _⦋0⦌ => IsDiskVertex P (p.app _ v).1
  have hfull : memberSlice M = (SSet.overVertex (mfldVertex M)).fullSubcomplex_o R := by
    rw [memberSlice, disksPart, ← fullSubcomplex_isDiskVertex, SSet.preimage_fullSubcomplex,
      SSet.preimage_fullSubcomplex]
    rfl
  rw [hfull]
  let W : SSet.{u + 1} := (SSet.overVertex (mfldVertex M)).fullSubcomplex_o R
  have : SSet.Quasicategory W := SSet.quasicategory_fullSubcomplex _
  let Q : W _⦋0⦌ → Prop := fun v => ∃ i, p.app _ v.1 = mfldVertex (S i)
  have hQ : ∀ v, ∃ (w : W _⦋0⦌) (e : SSet.Edge v w), Q w ∧ SSet.IsEquivalenceEdge_o e := by
    intro v
    obtain ⟨D, hD⟩ := exists_eq_mfldVertex (p.app _ v.1)
    have hD' : D.IsDiskUnion := by
      have h : IsDiskVertex P (p.app _ v.1).1 := SSet.prop_of_mem_fullSubcomplex v.2
      rw [hD] at h
      exact h (0 : Fin 1)
    obtain ⟨i, ⟨f⟩⟩ := hrep D hD'
    obtain ⟨e₀, he₀⟩ := exists_equivalenceEdge_of_iso f
    let e₁ : SSet.Edge (mfldVertex (S i)) (p.app _ v.1) :=
      SSet.Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans hD.symm)
    have he₁ : SSet.IsEquivalenceEdge_o e₁ :=
      SSet.isEquivalenceEdge_of_edge_eq (e := e₀) (e' := e₁) rfl he₀
    have hr := SSet.isRightFibration_overVertex_forget (X := U) (mfldVertex M)
    obtain ⟨z, e, he⟩ := hr.exists_edge_lift_tgt v.1 e₁
    obtain ⟨I⟩ := hr.isEquivalenceEdge_of_map e
      (SSet.isEquivalenceEdge_of_edge_eq (e := e₁) (e' := e.map p) he.symm he₁)
    have hz : p.app _ z = mfldVertex (S i) :=
      (e.map p).src_eq.symm.trans ((congrArg (U.δ 1) he).trans e₁.src_eq)
    have hzR : R z := (congrArg (fun w : U _⦋0⦌ => IsDiskVertex P w.1) hz).mpr fun _ => hS i
    let w : W _⦋0⦌ := ⟨z, SSet.mem_fullSubcomplex_of_prop hzR⟩
    obtain ⟨g, hg⟩ := SSet.exists_edge_fullSubcomplex (x := v) (y := w) I.inv
    refine ⟨w, g, ⟨i, hz⟩, SSet.isEquivalenceEdge_fullSubcomplex g ?_⟩
    exact SSet.isEquivalenceEdge_of_edge_eq (e := I.inv) hg.symm
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  obtain ⟨r, hr⟩ := exists_retraction_fullSubcomplex hQ
  refine ⟨W.fullSubcomplex_o Q, _, r, fun m => ?_, SSet.rightAnodyne_fullSubcomplex_ι hQ, hr⟩
  refine CoherentNerve.small_of_forall_obj_mem
    (C := Fam (Mfld.forget P) Mfld.continuous_comp)
    (m := op ⦋m.unop.len + 1⦌) (ι := Option ι)
    (fun o => Fam.singleObj _ _ (o.elim M S)) (fun t => t.1.1.1.1)
    (fun t t' e => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))) fun t a => ?_
  induction a using Fin.lastCases with
  | last => exact ⟨none, (congrArg (fun z : U _⦋0⦌ => family z.1) t.1.1.2).symm⟩
  | cast a =>
    obtain ⟨i, hi⟩ := t.2 a
    exact ⟨some i, (congrArg (fun z : U _⦋0⦌ => family z.1) hi).symm⟩

end FurtherTheory.GluedHomology
