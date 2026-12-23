/-
Theories with the same closed coloured graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Composite
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.Part
import Canon.Lemmas.FurtherTheory.HQFT.MappingCylinder
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Uniqueness

/-!
# Theories with the same closed coloured graphs

Two theories whose spaces are spanned by vectors of coloured graphs are isomorphic if these vectors
follow cobordisms and disjoint unions and have the same values on closed connected graphs.

## Main results

* `FurtherTheory.GraphHQFT.IsSpanning.unitIso_eq`: the vectors have the same values on all closed
  graphs.
* `FurtherTheory.GraphHQFT.IsSpanning.exists_hom_bijective`: the theories are isomorphic.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {H H' : HQFT.{0} X x 2 k} {v : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N → H.space N}
  {v' : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N → H'.space N}

/-- Vectors that follow cobordisms follow X-homeomorphisms: a mapping cylinder is glued on. -/
theorem exists_eq_act
    (hglue : ∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
      (Q : ColouredFilling S φ W.xBase₁), ColouredFilling.Glued W P Q → v Q = H.τ W (v P))
    (hglue' : ∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
      (Q : ColouredFilling S φ W.xBase₁), ColouredFilling.Glued W P Q → v' Q = H'.τ W (v' P))
    {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (P : ColouredFilling S φ M) :
    ∃ Q : ColouredFilling S φ N, v Q = H.act f (v P) ∧ v' Q = H'.act f (v' P) := by
  let W := FurtherTheory.mappingCylinder f
  let e := FurtherTheory.mappingCylinderEnd f
  have hW : ∀ (H : HQFT.{0} X x 2 k) (a : H.space M), H.act e (H.τ W a) = H.act f a := by
    intro H a
    have h₁ := LinearMap.congr_fun (H.τ_cylinder (FurtherTheory.mappingCylinderData f)) a
    have h₂ := act_eq_refl H (XManifold.XHomeomorph.refl M) (fun _ => rfl) a
    have h₃ := LinearEquiv.congr_fun (H.act_comp (f.trans e.symm) e f fun m => rfl) a
    refine Eq.trans ?_ h₃.symm
    exact congrArg (H.act e) ((congrArg (H.τ W) h₂).symm.trans h₁)
  -- the end of the mapping cylinder is `N`, its map given in another way
  have key : ∀ (c : C(N.M, X)) (hb : ∀ p ∈ N.basepoints, c p = x) (_ : c = N.charMap)
      (e : (XManifold.mk N.toPointedClosedManifold c hb).XHomeomorph N)
      (_ : ∀ m, e.toDiffeomorph m = m)
      (Q : ColouredFilling S φ (XManifold.mk N.toPointedClosedManifold c hb)),
      ∃ Q' : ColouredFilling S φ N, v Q' = H.act e (v Q) ∧ v' Q' = H'.act e (v' Q) := by
    rintro _ hb rfl e he Q
    exact ⟨Q, (act_eq_refl H e he _).symm, (act_eq_refl H' e he _).symm⟩
  obtain ⟨Q, ⟨D⟩⟩ := ColouredFilling.exists_glued W P
  obtain ⟨Q', h, h'⟩ := key W.xBase₁.charMap W.xBase₁.charMap_basepoint
    (ContinuousMap.ext fun m => (e.charMap_comp m).symm) e (fun _ => rfl) Q
  exact ⟨Q', h.trans ((congrArg (H.act e) (hglue W P Q D)).trans (hW H _)),
    h'.trans ((congrArg (H'.act e) (hglue' W P Q D)).trans (hW H' _))⟩

namespace IsSpanning

variable (hv : IsSpanning H v) (hv' : IsSpanning H' v') {N : XManifold.{0} X x 2}
  (h : IsEmpty N.M) (hc : ∀ P : ColouredFilling S φ N, ConnectedSpace P.space.W →
    H.unitIso N h (v P) = H'.unitIso N h (v' P))
include hv hv' hc

/-- Vectors that span and respect disjoint unions have the same values on all closed graphs if they
have the same values on the connected ones. -/
theorem unitIso_eq (P : ColouredFilling S φ N) : H.unitIso N h (v P) = H'.unitIso N h (v' P) := by
  induction hn : Nat.card (ConnectedComponents P.space.W) using Nat.strong_induction_on
    generalizing P with | _ c ih
  subst hn
  rcases isEmpty_or_nonempty P.space.W with hW | hW
  · rw [hv.unitIso_of_isEmpty P h hW, hv'.unitIso_of_isEmpty P h hW]
  by_cases hconn : ConnectedSpace P.space.W
  · exact hc P hconn
  obtain ⟨P₁, P₂, hc₁, hc₂, ⟨U⟩⟩ := P.exists_split h hW hconn
  have t := hv.union _ P₁ P₂ P U
  have t' := hv'.union _ P₁ P₂ P U
  calc H.unitIso N h (v P)
      = H.unitIso N h ((H.tensorIso (emptyUnion h h h)).symm (v P₁ ⊗ₜ v P₂)) := by
        rw [← t, LinearEquiv.symm_apply_apply]
    _ = H'.unitIso N h ((H'.tensorIso (emptyUnion h h h)).symm (v' P₁ ⊗ₜ v' P₂)) := by
        rw [unitIso_tensorIso_symm H _ h h h, unitIso_tensorIso_symm H' _ h h h,
          ih _ hc₁ P₁ rfl, ih _ hc₂ P₂ rfl]
    _ = H'.unitIso N h (v' P) := by rw [← t', LinearEquiv.symm_apply_apply]

/-- **Theories with the same closed coloured graphs are isomorphic.** -/
theorem exists_hom_bijective
    (hglue : ∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
      (Q : ColouredFilling S φ W.xBase₁), ColouredFilling.Glued W P Q → v Q = H.τ W (v P))
    (hglue' : ∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
      (Q : ColouredFilling S φ W.xBase₁), ColouredFilling.Glued W P Q → v' Q = H'.τ W (v' P)) :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  have hs : ∀ {H : HQFT.{0} X x 2 k} {v : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N →
      H.space N}, IsSpanning H v → ∀ M : XManifold.{0} X x 2, Submodule.span k
        {y | ∃ (i : Σ N, ColouredFilling S φ N) (e : i.1.XHomeomorph M), y = H.act e (v i.2)} =
          ⊤ := by
    intro H v hv M
    refine top_le_iff.1 ((hv.span M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, rfl⟩
    exact ⟨⟨M, P⟩, XManifold.XHomeomorph.refl M, (act_eq_refl H _ (fun _ => rfl) _).symm⟩
  have hmem : ∀ {M : XManifold.{0} X x 2} (Q : ColouredFilling S φ M), (v Q, v' Q) ∈
      vectorRelation (fun i : Σ N, ColouredFilling S φ N => i.1) (fun i => v i.2)
        (fun i => v' i.2) M := fun {M} Q =>
    Submodule.subset_span ⟨⟨M, Q⟩, XManifold.XHomeomorph.refl M, Prod.ext
      (act_eq_refl H _ (fun _ => rfl) _).symm (act_eq_refl H' _ (fun _ => rfl) _).symm⟩
  refine (exists_hom_bijective_of_spanning (fun i : Σ N, ColouredFilling S φ N => i.1)
    (fun i => v i.2) (fun i => v' i.2) (hs hv) (hs hv') ?_ ?_ ?_).imp fun f hf => hf.1
  · rintro W ⟨N, P⟩ e
    obtain ⟨P', h, h'⟩ := exists_eq_act hglue hglue' e P
    obtain ⟨Q, ⟨D⟩⟩ := P'.exists_glued W
    rw [← h, ← h', ← hglue W P' Q D, ← hglue' W P' Q D]
    exact hmem Q
  · rintro M N L U ⟨M', P⟩ ⟨N', P'⟩ e e'
    obtain ⟨P₁, h₁, h₁'⟩ := exists_eq_act hglue hglue' e P
    obtain ⟨P₂, h₂, h₂'⟩ := exists_eq_act hglue hglue' e' P'
    obtain ⟨Q, ⟨D⟩⟩ := ColouredFilling.exists_joined U P₁ P₂
    rw [← h₁, ← h₁', ← h₂, ← h₂', ← hv.union U P₁ P₂ Q D, ← hv'.union U P₁ P₂ Q D,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact hmem Q
  · rintro M hM ⟨N', P⟩ e
    let f : M.XHomeomorph N := FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ hM h
    obtain ⟨Q, hQ, hQ'⟩ := exists_eq_act hglue hglue' (e.trans f) P
    have hf : ∀ (H : HQFT.{0} X x 2 k) a, H.unitIso M hM (H.act e a) =
        H.unitIso N h (H.act (e.trans f) a) := fun H a =>
      (unitIso_act H f hM h _).symm.trans (congrArg (H.unitIso N h)
        (LinearEquiv.congr_fun (H.act_comp e f (e.trans f) fun _ => rfl) a).symm)
    exact (hf H _).trans ((congrArg _ hQ).symm.trans ((hv.unitIso_eq hv' h hc Q).trans
      ((congrArg _ hQ').trans (hf H' _).symm)))

end IsSpanning

end FurtherTheory.GraphHQFT

end
