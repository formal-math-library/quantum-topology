import Canon.Lemmas.FurtherTheory.GluedHomology.Excisive
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.Members
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic

/-!
# Invertibility of transformations of homology theories is detected on disks

Let `t` be a transformation over finite pointed sets between excisive functors on the manifolds
of a class.  The manifolds at which it is invertible are closed under finite disjoint unions and
under collar-gluings: it is invertible at the glued manifold as soon as it is invertible at the two
pieces and at the collar, since the preimage of a disc-like set is a finite disjoint union of copies
of these three.  So if the members of the class are glued from disks, it is invertible as soon as it
is invertible at the disks.

## Main results

* `FurtherTheory.GluedHomology.isEquivalenceEdge_track_pt_of_cover`
* `FurtherTheory.GluedHomology.isEquivalenceEdge_track_pt_of_collarGluing`
* `FurtherTheory.GluedHomology.isEquivalenceEdge_track_pt_of_isGluedClass`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, proof of
Theorem 3.24.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat InfinityCat.OperadicNerve FactorizationHomology Topology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- A finite family of manifolds with disjoint embeddings in `M` that cover it has a coCartesian
edge to `M`. -/
theorem exists_isCoCartesianEdge_of_cover {k : ℕ} (X : Fin k → Mfld P) {M : Mfld P}
    (g : ∀ i, X i ⟶ M) (hd : Pairwise fun i j => Disjoint (range (g i).1) (range (g j).1))
    (hc : ⋃ i, range (g i).1 = univ) :
    ∃ a : (MfldOp P) _⦋1⦌, IsCoCartesianEdge (MfldOp.proj P) a ∧
      (MfldOp P).δ 1 a = vertex (Fam.ofFn _ _ X) ∧ (MfldOp P).δ 0 a = MfldOp.pt M := by
  let Y : Fam (Mfld.forget P) Mfld.continuous_comp := Fam.ofFn _ _ X
  let α : Fin Y.1 → Option (Fin 1) := fun _ => some 0
  have hu : ∀ j : Fin 1, IsDisjointUnion (Mfld.forget P)
      (fun i : {i : Fin Y.1 // α i = some j} => Y.2 i) M fun i => g i.1 := fun j =>
    Mfld.isDisjointUnion_of_cover _ (fun i i' h => hd fun e => h (Subtype.ext e))
      (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, range (g i).1)
        exact mem_iUnion.2 ⟨⟨i, congrArg some (Subsingleton.elim 0 j)⟩, hi⟩)
  refine ⟨_, isCoCartesianEdge_edge_pushHom Y α (fun _ => M) (fun _ i => g i.1) hu,
    δ_one_edge _, (δ_zero_edge _).trans (pt_eq_vertex _).symm⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : MfldOp P ⟶ V} {t : MfldOp P ⊗ Δ[1] ⟶ V}

/-- A transformation between symmetric monoidal functors that is invertible at finitely many
manifolds is invertible at their disjoint union. -/
theorem isEquivalenceEdge_track_pt_of_cover (hF : IsSymMonFunctor (MfldOp.proj P) q F)
    (hG : IsSymMonFunctor (MfldOp.proj P) q G) (h₀ : ι₀ ≫ t = F) (h₁ : ι₁ ≫ t = G)
    (ht : t ≫ q = fst _ _ ≫ MfldOp.proj P) {k : ℕ} (X : Fin k → Mfld P) {M : Mfld P}
    (g : ∀ i, X i ⟶ M) (hd : Pairwise fun i j => Disjoint (range (g i).1) (range (g j).1))
    (hc : ⋃ i, range (g i).1 = univ)
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt (X i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt M))) := by
  obtain ⟨a, hac, ha₁, ha₀⟩ := exists_isCoCartesianEdge_of_cover X g hd hc
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track t) ha₀)
    (isEquivalenceEdge_track_of_edge hF hG h₀ h₁ ht hac
      (isEquivalenceEdge_track_vertex hF hG h₀ h₁ ht _ ?_))
  rw [ha₁, family_vertex]
  exact H

/-- A transformation between excisive functors that is invertible at the preimages of the
disc-like sets under a collar-gluing with pieces and collar in the class is invertible at the
manifold. -/
theorem isEquivalenceEdge_track_pt_of_preimages (hF : IsExcisive P q F) (hG : IsExcisive P q G)
    (h₀ : ι₀ ≫ t = F) (h₁ : ι₁ ≫ t = G) (ht : t ≫ q = fst _ _ ≫ MfldOp.proj P)
    {M : Mfld P} (f : C(M, ℝ)) (hf : IsCollarGluing n f) (hl : P.Mem (f ⁻¹' Ico (-1 : ℝ) 1))
    (hr : P.Mem (f ⁻¹' Ioc (-1 : ℝ) 1)) (hc : P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (H : ∀ U, IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt ((preimageFunctor P f).obj U))))) :
    IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt M))) := by
  obtain ⟨k₀, x₀, e₀, hk₀⟩ := hF.2 M f hf hl hr hc
  obtain ⟨k₁, x₁, e₁, hk₁⟩ := hG.2 M f hf hl hr hc
  let c := nerveCocone (preimageCocone P f) ≫ MfldOp.ofNerve P
  have hc₁ : ι₁ ≫ c = SSet.const (MfldOp.pt M) := by
    simp only [c, ← Category.assoc, ι₁_nerveCocone]
    exact SSet.const_comp _ _
  have hcq : c ≫ MfldOp.proj P = SSet.const (NFin.pt 1) := by
    simp only [c, Category.assoc, MfldOp.ofNerve_comp_proj]
    exact SSet.comp_const _ _
  have hM : (MfldOp.proj P).app _ (MfldOp.pt M) = NFin.pt 1 :=
    congrArg (fun φ : nerve (Mfld P) ⟶ NFin.{u + 1} => φ.app (op ⦋0⦌) (nerveEquiv.symm M))
      (MfldOp.ofNerve_comp_proj P)
  -- one index, to read off the vertices of the two colimit cocones
  let U₀ : DiscLikeIndex P f :=
    ⟨⟨Ico (-1) 1, ⟨1, fun _ => Ico (-1) 1, fun _ => Or.inl ⟨1, by norm_num, le_rfl, rfl⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, (iUnion_const _).symm⟩, hl⟩⟩
  have hvert : ∀ {K : MfldOp P ⟶ V} {k : nerve (DiscLikeIndex P f) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1})} {x : (underlying q : SSet.{u + 1}) _⦋0⦌},
      k ≫ (underlying q).ι = c ≫ K → IsColimitCocone k x →
        x.1 = K.app _ (MfldOp.pt M) := by
    intro K k x e ⟨hx, _⟩
    have e' : (SSet.const x : nerve (DiscLikeIndex P f) ⟶ _) ≫ (underlying q).ι =
        SSet.const (MfldOp.pt M) ≫ K := by
      rw [← hx, ← hc₁, Category.assoc, Category.assoc, e]
    simpa [SSet.const_app] using congrArg (fun φ : nerve (DiscLikeIndex P f) ⟶ V =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm U₀)) e'
  subst h₀ h₁
  have e₀' : k₀ ≫ (underlying q).ι = c ≫ ι₀ ≫ t := by
    simpa only [c, Category.assoc] using e₀
  have e₁' : k₁ ≫ (underlying q).ι = c ≫ ι₁ ≫ t := by
    simpa only [c, Category.assoc] using e₁
  refine isEquivalenceEdge_track_of_isColimitCocone ht c hcq hM hc₁ hk₀ hk₁ e₀' e₁'
    (hvert e₀' hk₀) (hvert e₁' hk₁) fun a => ?_
  obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective a
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track t) rfl) (H U)

/-- A transformation between excisive functors that is invertible at the two pieces and at the
collar of a collar-gluing is invertible at the glued manifold. -/
theorem isEquivalenceEdge_track_pt_of_collarGluing (hF : IsExcisive P q F)
    (hG : IsExcisive P q G) (h₀ : ι₀ ≫ t = F) (h₁ : ι₁ ≫ t = G)
    (ht : t ≫ q = fst _ _ ≫ MfldOp.proj P) {M : Mfld P} (f : C(M, ℝ)) (hf : IsCollarGluing n f)
    (hl : P.Mem (f ⁻¹' Ico (-1 : ℝ) 1)) (hr : P.Mem (f ⁻¹' Ioc (-1 : ℝ) 1))
    (hc : P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (Hl : IsEquivalenceEdge_o (Edge.mk' (track t
      (MfldOp.pt (⟨TopCat.of (f ⁻¹' Ico (-1 : ℝ) 1), hl⟩ : Mfld P)))))
    (Hr : IsEquivalenceEdge_o (Edge.mk' (track t
      (MfldOp.pt (⟨TopCat.of (f ⁻¹' Ioc (-1 : ℝ) 1), hr⟩ : Mfld P)))))
    (Hc : IsEquivalenceEdge_o (Edge.mk' (track t
      (MfldOp.pt (⟨TopCat.of ((f ⁻¹' {(0 : ℝ)}) × ℝ), hc⟩ : Mfld P))))) :
    IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt M))) := by
  refine isEquivalenceEdge_track_pt_of_preimages hF hG h₀ h₁ ht f hf hl hr hc fun U => ?_
  obtain ⟨k, I, hI, hd, hU⟩ := U.down.2.1
  have flip : ∀ r : ℝ, (-f) ⁻¹' Ico (-1 : ℝ) (-r) = f ⁻¹' Ioc r 1 := fun r => Set.ext fun x => by
    simp only [Set.mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply,
      neg_le_neg_iff, neg_lt_neg_iff, and_comm]
  have hpiece : ∀ i, ∃ N : Mfld P, IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt N))) ∧
      Nonempty ((N : Type u) ≃ₜ f ⁻¹' I i) := by
    intro i
    rcases hI i with ⟨a, ha, ha', e⟩ | ⟨a, b, ha, hab, hb', e⟩ | ⟨b, hb₁, hb₂, e⟩ <;> rw [e]
    · exact ⟨_, Hl, hf.nonempty_homeomorph_preimage_Ico ha ha'⟩
    · exact ⟨_, Hc, ⟨hf.nonempty_homeomorph_prod_real.some.symm.trans
        (hf.nonempty_homeomorph_preimage_Ioo ha hab hb').some⟩⟩
    · have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by rw [← flip, neg_neg]
      exact ⟨_, Hr, ⟨(Homeomorph.setCongr e₁).trans
        ((hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)).some.trans
          (Homeomorph.setCongr (flip b)))⟩⟩
  choose N hN e using hpiece
  have hsub : ∀ i, f ⁻¹' I i ⊆ f ⁻¹' U.down.1 := fun i x hx => hU ▸ mem_iUnion.2 ⟨i, hx⟩
  let g : ∀ i, N i ⟶ (preimageFunctor P f).obj U := fun i =>
    ⟨⟨fun x => inclusion (hsub i) ((e i).some x), by fun_prop⟩,
      (IsEmbedding.inclusion (hsub i)).comp (e i).some.isEmbedding⟩
  refine isEquivalenceEdge_track_pt_of_cover hF.1 hG.1 h₀ h₁ ht N g (fun i j hij => ?_)
    (eq_univ_of_forall fun x => ?_) hN
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hy' : ((e j).some y).1 = ((e i).some x).1 := congrArg Subtype.val hy
    exact Set.disjoint_left.1 ((hd hij).preimage f) ((e i).some x).2 (hy' ▸ ((e j).some y).2)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ x.2 : f x.1 ∈ ⋃ j, I j)
    refine mem_iUnion.2 ⟨i, (e i).some.symm ⟨x.1, hi⟩, Subtype.ext ?_⟩
    have hx := congrArg Subtype.val ((e i).some.apply_symm_apply ⟨x.1, hi⟩)
    exact hx

/-- If the members of the class are glued from disks, a transformation between excisive functors
that is invertible at the disks is invertible at every member. -/
theorem isEquivalenceEdge_track_pt_of_isGluedClass (hP : GluedManifold.IsGluedClass n P.Mem)
    (hF : IsExcisive P q F) (hG : IsExcisive P q G) (h₀ : ι₀ ≫ t = F) (h₁ : ι₁ ≫ t = G)
    (ht : t ≫ q = fst _ _ ≫ MfldOp.proj P)
    (hd : ∀ x, IsDiskVertex P x → IsEquivalenceEdge_o (Edge.mk' (track t x))) (M : Mfld P) :
    IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt M))) :=
  (hP.least (fun M _ => ∃ hM : P.Mem M,
    IsEquivalenceEdge_o (Edge.mk' (track t (MfldOp.pt (⟨TopCat.of M, hM⟩ : Mfld P)))))
    (fun D _ k e => ⟨hP.disks D k e, hd _ fun _ => ⟨k, ⟨e⟩⟩⟩)
    (fun M _ f hf ⟨hl, Hl⟩ ⟨hr, Hr⟩ ⟨hc, Hc⟩ => ⟨hP.glue M f hf hl hr hc,
      isEquivalenceEdge_track_pt_of_collarGluing (M := ⟨TopCat.of M, hP.glue M f hf hl hr hc⟩)
        hF hG h₀ h₁ ht f hf hl hr hc Hl Hr Hc⟩) M M.2).2

end FurtherTheory.GluedHomology
