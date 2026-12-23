/-
The links of one handlebody separate its state space, over every ring.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# The links of one handlebody separate its state space

Over every commutative ring a vector of the state space of one standard handlebody is zero as soon
as the skeins of a collar of its boundary move it to vectors that pair to zero with the empty link.

## Main results

* `Published2.Links.OneHandlebody.eq_zero_of_forall_emptyPairing`
-/

open Canon Canon.BHMVPlanar Set
open scoped Manifold ContDiff

namespace Published2.Links.OneHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F} {g : ℕ} {c : F × openUnitInterval → standardHandlebodyUnion [g]}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- A vector of one handlebody which every skein of a collar carries to a vector of empty pairing
zero is zero, over every commutative ring. -/
theorem eq_zero_of_forall_emptyPairing
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation [g]) c}
    {Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A [g])}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)))
    {v : bhmvStateSpace R A [g]} (hv : ∀ x, emptyPairing R A [g] (Φ x v) = 0) : v = 0 := by
  let a : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨n, r, L, hLa, rfl⟩ : ∃ (n : ℕ) (r : Fin n → R)
      (L : Fin n → FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      (∀ i, Disjoint (L i).image (c '' (univ ×ˢ Ici a))) ∧
        ∑ i, r i • bhmvStateSpace.vector R A (L i) = v := by
    have hv : v ∈ Submodule.span R {w | ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        Disjoint L.image (c '' (univ ×ˢ Ici a)) ∧ bhmvStateSpace.vector R A L = w} := by
      clear hv
      induction v using Submodule.Quotient.induction_on with | H z => ?_
      induction z using SkeinModule.induction_on with
      | h0 => exact zero_mem _
      | hadd x y hx hy => exact add_mem hx hy
      | hmk t K =>
        rw [Submodule.Quotient.mk_smul]
        obtain ⟨K', hK', hd⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) a K
        exact Submodule.smul_mem _ t (Submodule.subset_span ⟨K', hd, hK'.symm⟩)
    obtain ⟨n, r, w, hw⟩ := Submodule.mem_span_set'.1 hv
    choose L hLa hLw using fun i => (w i).2
    exact ⟨n, r, L, hLa, by simp only [hLw, hw]⟩
  refine sum_vector_eq_zero_of_forall A r L fun K hK => ?_
  -- push the outer link into the collar
  obtain ⟨K', hK', hpair⟩ := exists_joinClass_eq A g
    ((hc.isCompact_compl a).image continuous_subtype_val)
    (by rintro _ ⟨q, -, rfl⟩; exact q.2) K hK
  rw [inSpace, FramedLink.image_map, disjoint_image_iff Subtype.val_injective,
    disjoint_compl_right_iff_subset] at hK'
  obtain ⟨L₀, rfl⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K'
    (hK'.trans (image_subset_range _ _))
  rw [FramedLink.image_map, image_subset_image_iff hc.injective] at hK'
  rw [← hv (SkeinAlgebra.mk o R A L₀)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (r i • ·) ?_
  have hd : Disjoint (L₀.map hc.contMDiff hc.injective hc.injective_mfderiv).image (L i).image := by
    rw [FramedLink.image_map]
    exact ((hLa i).mono_right
      (image_mono (hK'.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
  rw [hpair (L i) ?_, hΦ L₀ a (L i) hK' (hLa i) hd, emptyPairing_vector]
  · refine Skein.joinClass_eq_mk R A ?_ ?_
    · simp only [inSpace, FramedLink.image_map _ contMDiff_subtype_val]
      exact (disjoint_image_iff Subtype.val_injective).2 hd.symm
    · rw [inSpace, inSpace, inSpace, FramedLink.support_map, FramedLink.support_map,
        FramedLink.support_map, FramedLink.support_union, image_union, union_comm]
  · rw [inSpace, FramedLink.image_map]
    exact image_mono fun p hp hp' => disjoint_left.1 (hLa i) hp
      (image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self) hp')

end Published2.Links.OneHandlebody
