/-
Sections of length one near a slice of a product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NowhereZero

/-!
# Sections of length one near a slice

A metric bundle on the product of an interval and a closed manifold has a smooth section of length
one near each slice, if its rank is larger than the dimension of the slice.  For there is a section
without zeros over the slice.  Extend it to the product in finitely many gauges with bump functions.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmoothAt_norm_eq_one`: the section.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A bundle of large rank on a product has a section without zeros on a slice. -/
private theorem exists_isSmoothAt_ne_zero (hV : finrank ℝ E' < finrank ℝ V)
    (F : MetricBundle T V) {j : OpenPartialHomeomorph (ℝ × Y) M}
    (hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I') I ∞ j j.source)
    (hj' : ContMDiffOn I (𝓘(ℝ, ℝ).prod I') ∞ j.symm j.target) {c : ℝ}
    (hc : ∀ y, (c, y) ∈ j.source) :
    ∃ ψ : M → V, (∀ x ∈ j.target, F.IsSmoothAt ψ x) ∧ ∀ y, ψ (j (c, y)) ≠ 0 := by
  classical
  have h1 : ContMDiff I' I ∞ fun y => j (c, y) := fun y =>
    (hj.contMDiffAt (j.open_source.mem_nhds (hc y))).comp y (contMDiff_const.prodMk contMDiff_id y)
  have hO (k : T.Index) : IsOpen {y | j (c, y) ∈ T.source k} :=
    (T.isOpen_source k).preimage h1.continuous
  obtain ⟨s, hs, hs0, hsT⟩ := Official.exists_section_ne_zero (I := I') hV hO
    (fun y => T.exists_mem_source (j (c, y))) (T := fun k l y => ((F.turn l (j (c, y))).symm.trans
      (F.turn k (j (c, y)))).toLinearEquiv.toLinearMap)
    (fun k y _ => LinearMap.ext fun v => (F.turn k _).apply_symm_apply v)
    (fun k l m y _ _ _ v => congrArg (F.turn k _) ((F.turn l _).symm_apply_apply _))
    fun k l v => (F.contMDiffOn_turn k l v).comp h1.contMDiffOn fun y hy => hy
  choose k hk using fun y => T.exists_mem_source (j (c, y))
  choose β _ hβ using fun y => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ).prod I')
    ((c, y) : ℝ × Y)).mem_iff.1 (((j.isOpen_inter_preimage (T.isOpen_source (k y))).inter
      ((hO (k y)).preimage continuous_snd)).mem_nhds ⟨⟨hc y, hk y⟩, hk y⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => {y | β a (c, y) ≠ 0})
    (fun a => isOpen_ne.preimage ((β a).continuous.comp (by fun_prop)))
    fun y _ => mem_iUnion.2 ⟨y, (β y).eq_one.trans_ne one_ne_zero⟩
  refine ⟨fun x => ∑ a ∈ t, β a (j.symm x) • (F.turn (k a) x).symm (s (k a) (j.symm x).2),
    fun x hx => ?_, fun y h => ?_⟩
  · have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod I') ∞ j.symm x :=
      hj'.contMDiffAt (j.open_target.mem_nhds hx)
    refine (contMDiffAt_finsetSum (f := fun a x => F.turn _ x (β a (j.symm x) •
      (F.turn (k a) x).symm (s (k a) (j.symm x).2))) fun a _ => ?_).congr_of_eventuallyEq
        (.of_forall fun z => map_sum _ _ _)
    show F.IsSmoothAt _ x
    by_cases hx' : j.symm x ∈ tsupport (β a)
    · obtain ⟨⟨-, h3⟩, h4⟩ := hβ a hx'
      rw [mem_preimage, j.right_inv hx] at h3
      refine MetricBundle.IsSmoothAt.smul ((β a).contMDiff.contMDiffAt.comp x h2)
        ((MetricBundle.isSmoothAt_iff h3).2 ?_)
      refine ((((hs _).contMDiffAt ((hO _).mem_nhds h4)).comp x
        (contMDiffAt_snd.comp x h2))).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact (F.turn _ z).apply_symm_apply _
    · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [h2.continuousAt (notMem_tsupport_iff_eventuallyEq.1 hx')] with z hz
      have hz : β a (j.symm z) = 0 := hz
      exact (congrArg (F.turn _ z) (by simp only [hz, zero_smul])).trans (map_zero _)
  · have h2 : ∀ a ∈ t, β a (c, y) • (F.turn (k a) (j (c, y))).symm (s (k a) y) =
        β a (c, y) • (F.turn (k y) (j (c, y))).symm (s (k y) y) := fun a _ => by
      by_cases hy : β a (c, y) = 0
      · rw [hy, zero_smul, zero_smul]
      · rw [← hsT (k y) (k a) y (hk y) (hβ a (subset_tsupport _ hy)).2]
        exact congrArg _ ((F.turn (k y) _).symm_apply_apply _).symm
    simp only [j.left_inv (hc y)] at h
    rw [Finset.sum_congr rfl h2, ← Finset.sum_smul, smul_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun a _ => (β a).nonneg] at h
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    refine h.elim (fun h => hy (h a ha)) fun h => hs0 (k y) y (hk y) ?_
    exact (map_eq_zero_iff _ (F.turn _ _).symm.injective).1 h

/-- **A bundle of large rank has a section of length one** near a slice of a product. -/
theorem MetricBundle.exists_isSmoothAt_norm_eq_one (hV : finrank ℝ E' < finrank ℝ V)
    (F : MetricBundle T V) {j : OpenPartialHomeomorph (ℝ × Y) M}
    (hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I') I ∞ j j.source)
    (hj' : ContMDiffOn I (𝓘(ℝ, ℝ).prod I') ∞ j.symm j.target) {c : ℝ}
    (hc : ∀ y, (c, y) ∈ j.source) : ∃ (ψ : M → V) (s : Set ℝ), IsOpen s ∧ c ∈ s ∧
      ∀ q ∈ s ×ˢ univ, q ∈ j.source ∧ F.IsSmoothAt ψ (j q) ∧ ‖ψ (j q)‖ = 1 := by
  obtain ⟨ψ, hψ, h0⟩ := exists_isSmoothAt_ne_zero hV F hj hj' hc
  obtain ⟨s, t, hs, -, hcs, ht, hst⟩ := generalized_tube_lemma (isCompact_singleton (x := c))
    (isCompact_univ (X := Y)) (ContinuousOn.isOpen_inter_preimage (f := fun q => ‖ψ (j q)‖)
      (fun q hq => ((hψ _ (j.map_source hq)).continuousAt_norm.comp
        (j.continuousAt hq)).continuousWithinAt) j.open_source isOpen_compl_singleton)
    (by rintro ⟨_, y⟩ ⟨rfl, -⟩; exact ⟨hc y, norm_ne_zero_iff.2 (h0 y)⟩)
  refine ⟨fun x => ‖ψ x‖⁻¹ • ψ x, s, hs, hcs rfl, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hst ⟨hq.1, ht (mem_univ q.2)⟩
  refine ⟨h1, MetricBundle.IsSmoothAt.smul ?_ (hψ _ (j.map_source h1)), by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2]⟩
  have h3 : F.read (T.index (j q)) ψ (j q) ≠ 0 :=
    (map_ne_zero_iff _ (F.turn _ _).injective).2 (norm_ne_zero_iff.1 h2)
  exact (((contDiffAt_norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).comp_contMDiffAt
    (hψ _ (j.map_source h1))).congr_of_eventuallyEq (.of_forall fun x =>
      congrArg (·⁻¹) ((F.turn _ x).norm_map _).symm)

end FurtherProofs.InstantonKnot
