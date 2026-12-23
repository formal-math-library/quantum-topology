/-
Cores of bands cross almost every page of a box transversely, in finitely many points.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Box
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Crossings of bands with the pages of a box

The cores of a family of bands cross almost every page of a box transversely, by the theorem of
Sard, and such a page is crossed in finitely many points only.

## Main definitions

* `FurtherNotions.KirbyFullness.IsTransverseTo J U χ b r`: the cores cross the page `r` transversely.
* `FurtherNotions.KirbyFullness.crossings U χ b r`: the crossings of the cores with the page `r`.

## Main results

* `FurtherNotions.KirbyFullness.IsBox.exists_isTransverseTo`: the theorem of Sard.
* `FurtherNotions.KirbyFullness.IsBox.finite_crossings`: the crossings are finite in number.
-/

open Set Function Filter Topology Skein MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : Set ℝ} {U : Set E2} {χ : ℝ × E2 → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {r : ℝ}

variable (J U χ b r) in
/-- The cores of the bands `b` cross the page `r` of the box transversely: where a core meets the
page its first coordinate in the box has non-zero derivative. -/
def IsTransverseTo : Prop :=
  ∀ i s, b i (s, 0) ∈ χ '' ({r} ×ˢ U) →
    (fderiv ℝ (fun q => invFunOn χ (J ×ˢ U) (b i q)) (s, 0) (1, 0)).1 ≠ 0

variable (U χ b r) in
/-- The crossings of the cores of the bands `b` with the page `r` of the box, each core being run
through once. -/
def crossings : Set (Fin n × ℝ) :=
  {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ b p.1 (p.2, 0) ∈ χ '' ({r} ×ˢ U)}

namespace IsBox

/-- The first coordinate of a core in a box has a derivative. -/
theorem hasDerivAt_coord (h : IsBox I J U χ) {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {s : ℝ} (hs : f (s, 0) ∈ χ '' (J ×ˢ U)) :
    HasDerivAt (fun s => (invFunOn χ (J ×ˢ U) (f (s, 0))).1)
      (fderiv ℝ (fun q => invFunOn χ (J ×ˢ U) (f q)) (s, 0) (1, 0)).1 s := by
  have h1 := ((h.eventually_contDiffAt_coord hf hs).self_of_nhds.2.differentiableAt
    (by simp)).hasFDerivAt
  exact (hasFDerivAt_fst.comp _ h1).comp_hasDerivAt s ((hasDerivAt_id s).prodMk
    (hasDerivAt_const s (0 : ℝ)))

/-- **The theorem of Sard.**  In every interval of pages there is one which the cores cross
transversely. -/
theorem exists_isTransverseTo (h : IsBox I J U χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    {α β : ℝ} (hαβ : α < β) (hJ : Ioo α β ⊆ J) : ∃ r ∈ Ioo α β, IsTransverseTo J U χ b r := by
  let g : Fin n → ℝ → ℝ := fun i s => (invFunOn χ (J ×ˢ U) (b i (s, 0))).1
  let g' : Fin n → ℝ → ℝ := fun i s =>
    (fderiv ℝ (fun q => invFunOn χ (J ×ˢ U) (b i q)) (s, 0) (1, 0)).1
  let C : Fin n → Set ℝ := fun i => {s | b i (s, 0) ∈ χ '' (J ×ˢ U) ∧ g' i s = 0}
  have hcrit : ∀ i, volume (g i '' C i) = 0 := fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun s hs => (h.hasDerivAt_coord (hb i) hs.1).hasFDerivAt.hasFDerivWithinAt)
      fun s hs => by
        have h0 : (fderiv ℝ (fun q => invFunOn χ (J ×ˢ U) (b i q)) (s, 0) (1, 0)).1 = 0 := hs.2
        simp [h0, ContinuousLinearMap.det]
  obtain ⟨r, hr, hrN⟩ : ∃ r ∈ Ioo α β, r ∉ ⋃ i, g i '' C i := by
    refine Set.not_subset.1 fun hsub => ?_
    have h := measure_mono (μ := volume) hsub
    rw [measure_iUnion_null hcrit, Real.volume_Ioo, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h
    linarith
  refine ⟨r, hr, fun i s hs h0 => hrN (mem_iUnion.2 ⟨i, s, ⟨?_, h0⟩, ?_⟩)⟩
  · exact image_mono (prod_mono (singleton_subset_iff.2 (hJ hr)) subset_rfl) hs
  · obtain ⟨⟨_, x⟩, ⟨rfl, hx⟩, e⟩ := hs
    show (invFunOn χ (J ×ˢ U) (b i (s, 0))).1 = _
    rw [← e, h.injOn.leftInvOn_invFunOn ⟨hJ hr, hx⟩]

/-- A page which the cores cross transversely is crossed in finitely many points. -/
theorem finite_crossings [T2Space M] (h : IsBox I J U χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hr : r ∈ J) (ht : IsTransverseTo J U χ b r) {K : Set E2} (hK : IsCompact K) (hKU : K ⊆ U)
    (hbK : ∀ i s, b i (s, 0) ∈ χ '' ({r} ×ˢ U) → b i (s, 0) ∈ χ '' ({r} ×ˢ K)) :
    (crossings U χ b r).Finite := by
  have hKc : IsClosed (χ '' ({r} ×ˢ K)) :=
    isClosed_image_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt (isCompact_singleton.prod hK)
      (prod_mono (singleton_subset_iff.2 hr) hKU)
  let S : Fin n → Set ℝ := fun i => Icc 0 1 ∩ {s | b i (s, 0) ∈ χ '' ({r} ×ˢ K)}
  have hS : ∀ i, IsCompact (S i) := fun i => isCompact_Icc.inter_right
    (hKc.preimage ((hb i).continuous.comp (continuous_id.prodMk continuous_const)))
  have hloc : ∀ i, ∀ s ∈ S i, {s' | b i (s', 0) ∈ χ '' ({r} ×ˢ U) → s' = s} ∈ 𝓝 s := by
    intro i s hs
    have hs' : b i (s, 0) ∈ χ '' ({r} ×ˢ U) := image_mono (prod_mono subset_rfl hKU) hs.2
    have hd := (h.hasDerivAt_coord (hb i) (image_mono (prod_mono (singleton_subset_iff.2 hr)
      subset_rfl) hs')).eventually_ne (c := r) (ht i s hs')
    filter_upwards [eventually_nhdsWithin_iff.1 hd] with s' h1 h2
    by_contra hne
    refine h1 hne ?_
    obtain ⟨⟨_, x⟩, ⟨rfl, hx⟩, e⟩ := h2
    show (invFunOn χ (J ×ˢ U) (b i (s', 0))).1 = _
    rw [← e, h.injOn.leftInvOn_invFunOn ⟨hr, hx⟩]
  choose T hTS hT using fun i => (hS i).elim_nhds_subcover _ (hloc i)
  refine (finite_iUnion fun i => (T i).finite_toSet.image (Prod.mk i)).subset ?_
  rintro ⟨i, s⟩ ⟨hs, hsU⟩
  obtain ⟨s', hs', h2⟩ := mem_iUnion₂.1 (hT i ⟨Ico_subset_Icc_self hs, hbK i s hsU⟩)
  exact mem_iUnion.2 ⟨i, s', hs', Prod.ext rfl (h2 hsU).symm⟩

end IsBox

end FurtherNotions.KirbyFullness

end
