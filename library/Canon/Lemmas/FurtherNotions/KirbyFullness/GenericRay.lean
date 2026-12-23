/-
The cores of bands miss almost every line of a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Crossing

/-!
# Lines of a box that bands miss

The cores of a family of bands miss almost every line of a box, by the theorem of Sard, and then the
thin bands miss it as well.

## Main results

* `FurtherNotions.KirbyFullness.IsBox.exists_forall_ne`: a line that the cores miss.
* `FurtherNotions.KirbyFullness.exists_forall_notMem`: thin bands miss a closed set that their cores
  miss.
-/

open Set Function Filter Topology Skein MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : Set ℝ} {χ : ℝ × E2 → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **General position.**  In every open set of lines of a box there is one that the cores of bands
miss. -/
theorem IsBox.exists_forall_ne (h : IsBox I J univ χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    {O : Set E2} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, ∀ i s, ∀ u ∈ J, b i (s, 0) ≠ χ (u, x) := by
  let f : Fin n → E2 → E2 := fun i z => (invFunOn χ (J ×ˢ univ) (b i (z 0, 0))).2
  let ι : E2 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod 0
  let f' : Fin n → E2 → E2 →L[ℝ] E2 := fun i z =>
    (ContinuousLinearMap.snd ℝ ℝ E2).comp
      ((fderiv ℝ (fun q => invFunOn χ (J ×ˢ univ) (b i q)) (z 0, 0)).comp ι)
  let C : Fin n → Set E2 := fun i => {z | b i (z 0, 0) ∈ χ '' (J ×ˢ univ)}
  have hf : ∀ i, ∀ z ∈ C i, HasFDerivWithinAt (f i) (f' i z) (C i) z := fun i z hz => by
    have h1 := ((h.eventually_contDiffAt_coord (hb i) hz).self_of_nhds.2.differentiableAt
      (by simp)).hasFDerivAt
    exact (hasFDerivAt_snd.comp z (h1.comp z ι.hasFDerivAt)).hasFDerivWithinAt
  have hdet : ∀ i z, (f' i z).det = 0 := fun i z => by
    by_contra h0
    have h1 : ι (EuclideanSpace.single 1 1) = 0 := by simp [ι]
    have h2 : f' i z (EuclideanSpace.single 1 1) = 0 := by simp [f', h1]
    have h3 := congrArg (fun v : E2 => v 1) (((f' i z).toContinuousLinearEquivOfDetNeZero
      h0).injective (a₁ := EuclideanSpace.single 1 1) (a₂ := 0) (by simpa using h2))
    simp at h3
  have hnull : ∀ i, volume (f i '' C i) = 0 := fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (hf i) fun z _ => hdet i z
  obtain ⟨x, hxO, hx⟩ : ∃ x ∈ O, x ∉ ⋃ i, f i '' C i := by
    by_contra! hsub
    exact (hO.measure_pos volume hne).ne' (measure_mono_null hsub (measure_iUnion_null hnull))
  refine ⟨x, hxO, fun i s u hu e => hx (mem_iUnion.2
    ⟨i, !₂[s, 0], ⟨_, ⟨hu, mem_univ x⟩, e.symm⟩, ?_⟩)⟩
  show (invFunOn χ (J ×ˢ univ) (b i (s, 0))).2 = x
  rw [e, h.injOn.leftInvOn_invFunOn ⟨hu, mem_univ x⟩]

/-- Thin bands miss a closed set that their cores miss. -/
theorem exists_forall_notMem (hb : IsBandFamily I b) {Z : Set M} (hZ : IsClosed Z)
    (h : ∀ i s, b i (s, 0) ∉ Z) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i s t, |t| ≤ δ → b i (s, t) ∉ Z := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i (s, t) ∉ Z := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s _ => ?_
    exact ((hb.1 i).continuous.comp continuous_swap).continuousAt.eventually
      (hZ.isOpen_compl.mem_nhds (x := (b i ∘ Prod.swap) (0, s)) (h i s))
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun i s t ht => ?_⟩
  have ht' : t ∈ Metric.closedBall (0 : ℝ) δ := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact ht.trans (min_le_left _ _)
  have h2 := hsub ht' i (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rwa [← apply_add_int_of_periodic (hb.2.1 i) ⌊s⌋, Int.fract_add_floor] at h2

end FurtherNotions.KirbyFullness

end
