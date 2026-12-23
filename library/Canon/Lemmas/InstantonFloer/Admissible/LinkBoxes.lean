/-
Boxes around the points of a link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.InstantonFloer.Admissible.LocalDuals
import Canon.Lemmas.Manifold.MorseInvariance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Boxes around the points of a link

A link in a 3-manifold has small boxes around each of its points.  A plane that crosses the link
transversely is, near the crossing point, the central plane of a box.

## Main results

* `RefinedNotions.exists_isBox`: the boxes.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace RefinedNotions

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ}

/-- The image of a link is compact. -/
theorem isCompact_carrier (L : Knot.Link I Y n) : IsCompact L.carrier :=
  isCompact_iUnion fun i => by
    rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff i).continuous

/-- Near each of its points a link is a short arc. -/
theorem eventually_mem_carrier (L : Knot.Link I Y n) (k : Fin n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 (L k t₀), y ∈ L.carrier → ∃ s, |s| < r ∧ L k (t₀ + s) = y := by
  have := L.t2Space
  let T : Fin n → Set ℝ := fun i =>
    Icc (t₀ - Real.pi) (t₀ - Real.pi + 2 * Real.pi) ∩ {t | i = k → r ≤ |t - t₀|}
  have hT : ∀ i, IsCompact (T i) := fun i => isCompact_Icc.inter_right <| by
    by_cases h : i = k
    · simpa only [h, forall_true_left] using isClosed_le continuous_const (by fun_prop)
    · simp [h]
  have hC : IsCompact (⋃ i, L i '' T i) :=
    isCompact_iUnion fun i => (hT i).image (L.contMDiff i).continuous
  have h0 : L k t₀ ∉ ⋃ i, L i '' T i := fun h => by
    obtain ⟨i, t, ht, hi⟩ := mem_iUnion.1 h
    obtain ⟨rfl, m, hm⟩ := L.injective hi
    have hrt := ht.2 rfl
    obtain rfl : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [ht.1.2, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [ht.1.1, Real.pi_pos]
      norm_cast at h1 h2
      omega
    rw [hm, Int.cast_zero, zero_mul, abs_zero] at hrt
    exact hr.not_ge hrt
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds h0] with y hy hyL
  obtain ⟨i, hi⟩ := mem_iUnion.1 hyL
  rw [← (L.periodic i).image_Icc Real.two_pi_pos (t₀ - Real.pi)] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  by_contra hn
  refine hy (mem_iUnion.2 ⟨i, t, ⟨ht, ?_⟩, rfl⟩)
  rintro rfl
  by_contra hlt
  exact hn ⟨t - t₀, not_le.1 hlt, by rw [add_sub_cancel]⟩

/-- **Boxes of a link.**  A plane in a chart that is transverse to the link at a point becomes,
after shrinking, the central plane of a small box. -/
theorem exists_isBox [BoundarylessManifold I Y] (L : Knot.Link I Y n) {k : Fin n} {t₀ : ℝ}
    {γ' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)} {δ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    {δ' : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hγ : HasStrictFDerivAt (fun t => extChartAt I (L k t₀) (L k t)) γ' t₀)
    (hδ : HasStrictFDerivAt δ δ' 0) (hδ0 : δ 0 = extChartAt I (L k t₀) (L k t₀))
    (hinj : ∀ s y, γ' s + δ' y = 0 → s = 0 ∧ y = 0) {W : Set Y} (hW : W ∈ 𝓝 (L k t₀))
    {N : Set (Fin 2 → ℝ)} (hN : N ∈ 𝓝 0) :
    ∃ (P : C(ℝ × (Fin 2 → ℝ), Y)) (κ : C(Fin 2 → ℝ, Fin 2 → ℝ)), IsBox L.carrier P ∧
      range P ⊆ W ∧ P 0 = L k t₀ ∧ range κ ⊆ N ∧ MapsTo κ {0}ᶜ {0}ᶜ ∧
        ∀ y, P (0, y) = (extChartAt I (L k t₀)).symm (δ (κ y)) := by
  set e := extChartAt I (L k t₀) with he
  let Ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun p =>
    e (L k (t₀ + p.1)) - e (L k t₀) + δ p.2
  have hΛ : Function.Injective (γ'.coprod δ') := (injective_iff_map_eq_zero _).2 fun p hp =>
    Prod.ext (hinj p.1 p.2 hp).1 (hinj p.1 p.2 hp).2
  let E : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (LinearEquiv.ofInjectiveOfFinrankEq
    (γ'.coprod δ').toLinearMap hΛ (by simp)).toContinuousLinearEquiv
  have hΨ : HasStrictFDerivAt Ψ (E : ℝ × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    have h1 := HasStrictFDerivAt.comp (f := fun p : ℝ × (Fin 2 → ℝ) => t₀ + p.1) 0
      ((add_zero t₀).symm ▸ hγ) (hasStrictFDerivAt_fst.const_add t₀)
    have h2 := HasStrictFDerivAt.comp (f := (Prod.snd : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ)) 0 hδ
      hasStrictFDerivAt_snd
    exact ((h1.sub_const (e (L k t₀))).add h2).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hΨ0 : ∀ s, Ψ (s, 0) = e (L k (t₀ + s)) := fun s => by
    show e (L k (t₀ + s)) - e (L k t₀) + δ 0 = _
    rw [hδ0, sub_add_cancel]
  let ψ := hΨ.toOpenPartialHomeomorph Ψ
  have hΨt : Filter.Tendsto Ψ (𝓝 0) (𝓝 (e (L k t₀))) := by
    have h1 := hΨ0 0
    rw [add_zero] at h1
    exact h1 ▸ hΨ.continuousAt.tendsto
  have hes : Filter.Tendsto (fun p => e.symm (Ψ p)) (𝓝 0) (𝓝 (L k t₀)) :=
    (Manifold.tendsto_extChartAt_symm _).comp hΨt
  have hLk : Filter.Tendsto (fun p : ℝ × (Fin 2 → ℝ) => L k (t₀ + p.1)) (𝓝 0) (𝓝 (L k t₀)) := by
    have h1 : Continuous fun p : ℝ × (Fin 2 → ℝ) => L k (t₀ + p.1) :=
      (L.contMDiff k).continuous.comp (by fun_prop)
    simpa using h1.tendsto 0
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × (Fin 2 → ℝ)), p ∈ ψ.source ∧ Ψ p ∈ interior e.target ∧
      e.symm (Ψ p) ∈ W ∧ L k (t₀ + p.1) ∈ e.source ∧ p.2 ∈ N := by
    filter_upwards [ψ.open_source.mem_nhds hΨ.mem_toOpenPartialHomeomorph_source,
      hΨt (interior_mem_nhds.2 (Manifold.extChartAt_target_mem_nhds_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint)), hes hW,
      hLk (extChartAt_source_mem_nhds (I := I) (L k t₀)), continuous_snd.tendsto _ hN]
      with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨G, hG, hGU, hG1, hG0, hG', -⟩ := exists_smallBox (a := 0) (Filter.inter_mem
    (Metric.ball_mem_nhds (0 : ℝ × (Fin 2 → ℝ)) hr) (hes (eventually_mem_carrier L k t₀ hr)))
  have hGr := fun z => hrp (G z) (hGU (mem_range_self z)).1
  have hG2 : ∀ z, (G z).2 = 0 ↔ z.2 = 0 :=
    fun z => ⟨fun h => by_contra fun hz => hG' hz h, hG0 z⟩
  let P : C(ℝ × (Fin 2 → ℝ), Y) := ⟨fun z => e.symm (Ψ (G z)),
    (continuousOn_extChartAt_symm _).comp_continuous
      (ψ.continuousOn.comp_continuous G.continuous fun z => (hGr z).1)
      fun z => interior_subset (hGr z).2.1⟩
  have hP0 : ∀ z, z.2 = 0 → P z = L k (t₀ + (G z).1) := fun z hz => by
    have h1 : G z = ((G z).1, 0) := Prod.ext rfl (hG0 z hz)
    show e.symm (Ψ (G z)) = _
    rw [h1, hΨ0, e.left_inv (hGr z).2.2.2.1]
  have hPinj : Function.Injective P := fun z w h => hG.injective (ψ.injOn (hGr z).1 (hGr w).1
    (e.symm.injOn (interior_subset (hGr z).2.1) (interior_subset (hGr w).2.1) h))
  have hPopen : IsOpenMap P := fun O hO => by
    have h1 : IsOpen (ψ '' (G '' O)) := ψ.isOpen_image_of_subset_source (hG.isOpenMap O hO) (by
      rintro _ ⟨z, -, rfl⟩
      exact (hGr z).1)
    have h2 : P '' O = e.symm '' (ψ '' (G '' O)) := by
      rw [image_image, image_image]
      rfl
    rw [h2, e.symm_image_eq_source_inter_preimage]
    · exact isOpen_extChartAt_preimage' _ h1
    · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact interior_subset (hGr z).2.1
  refine ⟨P, ⟨fun y => (G (0, y)).2, by fun_prop⟩, ⟨.of_continuous_injective_isOpenMap
    P.continuous hPinj hPopen, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, ?_, ?_, ?_, fun y hy => ?_,
    fun y => ?_⟩
  · obtain ⟨s, hs, hsz⟩ := (hGU (mem_range_self z)).2 hz
    have hs' := hrp (s, 0) (by simpa [Prod.dist_eq, hr] using hs)
    have h1 : Ψ (s, 0) = Ψ (G z) := by
      rw [hΨ0, hsz, e.right_inv (interior_subset (hGr z).2.1)]
    rw [← hG2, ← ψ.injOn hs'.1 (hGr z).1 h1]
  · rw [hP0 z hz]
    exact mem_iUnion.2 ⟨k, mem_range_self _⟩
  · rintro _ ⟨z, rfl⟩
    exact (hGr z).2.2.1
  · rw [hP0 0 rfl, show (0 : ℝ × (Fin 2 → ℝ)) = (0, 0) from rfl, hG1, add_zero]
  · rintro _ ⟨y, rfl⟩
    exact (hGr (0, y)).2.2.2.2
  · exact hG' (show (0, y) ∈ _ from hy)
  · show e.symm (e (L k (t₀ + (G (0, y)).1)) - e (L k t₀) + δ (G (0, y)).2) =
      e.symm (δ (G (0, y)).2)
    rw [hG1, add_zero, sub_self, zero_add]

end RefinedNotions

end
