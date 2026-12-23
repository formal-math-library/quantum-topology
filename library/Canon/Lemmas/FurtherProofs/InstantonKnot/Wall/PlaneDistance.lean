/-
The distances of the anti-self-dual connections near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneTranslates

/-!
# Distances of connections near the wall

Near the wall the anti-self-dual connections are translates of small solutions, which belong to the
non-zero vectors of a complex plane.  If gauge transformations carry one of them near to another
one, then their translations are near to each other, and so are the lines of their vectors.

## Main results

* `FurtherProofs.InstantonKnot.IsPlaneFamily.exists_norm_sub_smul_le`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold MeasureTheory Metric Real Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Smooth families of sections** over a closed manifold are Lipschitz in `L²`. -/
private theorem MetricBundle.IsSmoothFamily.exists_eLpNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [CompactSpace M] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {V : Set U} {n : ℕ} {T : MetricFrame I M n} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T W}
    {f : U → M → W} (hf : F.IsSmoothFamily V f) (hV : IsOpen V) {s : U} (hs : s ∈ V) :
    ∃ C : ℝ≥0, ∀ᶠ u in 𝓝 s, eLpNorm (fun x => f u x - f s x) 2 T.volume ≤ C * ‖u - s‖₊ := by
  obtain ⟨J, hJ, h1⟩ := hf.exists_contDiffOn_jets hV
  have h2 : ContDiffAt ℝ 1 J s := (hJ.contDiffAt (hV.mem_nhds hs)).of_le (by simp)
  obtain ⟨C, S, hS, hC⟩ := h2.exists_lipschitzOnWith
  refine ⟨C, ?_⟩
  filter_upwards [hS, hV.mem_nhds hs] with u hu hu'
  refine (((h1 u hu').sub (h1 s hs)).eLpNorm_le (J := J u - J s)).1.trans ?_
  exact_mod_cast hC.norm_sub_le hu (mem_of_mem_nhds hS)

variable {r ε : ℝ}
  {a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- Translates of a form by small vectors. -/
private theorem exists_shiftForm_sub_le
    {b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hb : (wallLine r).toQuaternionBundle.IsConnection b) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ κ : EuclideanSpace ℝ (Fin 2), ‖κ‖ < δ →
        (eLpNorm (fun x => shiftForm κ b x - b x) 2 (wallMetric r).volume).toReal ≤ C * ‖κ‖ := by
  have h1 := isSmoothFamily_shiftForm (hb.1.isSmoothFamily (U := univ))
    (contDiffOn_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)))
  obtain ⟨C, hC⟩ := h1.exists_eLpNorm_sub_le isOpen_univ (mem_univ 0)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨C, δ, C.coe_nonneg, hδ, fun κ hκ => ?_⟩
  have h3 := h2 κ (by simpa using hκ)
  simp only [id, shiftForm_zero, sub_zero] at h3
  exact ENNReal.toReal_le_coe_of_le_coe (mod_cast h3)

namespace IsPlaneFamily

variable (h : IsPlaneFamily r ε a)
include h

/-- **Connections near to each other** belong to translations and lines near to each other. -/
theorem exists_norm_sub_smul_le {K : ℝ≥0} (hK : IsWallBound r K) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hε0 : 0 < ε) (hε : 100000 * (K + 2) ^ 2 * (3 * ε) ≤ 1) {v : ℂ × ℂ} (hv : v ≠ 0)
    (σ : EuclideanSpace ℝ (Fin 2)) : ∃ C δ : ℝ, 0 < δ ∧ ∀ v' ≠ 0,
      ∀ (τ : EuclideanSpace ℝ (Fin 2))
        (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace),
        (wallLine r).toQuaternionBundle.IsConnection f →
        (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ (a v'))
          (fun x => wallTranslate r σ (a v) x + f x) → ∀ d ≤ δ,
        (eLpNorm f 2 (wallMetric r).volume).toReal ≤ d →
        (eLpNorm f 4 (wallMetric r).volume).toReal ≤ d →
        ∃ (m : Fin 2 → ℤ) (w : ℂ), (∀ i, |σ i - (τ i + m i * 2)| ≤ C * d) ∧
          ‖v - w • v'‖ ≤ C * d := by
  have hb := (h.isSolution hv).isConnection
  obtain ⟨C₁, h1⟩ := h.exists_norm_sub_le hv
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h2⟩ := exists_shiftForm_sub_le hb
  refine ⟨max 2 (|C₁| * (C₂ * 4 + 8)), min ε (δ₂ / 5), lt_min hε0 (by positivity),
    fun v' hv' τ f hf hvf d hd hd2 hd4 => ?_⟩
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg.trans hd2
  have hdε : d ≤ ε := hd.trans (min_le_left _ _)
  have hdδ : d ≤ δ₂ / 5 := hd.trans (min_le_right _ _)
  have ha := (h.isSolution hv').isConnection
  obtain ⟨m, κ, c, h3, h4, h5⟩ := hK.exists_shiftForm_sub_le hr0 hr ha hb hf (h.isCoclosed hv')
    (h.isCoclosed hv) (h.integral_eq_zero hv') (h.integral_eq_zero hv) hvf hε
      (by linarith [(h.eLpNorm_le hv').1, (h.eLpNorm_le hv).1])
      (by linarith [(h.eLpNorm_le hv').2, (h.eLpNorm_le hv).2])
  have h6 : ‖κ‖ ≤ 4 * d := by
    have h7 (i) : ‖κ i‖ ^ 2 ≤ (2 * d) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ((h4 i).trans (by linarith))
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [h7 0, h7 1]⟩
  have h7 := h2 κ (by linarith)
  have hcv : (c : ℂ) • v' ≠ 0 := smul_ne_zero (Circle.coe_ne_zero c) hv'
  obtain ⟨t, ht⟩ := h1 _ hcv
  rw [h.apply_circle_smul hv'] at ht
  have h8 : (eLpNorm (fun x => a v x - phaseForm c (a v') x) 2 (wallMetric r).volume).toReal ≤
      (C₂ * 4 + 8) * d := by
    have h9 : MemLp (fun x => shiftForm κ (a v) x - a v x) 2 (wallMetric r).volume :=
      ((isConnection_shiftForm (τ := κ) hb).1.sub hb.1).memLp 2 (.of_compactSpace _)
    have h10 : MemLp (fun x => shiftForm κ (a v) x - phaseForm c (a v') x) 2
        (wallMetric r).volume := ((isConnection_shiftForm (τ := κ) hb).1.sub
      (isConnection_phaseForm c ha).1).memLp 2 (.of_compactSpace _)
    have h11 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h10.2.ne, h9.2.ne⟩)
      (eLpNorm_sub_le h10.1 h9.1 one_le_two)
    rw [ENNReal.toReal_add h10.2.ne h9.2.ne] at h11
    have h12 : (fun x => shiftForm κ (a v) x - phaseForm c (a v') x) -
        (fun x => shiftForm κ (a v) x - a v x) = fun x => a v x - phaseForm c (a v') x :=
      funext fun x => sub_sub_sub_cancel_left _ _ _
    rw [h12] at h11
    nlinarith [mul_le_mul_of_nonneg_left h6 hC₂]
  refine ⟨m, t * c, fun i => ?_, ?_⟩
  · rw [h3 i, show τ i + 2 * m i + κ i - (τ i + m i * 2) = κ i by ring]
    nlinarith [h4 i, le_max_left 2 (|C₁| * (C₂ * 4 + 8))]
  · rw [mul_smul, Complex.coe_smul]
    refine ht.trans ((mul_le_mul (le_abs_self _) h8 ENNReal.toReal_nonneg (abs_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd0

end IsPlaneFamily

end FurtherProofs.InstantonKnot
