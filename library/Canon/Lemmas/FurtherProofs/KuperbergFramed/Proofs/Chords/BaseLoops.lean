/-
Loops near the base points.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.Loops

/-!
# Loops near the base points

The lines of two charts run near a point `p` outside their source, and do not approach the plane
`x 0 = 0` of a third chart at `p` too fast. A point moves along a line of the second chart and is
pushed away from this plane. If the push is strong enough, then the chord of this movement never
points against the lines of the first chart.

## Main definitions

* `IsGrowing`: the condition on the lines.

## Main results

* `IsShortBelow.eventually_not_loop_base`: there are no loops.
* `eventually_velocity_base`: the velocities of the moving points.
-/

open Set Metric Filter Function Topology Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- A strong push outweighs a slow approach to the plane `x 0 = 0`. -/
theorem le_abs_of_push {q z y : VecThree} {C c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hC : C = 2 * c + 2 * μ) (hz : C * |z 0| ≤ 1 / 4) (hd : c * ‖z - q‖ ≤ 1 / 4)
    (hqz : |q 0| * (1 - c * ‖z - q‖) ≤ |z 0|)
    (hy : y = z + (C * ‖z - q‖ * z 0) • EuclideanSpace.single 0 1) :
    |q 0| * (1 + μ * ‖y - q‖) ≤ |y 0| ∧ ‖y - z‖ ≤ ‖z - q‖ / 4 := by
  have hC0 : 0 ≤ C := by linarith
  have hd0 := norm_nonneg (z - q)
  have h1 : ‖y - z‖ ≤ ‖z - q‖ / 4 := by
    rw [hy, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul,
      Real.norm_of_nonneg (mul_nonneg hC0 hd0), Real.norm_eq_abs]
    nlinarith
  have h2 : |y 0| = |z 0| * (1 + C * ‖z - q‖) := by
    have h3 : y 0 = z 0 * (1 + C * ‖z - q‖) := by
      rw [hy]
      simp
      ring
    rw [h3, abs_mul, abs_of_nonneg (a := 1 + C * ‖z - q‖) (by positivity)]
  have h3 : ‖y - q‖ ≤ 5 / 4 * ‖z - q‖ := by
    have h4 := norm_add_le (y - z) (z - q)
    rw [sub_add_sub_cancel] at h4
    linarith
  refine ⟨?_, h1⟩
  have h4 : 1 + μ * ‖y - q‖ ≤ (1 - c * ‖z - q‖) * (1 + C * ‖z - q‖) := by
    have h5 := mul_le_mul_of_nonneg_left h3 hμ
    have h6 := mul_le_mul_of_nonneg_right hd (mul_nonneg hC0 hd0)
    rw [hC] at h6 ⊢
    nlinarith [mul_nonneg hc hd0, mul_nonneg hμ hd0]
  rw [h2]
  calc |q 0| * (1 + μ * ‖y - q‖) ≤ |q 0| * ((1 - c * ‖z - q‖) * (1 + C * ‖z - q‖)) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = |q 0| * (1 - c * ‖z - q‖) * (1 + C * ‖z - q‖) := by ring
    _ ≤ |z 0| * (1 + C * ‖z - q‖) := mul_le_mul_of_nonneg_right hqz (by positivity)

/-- Growth and slow approach exclude each other. -/
theorem false_of_growth {x η e c μ : ℝ} (hx : 0 < x) (he : 0 < e) (hc : 0 ≤ c)
    (hμ : μ = 2 * c + 1) (hce : c * e ≤ 1 / 4) (h1 : x * (1 + μ * e) ≤ η)
    (h2 : η * (1 - c * e) ≤ x) : False := by
  have h3 := (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - c * e)).trans h2
  have h4 : 1 < (1 + μ * e) * (1 - c * e) := by
    have h5 := mul_le_mul_of_nonneg_right hce he.le
    rw [hμ]
    nlinarith [mul_nonneg hc he.le]
  rw [mul_assoc] at h3
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {w w' φ ψ : OpenPartialHomeomorph M VecThree} {u : VecThree} {Y : M → M → M} {p q : M}

/-- The derivative of the distance from the plane along a curve on which it grows. -/
theorem mul_norm_fderiv_le (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hqφ : q ∈ φ.source)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source) {y : ℝ → M}
    (hy : ∀ᶠ s in 𝓝[>] 0, y s ∈ w.source) {Z : VecThree}
    (hZ : Tendsto (fun s : ℝ => s⁻¹ • (w (y s) - w q)) (𝓝[>] 0) (𝓝 Z)) {a : ℝ}
    (h : ∀ᶠ s in 𝓝[>] 0, |φ q 0| * (1 + a * ‖φ (y s) - φ q‖) ≤ |φ (y s) 0|) :
    a * φ q 0 ^ 2 * ‖fderiv ℝ (φ ∘ w.symm) (w q) Z‖ ≤
      φ q 0 * fderiv ℝ (φ ∘ w.symm) (w q) Z 0 := by
  rcases eq_or_ne (φ q 0) 0 with h0 | h0
  · simp [h0]
  obtain ⟨h1, h2⟩ := tendsto_slope_of_velocity hw hq hy hZ (K := φ)
    (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hqφ)).of_le (by simp))
  have h3 := ((PiLp.continuous_apply 2 _ (0 : Fin 3)).tendsto _).comp h2
  refine le_of_tendsto_of_tendsto (h2.norm.const_mul (a * φ q 0 ^ 2)) (h3.const_mul (φ q 0)) ?_
  have h4 := (((PiLp.continuous_apply 2 _ (0 : Fin 3)).tendsto _).comp
    ((φ.continuousAt hqφ).tendsto.comp h1)).const_mul (φ q 0)
  filter_upwards [h, h4.eventually (lt_mem_nhds (mul_self_pos.2 h0)), self_mem_nhdsWithin]
    with s hs hs' hs0
  have hs1 : 0 < s := hs0
  have h5 := mul_le_mul_of_nonneg_left hs (abs_nonneg (φ q 0))
  rw [← abs_mul, abs_of_pos (a := φ q 0 * φ (y s) 0) hs', ← mul_assoc, abs_mul_abs_self] at h5
  simp only [comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg hs1.le, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 hs1).le
  nlinarith

/-- Near the point `p` the distance from the plane `x 0 = 0` of the chart `φ` does not decrease
faster along the lines of the chart `w` than with the rate `c`. -/
def IsGrowing (w φ : OpenPartialHomeomorph M VecThree) (u : VecThree) (c : ℝ) (p : M) : Prop :=
  ∃ O ∈ 𝓝 p, ∀ (v : VecThree) (r : ℝ), v ∈ w.target → 0 ≤ r →
    (∀ t ∈ Icc 0 r, w.symm (v + t • u) ∈ O) →
      |φ (w.symm v) 0| * (1 - c * ‖φ (w.symm (v + r • u)) - φ (w.symm v)‖) ≤
        |φ (w.symm (v + r • u)) 0|

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Short segments stay near their start. -/
theorem eventually_segment (hq : q ∈ w.source) (u : VecThree) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 s, w.symm (w q + t • u) ∈ N := by
  have h1 : Tendsto (fun t : ℝ => w.symm (w q + t • u)) (𝓝 0) (𝓝 q) := by
    have h2 : Tendsto (fun t : ℝ => w q + t • u) (𝓝 0) (𝓝 (w q)) := by
      have h3 : Continuous fun t : ℝ => w q + t • u := by fun_prop
      simpa using h3.tendsto 0
    have h3 := (w.continuousAt_symm (w.map_source hq)).tendsto.comp h2
    rwa [w.left_inv hq] at h3
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.eventually hN)
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs t ht
  refine hball ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt hs.2

section Base

variable {c c' : ℝ} (hb : IsShortBelow w u p) (hb' : IsShortBelow w' u p)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hs : w'.source = w.source) (hH : ∀ x ∈ w.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w.target)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpφ : p ∈ φ.source) (h0 : φ p 0 = 0)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hg : IsGrowing w φ u c p) (hg' : IsGrowing w' φ u c' p)
    (hpush : ∀ᶠ x in 𝓝 p ×ˢ 𝓝 p, Y x.1 x.2 ∈ φ.source ∧ φ (Y x.1 x.2) = φ x.2 +
      ((2 * c' + 2 * (2 * c + 1)) * ‖φ x.2 - φ x.1‖ * φ x.2 0) • EuclideanSpace.single 0 1)

include hs hpφ h0 hc hc' hg' hpush

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a base point the distance from the disc grows along the moving points. -/
theorem exists_growth_of_push : ∃ N ∈ 𝓝 p, N ⊆ φ.source ∧ (∀ q ∈ N, ∀ z ∈ N,
    c * ‖φ z - φ q‖ ≤ 1 / 4) ∧ ∀ q ∈ w.source, ∀ s : ℝ, 0 ≤ s →
      (∀ t ∈ Icc 0 s, w'.symm (w' q + t • u) ∈ N) →
        Y q (liftPoint w' u (s, q)) ∈ φ.source ∧
        |φ q 0| * (1 + (2 * c + 1) * ‖φ (Y q (liftPoint w' u (s, q))) - φ q‖) ≤
          |φ (Y q (liftPoint w' u (s, q))) 0| ∧
        ‖φ (Y q (liftPoint w' u (s, q))) - φ (liftPoint w' u (s, q))‖ ≤
          ‖φ (liftPoint w' u (s, q)) - φ q‖ / 4 := by
  obtain ⟨O, hO, hg'⟩ := hg'
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hpush
  obtain ⟨δ, hδ, hδc, hδc', hδC⟩ : ∃ δ > 0, c * (2 * δ) ≤ 1 / 4 ∧ c' * (2 * δ) ≤ 1 / 4 ∧
      (2 * c' + 2 * (2 * c + 1)) * δ ≤ 1 / 4 := by
    refine ⟨1 / (16 * (c + c' + 1)), by positivity, ?_, ?_, ?_⟩ <;>
    · field_simp
      linarith
  have hN : ∀ q ∈ φ ⁻¹' ball (φ p) δ, ∀ z ∈ φ ⁻¹' ball (φ p) δ, ‖φ z - φ q‖ ≤ 2 * δ :=
      fun q hq z hz => by
    have h1 := mem_ball_iff_norm.1 hq
    have h2 := mem_ball_iff_norm.1 hz
    have h3 := norm_sub_le_norm_sub_add_norm_sub (φ z) (φ p) (φ q)
    rw [norm_sub_rev (φ p)] at h3
    linarith
  refine ⟨O ∩ (A ∩ B) ∩ (φ.source ∩ φ ⁻¹' ball (φ p) δ), inter_mem (inter_mem hO (inter_mem hA hB))
    ((φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpφ, mem_ball_self hδ⟩), fun q hq => hq.2.1,
    fun q hq z hz => (mul_le_mul_of_nonneg_left (hN q hq.2.2 z hz.2.2) hc).trans hδc,
    fun q hq s hs0 hseg => ?_⟩
  have hq' : q ∈ w'.source := hs ▸ hq
  have hqN := hseg 0 ⟨le_rfl, hs0⟩
  rw [zero_smul, add_zero, w'.left_inv hq'] at hqN
  have hzN := hseg s ⟨hs0, le_rfl⟩
  obtain ⟨h1, h2⟩ := hAB (mk_mem_prod hqN.1.2.1 hzN.1.2.2)
  have h3 := hg' (w' q) s (w'.map_source hq') hs0 fun t ht => (hseg t ht).1.1
  rw [w'.left_inv hq'] at h3
  have h4 : |φ (w'.symm (w' q + s • u)) 0| ≤ δ := by
    have h5 := (PiLp.norm_apply_le (φ (w'.symm (w' q + s • u)) - φ p) 0).trans_lt
      (mem_ball_iff_norm.1 hzN.2.2)
    rw [PiLp.sub_apply, h0, sub_zero] at h5
    exact h5.le
  exact ⟨h1, le_abs_of_push hc' (by linarith) rfl ((mul_le_mul_of_nonneg_left h4
    (by linarith)).trans hδC) ((mul_le_mul_of_nonneg_left (hN q hqN.2.2 _ hzN.2.2) hc').trans hδc')
    h3 h2⟩

include hw hw' hH' hYU hφ hg

/-- The velocities near a base point. -/
theorem eventually_velocity_base :
    ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ Z,
      Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) →
        (2 * c + 1) * φ q 0 ^ 2 * ‖fderiv ℝ (φ ∘ w.symm) (w q) Z‖ ≤
          φ q 0 * fderiv ℝ (φ ∘ w.symm) (w q) Z 0 ∧
        -c * φ q 0 ^ 2 * ‖fderiv ℝ (φ ∘ w.symm) (w q) u‖ ≤
          φ q 0 * fderiv ℝ (φ ∘ w.symm) (w q) u 0 ∧
        -c' * φ q 0 ^ 2 * ‖fderiv ℝ (φ ∘ w'.symm) (w' q) u‖ ≤
          φ q 0 * fderiv ℝ (φ ∘ w'.symm) (w' q) u 0 ∧
        ‖fderiv ℝ (φ ∘ w.symm) (w q) Z - fderiv ℝ (φ ∘ w'.symm) (w' q) u‖ ≤
          ‖fderiv ℝ (φ ∘ w'.symm) (w' q) u‖ / 4 := by
  obtain ⟨N, hN, hNφ, -, hgr⟩ := exists_growth_of_push hs hpφ h0 hc hc' hg' hpush
  obtain ⟨O, hO, hg⟩ := hg
  obtain ⟨O', hO', hg'⟩ := hg'
  filter_upwards [eventually_eventually_nhds.2 hN, eventually_eventually_nhds.2 hO,
    eventually_eventually_nhds.2 hO'] with q hqN hqO hqO' hqU Z hZ
  have hq' : q ∈ w'.source := hs ▸ hqU
  have hqφ := hNφ hqN.self_of_nhds
  have hφq : ContMDiffAt (𝓡 3) (𝓡 3) 1 φ q :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hqφ)).of_le (by simp)
  have hz : ∀ᶠ s in 𝓝[>] (0 : ℝ), liftPoint w' u (s, q) ∈ w'.source := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    exact w'.map_target (hH' _ (w'.map_source hq') s (le_of_lt hs0))
  have hy : ∀ᶠ s in 𝓝[>] (0 : ℝ), Y q (liftPoint w' u (s, q)) ∈ w.source :=
    hz.mono fun s hz => hYU q hqU _ (hs ▸ hz)
  have hgrow := (eventually_segment hq' u hqN).mp (eventually_mem_nhdsWithin.mono
    fun s (hs0 : 0 < s) hseg => hgr q hqU s hs0.le hseg)
  have hlift : ∀ {w : OpenPartialHomeomorph M VecThree} {c : ℝ} {O : Set M}, q ∈ w.source →
      (∀ᶠ x in 𝓝 q, x ∈ O) → (∀ (v : VecThree) (r : ℝ), v ∈ w.target → 0 ≤ r →
        (∀ t ∈ Icc 0 r, w.symm (v + t • u) ∈ O) →
          |φ (w.symm v) 0| * (1 - c * ‖φ (w.symm (v + r • u)) - φ (w.symm v)‖) ≤
            |φ (w.symm (v + r • u)) 0|) → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |φ q 0| * (1 + -c * ‖φ (liftPoint w u (s, q)) - φ q‖) ≤ |φ (liftPoint w u (s, q)) 0| :=
    fun {w c O} hq hO hg => by
      filter_upwards [eventually_segment hq u hO, self_mem_nhdsWithin] with s hseg hs0
      have h1 := hg (w q) s (w.map_source hq) (le_of_lt hs0) hseg
      rwa [w.left_inv hq, sub_eq_add_neg, ← neg_mul] at h1
  refine ⟨mul_norm_fderiv_le hφ hqφ hw hqU hy hZ (hgrow.mono fun s hs => hs.2.1),
    mul_norm_fderiv_le hφ hqφ hw hqU (y := fun s => liftPoint w u (s, q)) ?_
      (tendsto_slope_liftPoint_right hqU u) (hlift hqU hqO hg),
    mul_norm_fderiv_le hφ hqφ hw' hq' hz (tendsto_slope_liftPoint_right hq' u)
      (hlift hq' hqO' hg'), ?_⟩
  · filter_upwards [eventually_segment hqU u (w.open_source.mem_nhds hqU), self_mem_nhdsWithin]
      with s hseg hs0 using hseg s ⟨le_of_lt hs0, le_rfl⟩
  · have h1 := (tendsto_slope_of_velocity hw hqU hy hZ hφq).2
    have h2 := (tendsto_slope_of_velocity hw' hq' hz (tendsto_slope_liftPoint_right hq' u) hφq).2
    refine le_of_tendsto_of_tendsto (h1.sub h2).norm (h2.norm.div_const 4) ?_
    filter_upwards [hgrow] with s hs
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs.2.2 (norm_nonneg _)

include hb hb' hH

/-- **There are no loops near the base points.** -/
theorem IsShortBelow.eventually_not_loop_base (hu : u ≠ 0) {κ : M → ℝ} {D : ℝ} (hp : IsPush ψ κ D)
    (hY : ∀ᶠ q in 𝓝 p, ∀ z, Y q z = pushPoint ψ κ D q z)
    (hne : ∀ᶠ q in 𝓝 p, q ∈ w.source → φ q 0 ≠ 0) :
    ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ l : ℝ, 0 < l →
      ¬ Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0)
        (𝓝 (-(l • u))) ∧
      ∀ s ∈ Ioc (0 : ℝ) 2, w (Y q (liftPoint w' u (s, q))) - w q ≠ -(l • u) := by
  have hvel := eventually_velocity_base hw hw' hs hH' hYU hφ hpφ h0 hc hc' hg hg' hpush
  obtain ⟨N, hN, hNφ, hNc, hgr⟩ := exists_growth_of_push hs hpφ h0 hc hc' hg' hpush
  obtain ⟨O, hO, hg⟩ := hg
  filter_upwards [hb.eventually_chord hb' hs hH hH' hYU hp hY (inter_mem hN hO),
    inter_mem hN hO, hne, hvel] with q hch hqN' hq0 hqv hqU l hl
  constructor
  · intro hZ
    obtain ⟨h1, h2, -, -⟩ := hqv hqU _ hZ
    have h3 := (map_ne_zero_iff _ (injective_fderiv_chartChange hφ hw (hNφ hqN'.1) hqU)).2 hu
    generalize fderiv ℝ (φ ∘ w.symm) (w q) = L at h1 h2 h3
    rw [map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg hl.le, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul] at h1
    have h4 : 0 < φ q 0 ^ 2 := by
      have := hq0 hqU
      positivity
    have h5 : 0 < l * φ q 0 ^ 2 * ‖L u‖ := by
      have := norm_pos_iff.2 h3
      positivity
    have h6 := mul_le_mul_of_nonneg_left h2 hl.le
    nlinarith [mul_nonneg hc h5.le]
  · intro s hs0 h1
    obtain ⟨h2, h3, h4⟩ := hch hqU s l hs0.1 hl.le h1
    obtain ⟨-, h5, -⟩ := hgr q hqU s hs0.1.le fun t ht => (h3 t ht).1
    obtain ⟨h6, h7⟩ := h2 l ⟨hl.le, le_rfl⟩
    have h8 := hg (w q - l • u) l h6 hl.le fun t ht => by
      have h9 : w q - l • u + t • u = w q - (l - t) • u := by module
      rw [h9]
      exact (h2 (l - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2
    rw [sub_add_cancel, w.left_inv hqU] at h8
    rw [h4] at h5
    refine false_of_growth (abs_pos.2 (hq0 hqU)) ?_ hc rfl (hNc q hqN'.1 _ h7.1) h5 (by
      rwa [norm_sub_rev] at h8)
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h9 => ?_)
    have h10 := congrArg w (φ.injOn (hNφ h7.1) (hNφ hqN'.1) h9)
    rw [w.right_inv h6, sub_eq_self] at h10
    exact smul_ne_zero hl.ne' hu h10

end Base

end FurtherProofs.KuperbergFramed
