/-
The radial extension of Lorentz maps to space.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerMap

/-!
# Lorentz maps and space

A linear map which preserves the Lorentz form and the future acts on the directions of space by a
conformal map of the sphere.  Extended radially it is a homeomorphism of space, smooth with smooth
inverse off the origin.

## Main definition

* `GaugeAnalysis.WebAtlas.radial`: the radial extension.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- The Lorentz form on time and space. -/
def lorentz : (ℝ × E3) →ₗ[ℝ] (ℝ × E3) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => ⟪a.2, b.2⟫ - a.1 * b.1)
    (fun a b c => by simp [inner_add_left]; ring)
    (fun s a b => by simp [inner_smul_left]; ring)
    (fun a b c => by simp [inner_add_right]; ring)
    (fun s a b => by simp [inner_smul_right]; ring)

theorem lorentz_apply (a b : ℝ × E3) : lorentz a b = ⟪a.2, b.2⟫ - a.1 * b.1 := rfl

theorem lorentz_null {a : ℝ × E3} (ha : ‖a.2‖ = |a.1|) : lorentz a a = 0 := by
  rw [lorentz_apply, real_inner_self_eq_norm_sq, ha, sq_abs, pow_two, sub_self]

/-- A linear map that preserves the Lorentz form and two future null rays preserves the future
null cone: future null vectors go to future null vectors. -/
theorem future_map {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b) {n₀ n₁ : E3} (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    (hne : n₀ ≠ n₁) {c₀ c₁ : ℝ} {m₀ m₁ : E3} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hm₀ : ‖m₀‖ = 1)
    (hm₁ : ‖m₁‖ = 1) (h₀ : L (1, n₀) = c₀ • (1, m₀)) (h₁ : L (1, n₁) = c₁ • (1, m₁)) {x : E3}
    (hx : x ≠ 0) :
    0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1 := by
  set v : ℝ × E3 := (‖x‖, x) with hv
  have hnull : ‖(L v).2‖ = |(L v).1| := by
    have h := hL v v
    rw [lorentz_null (a := v) (by simp [hv]), lorentz_apply, real_inner_self_eq_norm_sq,
      sub_eq_zero, ← pow_two, sq_eq_sq_iff_abs_eq_abs, abs_norm] at h
    exact h
  by_contra hcon
  have hle : (L v).1 ≤ 0 := by
    by_contra h
    push Not at h
    exact hcon ⟨h, hnull.trans (abs_of_pos h)⟩
  -- the sign of the products with the two null vectors forces `x` onto both rays
  have key : ∀ (n m : E3) (c : ℝ), ‖n‖ = 1 → ‖m‖ = 1 → 0 < c → L (1, n) = c • (1, m) →
      x = ‖x‖ • n := by
    intro n m c hn hm hc hLn
    have h1 : 0 ≤ lorentz v (1, n) := by
      rw [← hL, hLn, map_smul, smul_eq_mul, lorentz_apply]
      refine mul_nonneg hc.le ?_
      have := abs_real_inner_le_norm (L v).2 m
      rw [hm, mul_one, hnull, abs_of_nonpos hle] at this
      simp only [mul_one]
      linarith [(abs_le.1 this).1]
    rw [lorentz_apply] at h1
    simp only [hv, mul_one] at h1
    have h2 : ‖x - ‖x‖ • n‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn, norm_norm]
      nlinarith [norm_nonneg x]
    rw [← sub_eq_zero, ← norm_eq_zero]
    nlinarith [norm_nonneg (x - ‖x‖ • n)]
  refine hne (smul_right_injective E3 (norm_ne_zero_iff.2 hx) ?_)
  exact (key n₀ m₀ c₀ hn₀ hm₀ hc₀ h₀).symm.trans (key n₁ m₁ c₁ hn₁ hm₁ hc₁ h₁)

/-- The radial extension of the action on directions of a map of the future null cone. -/
def radial (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) (x : E3) : E3 :=
  (‖x‖ / (L (‖x‖, x)).1) • (L (‖x‖, x)).2

theorem norm_radial {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) (x : E3) :
    ‖radial L x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  obtain ⟨ht, hn⟩ := h x hx
  rw [radial, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (div_pos (norm_pos_iff.2 hx) ht),
    div_mul_cancel₀ _ ht.ne']

theorem radial_left_inverse {L L' : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)} (hLL' : ∀ a, L' (L a) = a)
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) (x : E3) :
    radial L' (radial L x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  obtain ⟨ht, -⟩ := h x hx
  set a := ‖x‖ / (L (‖x‖, x)).1 with ha
  have e : (‖radial L x‖, radial L x) = a • L (‖x‖, x) := by
    rw [norm_radial h]
    refine Prod.ext ?_ rfl
    simp [ha, div_mul_cancel₀ _ ht.ne']
  have h0 : a ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 hx) ht.ne'
  rw [radial, e, map_smul, hLL', norm_radial h]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [smul_smul]
  field_simp
  simp

theorem continuous_radial {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) :
    Continuous (radial L) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show radial L 0 = 0 by simp [radial]]
    exact squeeze_zero_norm (fun y => (norm_radial h y).le)
      (by simpa using (continuous_norm (E := E3)).tendsto 0)
  · have hc : Continuous fun y : E3 => L (‖y‖, y) :=
      L.continuous_of_finiteDimensional.comp (continuous_norm.prodMk continuous_id)
    exact (continuous_norm.continuousAt.div hc.fst.continuousAt (h x hx).1.ne').smul
      hc.snd.continuousAt

theorem smoothNear_radial {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) {x : E3}
    (hx : x ≠ 0) : SmoothNear (radial L) x := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hn : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖) y := contDiffAt_norm ℝ hy
  have hL : ContDiffAt ℝ ∞ (fun z : E3 => L (‖z‖, z)) y :=
    (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt.comp y (hn.prodMk contDiffAt_id)
  exact (hn.div hL.fst (h y hy).1.ne').smul hL.snd

/-- Null vectors with three different directions in a plane and a unit normal to the plane give a
basis of time and space. -/
theorem linearIndependent_null {e : Fin 3 → E3} (he : ∀ i, ‖e i‖ = 1)
    (hne : ∀ i j, i ≠ j → e i ≠ e j) {n : E3} (hn : ‖n‖ = 1) (hperp : ∀ i, ⟪e i, n⟫ = 0) :
    LinearIndependent ℝ ![((1 : ℝ), e 0), (1, e 1), (1, e 2), (0, n)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
  have g3 : g 3 = 0 := by
    have := congrArg (fun a => lorentz a ((0 : ℝ), n)) hg
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lorentz_apply,
      map_zero, LinearMap.zero_apply] at this
    simpa [hperp, real_inner_self_eq_norm_sq, hn] using this
  have g' : ∀ j, g 0 * (⟪e 0, e j⟫ - 1) + g 1 * (⟪e 1, e j⟫ - 1) + g 2 * (⟪e 2, e j⟫ - 1) = 0 := by
    intro j
    have := congrArg (fun a => lorentz a ((1 : ℝ), e j)) hg
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lorentz_apply,
      map_zero, LinearMap.zero_apply] at this
    simpa [g3] using this
  have self : ∀ i, ⟪e i, e i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have neg : ∀ i j, i ≠ j → ⟪e i, e j⟫ - 1 ≠ 0 := fun i j hij h =>
    hne i j hij ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (he i) (he j)).1 (by linarith))
  have a := g' 0
  have b := g' 1
  have c := g' 2
  simp only [self, sub_self, mul_zero, zero_add, add_zero] at a b c
  rw [real_inner_comm (e 0) (e 1), real_inner_comm (e 0) (e 2)] at a
  rw [real_inner_comm (e 1) (e 2)] at b
  have u := neg 0 1 (by decide)
  have v := neg 0 2 (by decide)
  have w := neg 1 2 (by decide)
  set A := ⟪e 0, e 1⟫ - 1
  set B := ⟪e 0, e 2⟫ - 1
  set C := ⟪e 1, e 2⟫ - 1
  have g0 : g 0 = 0 := by
    have : (2 * A * B) * g 0 = 0 := by linear_combination A * c + B * b - C * a
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero u) v)
  have g1 : g 1 = 0 := by
    have : (2 * A * C) * g 1 = 0 := by linear_combination A * c + C * a - B * b
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero u) w)
  have g2 : g 2 = 0 := by
    have : B * g 2 = 0 := by linear_combination a - A * g1
    exact (mul_eq_zero.1 this).resolve_left v
  intro i
  fin_cases i <;> assumption

theorem norm_modelDirections (k : Fin 3) : ‖modelDirections k‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_sq_eq]
  fin_cases k <;> simp [modelDirections, sq3]

theorem modelDirections_ne (i j : Fin 3) (h : i ≠ j) : modelDirections i ≠ modelDirections j := by
  intro e
  have h0 := congrArg (fun p : E3 => p 0) e
  have h2 := congrArg (fun p : E3 => p 2) e
  fin_cases i <;> fin_cases j <;> simp [modelDirections] at h h0 h2 ⊢ <;> linarith

end GaugeAnalysis.WebAtlas

end
