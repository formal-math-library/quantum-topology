import Canon.Lemmas.HigherFusion.GappedBoundary.ChartBordism
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arms: arcs with the two ends of a point, and the point

An arm is a parabola `t₀ = 1/2 ± u²` in the plane of `(x, t₀)`, times the directions `t₁` and
`t₂`. Its height is `u` at the beginning of a family and `u / √D(1/2 + u²)` at the end, where it
is constant far from the vertex, so that the ends of the arm are products with a pair of points.
The frame goes from the parameters to the unit tangent and the two normal coordinates.

## Main definitions

* `HigherFusion.Arm.chart`: the family of arms.
* `HigherFusion.Arm.arcChart`, `HigherFusion.Arm.mirrorArcChart`, `HigherFusion.Arm.tentChart`:
  the arm with product ends, opening to either side, and the parabola.
* `HigherFusion.Arm.turnChart`, `HigherFusion.Arm.pointChart`: the point with its frame turning
  from the half turn to the standard one, and at the half turn.

## Main results

* `HigherFusion.Arm.isBordism_chart`, `HigherFusion.Arm.isBordism_turnChart`
-/

open CategoryTheory Bundle
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arm

open HigherBord BdryChart

/-- The denominator: `1` up to `7/12` and `6 (t - 1/2)` from `2/3` on. -/
def denom (t : ℝ) : ℝ :=
  1 + Real.smoothTransition (12 * (t - 7 / 12)) * (6 * (t - 1 / 2) - 1)

/-- The denominator is smooth. -/
theorem contDiff_denom : ContDiff ℝ ∞ denom :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

/-- The denominator is at least `1/2`. -/
theorem half_le_denom (t : ℝ) : 1 / 2 ≤ denom t := by
  unfold denom
  rcases le_total t (7 / 12) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith [mul_le_mul_of_nonneg_left (show -(1 / 2) ≤ 6 * (t - 1 / 2) - 1 by linarith)
        (Real.smoothTransition.nonneg (12 * (t - 7 / 12))),
      Real.smoothTransition.le_one (12 * (t - 7 / 12))]

/-- The denominator at the time `τ`, from `1` to `denom`. -/
def denomAt (τ t : ℝ) : ℝ := 1 + Real.smoothTransition τ * (denom t - 1)

/-- The moving denominator is positive. -/
theorem denomAt_pos (τ t : ℝ) : 0 < denomAt τ t := by
  unfold denomAt
  nlinarith [mul_le_mul_of_nonneg_left (show -(1 / 2) ≤ denom t - 1 by linarith [half_le_denom t])
      (Real.smoothTransition.nonneg τ), Real.smoothTransition.le_one τ]

/-- The moving denominator is smooth. -/
theorem contDiff_denomAt : ContDiff ℝ ∞ (Function.uncurry denomAt) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_denom.comp contDiff_snd).sub contDiff_const))

/-- The height of the arm with product ends. -/
def height (u : ℝ) : ℝ := u / Real.sqrt (denom (1 / 2 + u ^ 2))

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_id.div ((contDiff_denom.comp (by fun_prop)).sqrt fun u =>
      (lt_of_lt_of_le (by norm_num) (half_le_denom _)).ne')
    fun u => (Real.sqrt_pos.2 (by linarith [half_le_denom (1 / 2 + u ^ 2)])).ne'

/-- The length of the velocity of the arm with product ends. -/
def speed (u : ℝ) : ℝ := Real.sqrt (deriv height u ^ 2 + 4 * u ^ 2)

/-- The speed is positive. -/
theorem speed_pos (u : ℝ) : 0 < speed u := by
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne u 0 with rfl | hu
  · have he : height =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Ioo_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
      rw [height, denom, Real.smoothTransition.zero_of_nonpos (by nlinarith [hu.1, hu.2])]
      simp
    rw [he.deriv_eq]
    simp
  · positivity

/-- The speed is continuous. -/
theorem continuous_speed : Continuous speed :=
  (((contDiff_height.continuous_deriv (by simp)).pow 2).add (by fun_prop)).sqrt

/-- The points of the family of arms. -/
def pos (ε : ℝ) (q : ℝ × (Fin 3 → ℝ)) : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  (fun _ => q.2 0 / Real.sqrt (denomAt q.1 (1 / 2 + q.2 0 ^ 2)),
    ![1 / 2 + ε * q.2 0 ^ 2, q.2 1, q.2 2])

/-- The bases of the family of arms. -/
def basis (ε : ℝ) (q : ℝ × (Fin 3 → ℝ)) (i : Fin 3) : Fin 3 → ℝ :=
  Pi.single i (![1 - Real.smoothTransition q.1 + Real.smoothTransition q.1 * (speed (q.2 0))⁻¹,
    -ε, 1] i)

/-- The family of arms, opening to the right for `ε = 1` and to the left for `ε = -1`. -/
def chart (ε : ℝ) (hε : ε * ε = 1) : BdryChart 2 0 where
  pos := pos ε
  coord q := ![q.2.1 0 * Real.sqrt (denomAt q.1 (1 / 2 + ε * (q.2.2 0 - 1 / 2))),
    q.2.2 1, q.2.2 2]
  basis := basis ε
  contDiff_pos := by
    have hD : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => denomAt q.1 (1 / 2 + q.2 0 ^ 2) :=
      contDiff_denomAt.comp (contDiff_fst.prodMk (by fun_prop))
    refine (contDiff_pi.2 fun _ => ?_).prodMk (contDiff_pi.2 fun i => ?_)
    · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 0).div
        (hD.sqrt fun q => (denomAt_pos _ _).ne') fun q => (Real.sqrt_pos.2 (denomAt_pos _ _)).ne'
    · fin_cases i <;> simp <;> fun_prop
  contDiff_coord := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (by fun_prop : ContDiff ℝ ∞
        fun q : ℝ × (Fin 1 → ℝ) × (Fin 3 → ℝ) => q.2.1 0).mul
        ((contDiff_denomAt.comp (contDiff_fst.prodMk (by fun_prop))).sqrt fun q =>
          (denomAt_pos _ _).ne')
    · simp
      fun_prop
    · simp
      fun_prop
  coord_pos q := by
    funext i
    fin_cases i
    · have h : 1 / 2 + ε * ((1 / 2 + ε * q.2 0 ^ 2) - 1 / 2) = 1 / 2 + q.2 0 ^ 2 := by
        linear_combination q.2 0 ^ 2 * hε
      simp only [pos, Fin.zero_eta, Matrix.cons_val_zero, h]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (denomAt_pos _ _)).ne'
    · simp [pos]
    · simp [pos]
  continuous_basis := by
    have hσ : Continuous fun q : ℝ × (Fin 3 → ℝ) => Real.smoothTransition q.1 :=
      Real.smoothTransition.continuous.comp continuous_fst
    have hs : Continuous fun q : ℝ × (Fin 3 → ℝ) => (speed (q.2 0))⁻¹ :=
      (continuous_speed.comp (by fun_prop)).inv₀ fun q => (speed_pos _).ne'
    refine continuous_pi fun i => ?_
    unfold basis
    refine (continuous_single i).comp ?_
    fin_cases i
    · exact (continuous_const.sub hσ).add (hσ.mul hs)
    · simp
      fun_prop
    · simp
      fun_prop
  linearIndependent_basis q := by
    have hne : ∀ i : Fin 3, ![1 - Real.smoothTransition q.1 +
        Real.smoothTransition q.1 * (speed (q.2 0))⁻¹, -ε, 1] i ≠ 0 := fun i => by
      fin_cases i
      · refine (ne_of_gt ?_)
        have h₁ := Real.smoothTransition.le_one q.1
        have hs : 0 < (speed (q.2 0))⁻¹ := inv_pos.2 (speed_pos _)
        show 0 < 1 - Real.smoothTransition q.1 + Real.smoothTransition q.1 * (speed (q.2 0))⁻¹
        rcases h₁.eq_or_lt with h | h
        · rw [h]
          linarith
        · nlinarith [Real.smoothTransition.nonneg q.1]
      · intro h
        have : ε = 0 := neg_eq_zero.1 h
        simp [this] at hε
      · simp
    exact Pi.linearIndependent_single_of_ne_zero hne

/-- The derivative of the family along the parameters of the directions `1` and `2`. -/
theorem deriv_chart {ε : ℝ} (hε : ε * ε = 1) (τ : ℝ) (p v : Fin 3 → ℝ) :
    ((chart ε hε).deriv (τ, p) v).2 = ![2 * ε * p 0 * v 0, v 1, v 2] := by
  have e : ∀ i, HasDerivAt (fun η : ℝ => p i + η * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hx : HasDerivAt (fun η : ℝ => (pos ε (τ, p + η • v)).1)
      (fderiv ℝ (pos ε) (τ, p) (0, v)).1 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun η : ℝ => ((τ, p + η • v) : ℝ × (Fin 3 → ℝ))) 0
      ((chart ε hε).contDiff_pos.differentiable (by simp) (τ, p)).hasFDerivAt.fst
      ((hasDerivAt_const (0 : ℝ) τ).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p))
      (by simp) |>.congr_deriv (by simp; rfl)
  have hy : HasDerivAt (fun η : ℝ => (pos ε (τ, p + η • v)).2)
      ![2 * ε * p 0 * v 0, v 1, v 2] 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine ((((e 0).pow 2).const_mul ε).const_add (1 / 2)).congr_deriv ?_
      simp
      ring
    · exact e 1
    · exact e 2
  exact congrArg Prod.snd ((chart ε hε).deriv_apply_eq (q := (τ, p)) (v := v) (hx.prodMk hy))

/-- The arm opening to the right with product ends. -/
def arcChart : BdryChart 2 0 := (chart 1 (one_mul 1)).at_ 1

/-- The arm opening to the left with product ends. -/
def mirrorArcChart : BdryChart 2 0 := (chart (-1) (by norm_num)).at_ 1

/-- The parabola opening to the right. -/
def tentChart : BdryChart 2 0 := (chart 1 (one_mul 1)).at_ 0

/-- The points of the arm opening to the right. -/
theorem arcChart_pos (τ : ℝ) (p : Fin 3 → ℝ) : arcChart.pos (τ, p) =
    (fun _ => p 0 / Real.sqrt (denom (1 / 2 + p 0 ^ 2)), ![1 / 2 + p 0 ^ 2, p 1, p 2]) := by
  simp [arcChart, BdryChart.at_, chart, pos, denomAt]

/-- The bases of the arm opening to the right. -/
theorem arcChart_basis (τ : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    arcChart.basis (τ, p) i = Pi.single i (![(speed (p 0))⁻¹, -1, 1] i) := by
  simp [arcChart, BdryChart.at_, chart, basis]

/-- The points of the arm opening to the left. -/
theorem mirrorArcChart_pos (τ : ℝ) (p : Fin 3 → ℝ) : mirrorArcChart.pos (τ, p) =
    (fun _ => p 0 / Real.sqrt (denom (1 / 2 + p 0 ^ 2)), ![1 / 2 - p 0 ^ 2, p 1, p 2]) := by
  simp [mirrorArcChart, BdryChart.at_, chart, pos, denomAt, sub_eq_add_neg]

/-- The bases of the arm opening to the left. -/
theorem mirrorArcChart_basis (τ : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    mirrorArcChart.basis (τ, p) i = Pi.single i (![(speed (p 0))⁻¹, 1, 1] i) := by
  simp [mirrorArcChart, BdryChart.at_, chart, basis]

/-- The points of the parabola. -/
theorem tentChart_pos (τ : ℝ) (p : Fin 3 → ℝ) :
    tentChart.pos (τ, p) = (fun _ => p 0, ![1 / 2 + p 0 ^ 2, p 1, p 2]) := by
  simp [tentChart, BdryChart.at_, chart, pos, denomAt]

/-- The bases of the parabola. -/
theorem tentChart_basis (τ : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    tentChart.basis (τ, p) i = Pi.single i (![1, -1, 1] i) := by
  simp [tentChart, BdryChart.at_, chart, basis]

variable {k : Fin 3 → ℕ} {J J' : ∀ i, IntSimplex (k i) 0}

/-- Arms are bordisms when the cuts of the direction `0` miss the vertex. -/
theorem isBordism_chart {ε : ℝ} (hε : ε * ε = 1)
    (hv : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      1 / 2 < intA J J' τ 0 j ∨ intB J J' τ 0 j < 1 / 2) : (chart ε hε).IsBordism J J' where
  isBounded := by
    have hc : ∀ f : ℝ → ℝ, Continuous f → ∃ M, ∀ τ ∈ Set.Icc (0 : ℝ) 1, |f τ| ≤ M := fun f hf =>
      isCompact_Icc.exists_bound_of_continuousOn (f := f) hf.continuousOn
    obtain ⟨A, hA⟩ := hc (fun τ => intA J J' τ 0 0) (by unfold intA; fun_prop)
    obtain ⟨B, hB⟩ := hc (fun τ => intB J J' τ 0 (Fin.last _)) (by unfold intB; fun_prop)
    refine ⟨2 * (A + B + 2), fun τ hτ p hp => ?_⟩
    have h₁ : intA J J' τ 0 0 < 1 / 2 + ε * p 0 ^ 2 := (hp 0).1
    have h₂ : 1 / 2 + ε * p 0 ^ 2 < intB J J' τ 0 (Fin.last _) := (hp 0).2
    have hu : p 0 ^ 2 ≤ A + B + 1 := by
      have ha := abs_le.1 (hA τ hτ)
      have hb := abs_le.1 (hB τ hτ)
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith
    have hs : 1 / 2 ≤ Real.sqrt (denomAt τ (1 / 2 + p 0 ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := mul_le_mul_of_nonneg_left
        (show -(1 / 2) ≤ denom (1 / 2 + p 0 ^ 2) - 1 by linarith [half_le_denom (1 / 2 + p 0 ^ 2)])
        (Real.smoothTransition.nonneg τ)
      unfold denomAt
      nlinarith [Real.smoothTransition.le_one τ]
    refine (pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg (p 0)])).2 fun _ => ?_
    show |p 0 / Real.sqrt (denomAt τ (1 / 2 + p 0 ^ 2))| ≤ 2 * (A + B + 2)
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith)]
    have : |p 0| ≤ A + B + 2 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg (p 0 + 1)], by nlinarith [sq_nonneg (p 0 - 1)]⟩
    nlinarith [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2 * (A + B + 2) by linarith [abs_nonneg (p 0)])]
  cut i j τ hτ p _ hA hB t := by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i ≠ 0) with rfl | hi
    · have hu : p 0 ≠ 0 := by
        intro h
        have h₁ : intA J J' τ 0 j ≤ 1 / 2 + ε * p 0 ^ 2 := hA
        have h₂ : 1 / 2 + ε * p 0 ^ 2 ≤ intB J J' τ 0 j := hB
        rw [h] at h₁ h₂
        rcases hv j τ hτ with h' | h' <;> linarith
      refine ⟨![t 0 / (2 * ε * p 0), t 1, t 2], fun m _ => ?_⟩
      rw [deriv_chart]
      have he : ε ≠ 0 := fun h => by simp [h] at hε
      fin_cases m <;> simp
      field_simp
    · refine ⟨![0, t 1, t 2], fun m hm => ?_⟩
      rw [deriv_chart]
      fin_cases m <;> simp
      exact absurd (le_antisymm hm (Fin.zero_le i)) hi

/-- A stopped arm is a bordism under the same condition. -/
theorem isBordism_at {ε : ℝ} (hε : ε * ε = 1) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ j, 1 / 2 < (J 0).a j (ExtSimplex.vertex 0) ∨ (J 0).b j (ExtSimplex.vertex 0) < 1 / 2) :
    ((chart ε hε).at_ τ₀).IsBordism J J := by
  have h := isBordism_chart (J := J) (J' := J) hε fun j τ _ => by
    rw [intA_self, intB_self]
    exact hv j
  have hbox : ∀ {τ : ℝ} {x : Fin 3 → ℝ}, x ∈ box J J τ → x ∈ box J J τ₀ := fun {τ x} hx i => by
    have := hx i
    rwa [intA_self, intB_self] at this ⊢
  constructor
  · obtain ⟨R, hR⟩ := h.isBounded
    exact ⟨R, fun τ _ p hp => hR τ₀ hτ₀ p (hbox hp)⟩
  · intro i j τ _ p hp hA hB t
    rw [intA_self] at hA
    rw [intB_self] at hB
    obtain ⟨v, hv'⟩ := h.cut i j τ₀ hτ₀ p (hbox hp) (by rwa [intA_self]) (by rwa [intB_self]) t
    exact ⟨v, fun m hm => by rw [deriv_at]; exact hv' m hm⟩

/-- The points of the turning point. -/
def turnPos (q : ℝ × (Fin 3 → ℝ)) : (Fin 1 → ℝ) × (Fin 3 → ℝ) := (0, q.2)

/-- The bases of the turning point. -/
def turnBasis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  ![![-Real.cos (Real.pi * Real.smoothTransition q.1),
      -Real.sin (Real.pi * Real.smoothTransition q.1), 0],
    ![Real.sin (Real.pi * Real.smoothTransition q.1),
      -Real.cos (Real.pi * Real.smoothTransition q.1), 0],
    ![0, 0, 1]]

/-- The point with its frame turning from the half turn to the standard one. -/
def turnChart : BdryChart 2 0 where
  pos := turnPos
  coord q := q.2.2
  basis := turnBasis
  contDiff_pos := contDiff_const.prodMk contDiff_snd
  contDiff_coord := by fun_prop
  coord_pos _ := rfl
  continuous_basis := by
    have hσ : Continuous fun q : ℝ × (Fin 3 → ℝ) => Real.smoothTransition q.1 :=
      Real.smoothTransition.continuous.comp continuous_fst
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [turnBasis] <;> fun_prop
  linearIndependent_basis q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [turnBasis, Fin.sum_univ_three] at h0 h1 h2
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * Real.smoothTransition q.1)
    generalize Real.sin (Real.pi * Real.smoothTransition q.1) = s at h0 h1 hsc
    generalize Real.cos (Real.pi * Real.smoothTransition q.1) = c at h0 h1 hsc
    intro i
    fin_cases i
    · simp
      linear_combination (-c) * h0 + (-s) * h1 - g 0 * hsc
    · simp
      linear_combination s * h0 + (-c) * h1 - g 1 * hsc
    · simpa using h2

/-- The point with its frame half turned. -/
def pointChart : BdryChart 2 0 := turnChart.at_ 0

/-- The bases of the half-turned point. -/
theorem pointChart_basis (τ : ℝ) (p : Fin 3 → ℝ) :
    pointChart.basis (τ, p) = ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  simp [pointChart, BdryChart.at_, turnChart, turnBasis]

/-- The derivative of the turning point. -/
theorem deriv_turnChart (q : ℝ × (Fin 3 → ℝ)) (v : Fin 3 → ℝ) : turnChart.deriv q v = (0, v) :=
  deriv_apply_eq _ ((hasDerivAt_const _ _).prodMk
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2))

/-- The turning point is a bordism over any intervals. -/
theorem isBordism_turnChart : turnChart.IsBordism J J' where
  isBounded := ⟨0, fun _ _ _ _ => le_of_eq norm_zero⟩
  cut _ _ _ _ _ _ _ _ t := ⟨t, fun _ _ => by rw [deriv_turnChart]⟩

/-- The half-turned point is a bordism over any intervals. -/
theorem isBordism_pointChart : pointChart.IsBordism J J' where
  isBounded := ⟨0, fun _ _ _ _ => le_of_eq norm_zero⟩
  cut _ _ _ _ _ _ _ _ t := ⟨t, fun _ _ => by rw [pointChart, deriv_at, deriv_turnChart]⟩

end HigherFusion.Arm

end
