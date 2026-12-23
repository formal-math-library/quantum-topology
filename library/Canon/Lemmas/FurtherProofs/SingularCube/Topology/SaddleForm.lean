/-
A 2-form that does not vanish on the tangent planes of the smooth saddle.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Arc

/-!
# A form on the saddle

The smooth saddle in the unit ball times the line is the zero set of the two equations
`InstantonFloer.CubeExample.saddleEquation`.  A constant 2-form of space-time does not vanish on its
tangent planes.  So the form orients the saddle.

## Main result

* `FurtherProofs.SingularCube.crossingForm_ne_zero`: the form on two tangent vectors.
-/

open Set Filter Topology
open scoped ContDiff
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The derivative of the bend is not negative. -/
theorem deriv_bend_nonneg (u : ℝ) : 0 ≤ deriv bend u := monotone_bend.deriv_nonneg

/-- The time function is monotone. -/
private theorem deriv_saddleTime_nonneg (t : ℝ) : 0 ≤ deriv saddleTime t := by
  refine Monotone.deriv_nonneg fun t t' h => ?_
  rcases le_or_gt t' 0 with h0 | h0
  · rw [saddleTime_of_le (by linarith), saddleTime_of_le (by linarith)]
  · rcases le_or_gt 1 t with h1 | h1
    · rw [saddleTime_of_ge (by linarith), saddleTime_of_ge (by linarith)]
    · have e : ∀ t, saddleTime t = saddleTime (max 0 (min 1 t)) := fun t => by
        rcases le_total t 0 with h2 | h2
        · rw [max_eq_left ((min_le_right _ _).trans h2), saddleTime_of_le (by linarith),
            saddleTime_of_le (by norm_num)]
        · rcases le_total 1 t with h3 | h3
          · rw [min_eq_left h3, max_eq_right zero_le_one, saddleTime_of_ge (by linarith),
              saddleTime_of_ge (by norm_num)]
          · rw [min_eq_right h3, max_eq_right h2]
      rw [e t, e t']
      exact monotoneOn_saddleTime ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        (max_le_max le_rfl (min_le_min le_rfl h))

/-- The derivative of the shear. -/
theorem hasDerivAt_shear {r : ℝ} (h : 0 ≤ r) :
    HasDerivAt shear (-((1 - deriv bend (2 - r)) * shear r ^ 3 / 4)) r := by
  have h0 := shear_radicand_pos h
  have h1 := ((hasDerivAt_id r).add ((contDiff_bend.differentiable (by simp)
    (2 - r)).hasDerivAt.comp r ((hasDerivAt_id r).const_sub 2))).div_const 2
  refine ((h1.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').congr_deriv ?_
  have h2 := Real.sqrt_pos.2 h0
  simp only [shear, Pi.add_apply, Function.comp_apply, id]
  set y := √((r + bend (2 - r)) / 2)
  field_simp
  ring

/-- The derivatives of the two equations of the saddle. -/
private theorem fderiv_saddleEquation {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} {s s' b b' : ℝ}
    (hs : s = shear (radSq q)) (hs' : s' = -((1 - b') * s ^ 3 / 4)) (hb : b = bend (2 - radSq q))
    (hb' : b' = deriv bend (2 - radSq q)) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ saddleEquation (t, q) v = Complex.equivRealProdCLM.symm
      (v.2 1 - q 2 * (s + 2 * q 0 ^ 2 * s') * v.2 0 - q 0 * (s + 2 * q 2 ^ 2 * s') * v.2 2,
        -(deriv saddleTime t * b) * v.1 - 2 * q 0 * (1 - saddleTime t * b') * v.2 0 +
          2 * q 2 * (1 + saddleTime t * b') * v.2 2) := by
  have hc : ∀ k, HasDerivAt (fun r : ℝ => q k + r * v.2 k) (v.2 k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 k)).const_add (q k)
  have hr : HasDerivAt (fun r : ℝ => (q 0 + r * v.2 0) ^ 2 + (q 2 + r * v.2 2) ^ 2)
      (2 * q 0 * v.2 0 + 2 * q 2 * v.2 2) 0 := by
    refine (((hc 0).pow 2).add ((hc 2).pow 2)).congr_deriv ?_
    simp
  have hS := HasDerivAt.comp (h₂ := shear) (0 : ℝ)
    (by simpa [radSq] using hasDerivAt_shear (radSq_nonneg q)) hr
  have hB := HasDerivAt.comp_of_eq (h₂ := bend) (0 : ℝ)
    (contDiff_bend.differentiable (by simp) (2 - radSq q)).hasDerivAt (hr.const_sub 2)
    (by simp [radSq])
  have hT := HasDerivAt.comp_of_eq (h₂ := saddleTime) (0 : ℝ)
    (contDiff_saddleTime.differentiable (by simp) t).hasDerivAt
    (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t) (by simp)
  have h := hasDerivAt_equiv_symm ((hc 1).sub (((hc 0).mul (hc 2)).mul hS))
    ((((hc 2).pow 2).sub ((hc 0).pow 2)).sub (hT.mul hB))
  refine fderiv_saddleEquation_line t q v
    ((h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_)
  · simp [saddleEquation, planeEquation, levelEquation, radSq]
  · rw [hs', hs, hb, hb']
    congr 2
    · simp [radSq]
      ring
    · simp [radSq]
      ring

/-- The sign that makes the form positive. -/
theorem neg_of_saddle {r A B s s' b b' τ τ' m n : ℝ} (hr : r = A + B) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hs : 0 < s) (hs2 : s ^ 2 * (r + b) = 2) (hs' : s' = -((1 - b') * s ^ 3 / 4))
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hτ' : 0 ≤ τ') (hl : B - A = τ * b) (hm : 0 < m) (hn : 0 < n)
    (h0 : r = 0 → 0 < τ' * b) :
    m * -(τ' * b) + n * (-2 * A * (1 - τ * b') * (s + 2 * B * s') -
      2 * B * (1 + τ * b') * (s + 2 * A * s')) < 0 := by
  have h1 : A * B * s ^ 2 ≤ r / 2 := by
    by_cases hr0 : r = 0
    · have : A = 0 := by linarith
      rw [this, hr0]
      simp
    · have h2 : 0 < r + b := by
        have : 0 < r := lt_of_le_of_ne (by linarith) (Ne.symm hr0)
        linarith
      have h3 : s ^ 2 = 2 / (r + b) := by field_simp; linarith
      rw [h3, mul_div_assoc', div_le_iff₀ h2]
      nlinarith [sq_nonneg (A - B), mul_nonneg (show 0 ≤ r by linarith) hb]
  have h2 : -2 * A * (1 - τ * b') * (s + 2 * B * s') - 2 * B * (1 + τ * b') * (s + 2 * A * s') =
      -2 * s * (r + τ * b * (τ * b') - A * B * s ^ 2 * (1 - b')) := by
    rw [hs', hr, ← hl]
    ring
  have h3 : r / 2 ≤ r + τ * b * (τ * b') - A * B * s ^ 2 * (1 - b') := by
    have h4 : 0 ≤ τ * b * (τ * b') := by
      rw [show τ * b * (τ * b') = τ ^ 2 * (b * b') by ring]
      positivity
    have h5 : 0 ≤ A * B * s ^ 2 * b' := by positivity
    linarith
  rw [h2]
  rcases (show 0 ≤ r by linarith).eq_or_lt with h4 | h4
  · have h5 := h0 h4.symm
    have h6 : 0 ≤ s * (r + τ * b * (τ * b') - A * B * s ^ 2 * (1 - b')) :=
      mul_nonneg hs.le (by linarith)
    nlinarith [mul_pos hm h5, mul_nonneg hn.le h6]
  · have h6 : 0 < s * (r + τ * b * (τ * b') - A * B * s ^ 2 * (1 - b')) :=
      mul_pos hs (by linarith)
    nlinarith [mul_nonneg hm.le (mul_nonneg hτ' hb), mul_pos hn h6]

/-- On two independent tangent vectors of the saddle the form does not vanish. -/
private theorem not_linearIndependent_of_form_eq_zero {t m n : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : saddleEquation (t, q) = 0) (hm : 0 < m) (hn : 0 < n) {u w : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : fderiv ℝ saddleEquation (t, q) u = 0) (hw : fderiv ℝ saddleEquation (t, q) w = 0)
    (hf : m * (u.2 2 * w.2 0 - u.2 0 * w.2 2) + n * (u.1 * w.2 1 - w.1 * u.2 1) = 0) :
    ¬ LinearIndependent ℝ ![u, w] := by
  obtain ⟨-, hl⟩ := saddleEquation_eq_zero.1 h
  have hr := radSq_nonneg q
  rw [fderiv_saddleEquation rfl rfl rfl rfl] at hu hw
  set s := shear (radSq q) with hs
  set b := bend (2 - radSq q) with hb
  set b' := deriv bend (2 - radSq q) with hb'
  set s' := -((1 - b') * s ^ 3 / 4) with hs'
  set τ := saddleTime t with hτ
  set τ' := deriv saddleTime t with hτ'
  have h0 : ∀ x y : ℝ, Complex.equivRealProdCLM.symm (x, y) = 0 → x = 0 ∧ y = 0 := fun x y h => by
    simpa using h
  obtain ⟨hu1, hu2⟩ := h0 _ _ hu
  obtain ⟨hw1, hw2⟩ := h0 _ _ hw
  have hneg := neg_of_saddle (r := radSq q) (A := q 0 ^ 2) (B := q 2 ^ 2) (s := s) (s' := s')
    (b := b) (b' := b') (τ := τ) (τ' := τ') rfl (sq_nonneg _) (sq_nonneg _) (shear_pos hr) ?_ rfl
    (bend_nonneg _) (deriv_bend_nonneg _) (deriv_saddleTime_nonneg t) ?_ hm hn fun hr0 => ?_
  · set H₀ := q 2 * (s + 2 * q 0 ^ 2 * s')
    set H₂ := q 0 * (s + 2 * q 2 ^ 2 * s')
    set l₀ := -2 * q 0 * (1 - τ * b')
    set l₂ := 2 * q 2 * (1 + τ * b')
    have hQ : m * -(τ' * b) + n * (H₂ * l₀ - H₀ * l₂) ≠ 0 := by
      refine ne_of_lt (lt_of_eq_of_lt ?_ hneg)
      simp only [H₀, H₂, l₀, l₂]
      ring
    rw [LinearIndependent.pair_iff]
    intro hind
    have key : ∀ x y : ℝ, x * u.1 + y * w.1 = 0 → x * u.2 0 + y * w.2 0 = 0 →
        x * u.2 2 + y * w.2 2 = 0 → x = 0 ∧ y = 0 := fun x y ht h0 h2 => by
      refine hind x y (Prod.ext ht ?_)
      ext k
      fin_cases k
      · exact h0
      · show x * u.2 1 + y * w.2 1 = 0
        linear_combination x * hu1 + y * hw1 + H₀ * h0 + H₂ * h2
      · exact h2
    have h20 : u.2 2 * w.2 0 - u.2 0 * w.2 2 = 0 := by
      refine (mul_eq_zero.1
        (?_ : _ * (m * -(τ' * b) + n * (H₂ * l₀ - H₀ * l₂)) = 0)).resolve_right hQ
      linear_combination -(τ' * b) * hf - n * H₀ * (w.2 0 * hu2 - u.2 0 * hw2) -
        n * H₂ * (w.2 2 * hu2 - u.2 2 * hw2) + τ' * b * n * (u.1 * hw1 - w.1 * hu1)
    have ht2 : u.1 * w.2 2 - w.1 * u.2 2 = 0 := by
      refine (mul_eq_zero.1
        (?_ : _ * (m * -(τ' * b) + n * (H₂ * l₀ - H₀ * l₂)) = 0)).resolve_right hQ
      linear_combination l₀ * hf + m * (w.2 2 * hu2 - u.2 2 * hw2) +
        n * H₀ * (w.1 * hu2 - u.1 * hw2) - n * l₀ * (u.1 * hw1 - w.1 * hu1)
    have ht0 : u.1 * w.2 0 - w.1 * u.2 0 = 0 := by
      refine (mul_eq_zero.1
        (?_ : _ * (m * -(τ' * b) + n * (H₂ * l₀ - H₀ * l₂)) = 0)).resolve_right hQ
      linear_combination -l₂ * hf + m * (w.2 0 * hu2 - u.2 0 * hw2) -
        n * H₂ * (w.1 * hu2 - u.1 * hw2) + n * l₂ * (u.1 * hw1 - w.1 * hu1)
    have hut := (key (-w.1) u.1 (by ring) (by linarith) (by linarith)).2
    have hu0 := (key (-w.2 0) (u.2 0) (by linarith) (by ring) (by linarith)).2
    have hu2' := (key (-w.2 2) (u.2 2) (by linarith) (by linarith) (by ring)).2
    exact one_ne_zero (key 1 0 (by simp [hut]) (by simp [hu0]) (by simp [hu2'])).1
  · rw [hs, shear_sq hr]
    exact div_mul_cancel₀ _ (by linarith [shear_radicand_pos hr])
  · exact sub_eq_zero.1 hl
  · have h2 : q 0 = 0 ∧ q 2 = 0 := by
      have h2 : q 0 ^ 2 + q 2 ^ 2 = 0 := hr0
      constructor <;> refine sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _)) <;>
        linarith [sq_nonneg (q 0), sq_nonneg (q 2)]
    have h3 : b = 2 := by rw [hb, hr0, sub_zero, bend_of_ge (by norm_num)]
    have h4 : t = 1 / 2 := saddleTime_eq_zero (by
      rw [levelEquation, h2.1, h2.2, ← hb, h3] at hl
      linarith)
    rw [h3, hτ', h4, hasDerivAt_saddleTime_half.deriv]
    norm_num

/-- The equation of the saddle from the picture `1` to the picture `0`, with the height last. -/
def saddleMap (x : EuclideanSpace ℝ (Fin 3) × ℝ) : ℂ := turnEquation 1 (x.2, x.1)

/-- The form `dx₀ ∧ dt - dx₁ ∧ dx₂` on space and time. -/
def crossingForm (u w : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  u.1 0 * w.2 - w.1 0 * u.2 - (u.1 1 * w.1 2 - w.1 1 * u.1 2)

/-- **The form on the saddle.**  On two independent tangent vectors of the saddle the form does not
vanish. -/
theorem crossingForm_ne_zero {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : saddleMap x = 0)
    {u w : EuclideanSpace ℝ (Fin 3) × ℝ} (hu : fderiv ℝ saddleMap x u = 0)
    (hw : fderiv ℝ saddleMap x w = 0) (h : LinearIndependent ℝ ![u, w]) :
    crossingForm u w ≠ 0 := by
  let A : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ _ ℝ).prod (√3 • ((Knot.saddleTurn 1).symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ ℝ))
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hA : ∀ v, fderiv ℝ saddleMap x v = fderiv ℝ saddleEquation (A x) (A v) := fun v => by
    have h1 : HasFDerivAt saddleMap ((fderiv ℝ saddleEquation (A x)).comp A) x :=
      (contDiff_saddleEquation.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hinj : Function.Injective A := fun v v' hv => by
    have h1 := congrArg Prod.fst hv
    have h2 : √3 • (Knot.saddleTurn 1).symm v.1 = √3 • (Knot.saddleTurn 1).symm v'.1 :=
      congrArg Prod.snd hv
    exact Prod.ext ((Knot.saddleTurn 1).symm.injective
      (smul_right_injective _ (by positivity) h2)) h1
  have hind : LinearIndependent ℝ ![A u, A w] := by
    rw [LinearIndependent.pair_iff] at h ⊢
    exact fun a b hab => h a b (hinj (by rw [map_add, map_smul, map_smul, hab, map_zero]))
  intro h0
  rw [hA] at hu hw
  refine not_linearIndependent_of_form_eq_zero (q := (A x).2) (t := (A x).1) (m := 1 / 3)
    (n := 1 / √3) hx (by norm_num) (by positivity) hu hw ?_ hind
  have h1 : ∀ v, (A v).1 = v.2 ∧ (A v).2 0 = √3 * v.1 2 ∧ (A v).2 1 = √3 * v.1 0 ∧
      (A v).2 2 = √3 * v.1 1 := fun v => ⟨rfl, rfl, rfl, rfl⟩
  have h4 : 1 / √3 * √3 = 1 := one_div_mul_cancel (by positivity)
  rw [(h1 u).1, (h1 u).2.1, (h1 u).2.2.1, (h1 u).2.2.2, (h1 w).1, (h1 w).2.1, (h1 w).2.2.1,
    (h1 w).2.2.2]
  unfold crossingForm at h0
  linear_combination -h0 + (u.1 1 * w.1 2 - w.1 1 * u.1 2) / 3 * h3 +
    (u.2 * w.1 0 - w.2 * u.1 0) * h4

end FurtherProofs.SingularCube
