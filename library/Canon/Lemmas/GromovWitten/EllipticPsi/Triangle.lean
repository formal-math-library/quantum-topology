/-
The triangle of binary quadratic forms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Families

/-!
# The triangle of binary quadratic forms

A point `t` of the triangle gives the lattice with vectors `v₀ + v₁ + v₂ = 0` of scalar products
`⟨v₀, v₁⟩ = - t₂` and so on; the vertices are the cusps.  With `v₂ = 1` and `v₀ = - τ` its modulus
`τ` has real part `t₁ / (t₀ + t₁)`.  The point `∑ ηᵢ tᵢ vᵢ / 2` of the torus is compatible with the
rotation of the triangle and, up to sign, with the reflection of its sides.

## Main definitions

* `GromovWitten.formModulus`, `GromovWitten.formPoint`: the modulus and the point.
* `GromovWitten.formFamily`: the torus with the point multiplied by `s`.

## Main results

* `GromovWitten.formFamily_rotate`, `GromovWitten.formFamily_side`: the symmetries.
* `GromovWitten.continuousAt_formFamily`.
-/

open Set Function Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- The determinant of the form. -/
def formDet (t : Fin 3 → ℝ) : ℝ :=
  t 0 * t 1 + t 1 * t 2 + t 2 * t 0

/-- The modulus of the lattice. -/
def formModulus (t : Fin 3 → ℝ) : ℂ :=
  (t 1 + √(formDet t) * Complex.I) / (t 0 + t 1)

/-- The point of the torus. -/
def formPoint (η t : Fin 3 → ℝ) : ℂ :=
  ((η 2 * t 2 - η 1 * t 1) + (η 1 * t 1 - η 0 * t 0) * formModulus t) / 2

/-- The torus with the multiple `s` of the point and the origin. -/
def formFamily (B : StableNodalCurve 0 3) (η : Fin 3 → ℝ) (s : ℝ) (t : Fin 3 → ℝ) :
    StableNodalCurve.Moduli 1 2 :=
  collision₂ B ![s * formPoint η t, formModulus t]

/-- The rotation of the triangle. -/
def rotate (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![t 2, t 0, t 1]

theorem formDet_rotate (t : Fin 3 → ℝ) : formDet (rotate t) = formDet t := by
  simp [formDet, rotate]
  ring

variable {t : Fin 3 → ℝ}

theorem add_pos_of_formDet_pos (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) : 0 < t 0 + t 1 := by
  refine lt_of_le_of_ne (add_nonneg (ht 0) (ht 1)) fun h0 => h.ne' ?_
  have h1 : t 0 = 0 := le_antisymm (by linarith [ht 1]) (ht 0)
  have h2 : t 1 = 0 := by linarith
  simp [formDet, h1, h2]

theorem formModulus_im (t : Fin 3 → ℝ) : (formModulus t).im = √(formDet t) / (t 0 + t 1) := by
  rw [formModulus, ← Complex.ofReal_add, Complex.div_ofReal_im]
  simp

theorem formModulus_im_pos (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) : 0 < (formModulus t).im := by
  rw [formModulus_im]
  exact div_pos (Real.sqrt_pos.2 h) (add_pos_of_formDet_pos ht h)

/-- Multiplication by a unit of the lattices given by its matrix and the inverse matrix. -/
theorem mapsPeriods_of_eq {c c' τ τ' : ℂ} (hc : c * c' = 1) {a b a' b' d e d' e' : ℤ}
    (h₁ : c = a + b * τ') (h₂ : c * τ = a' + b' * τ') (h₃ : c' = d + e * τ)
    (h₄ : c' * τ' = d' + e' * τ) : MapsPeriods c τ τ' := by
  refine ⟨left_ne_zero_of_mul_eq_one hc, fun z => ⟨fun ⟨m, k, h⟩ => ?_, fun ⟨m, k, h⟩ => ?_⟩⟩
  · refine ⟨m * d + k * d', m * e + k * e', ?_⟩
    push_cast
    linear_combination (-z) * hc + c' * h + m * h₃ + k * h₄
  · refine ⟨m * a + k * a', m * b + k * b', ?_⟩
    push_cast
    linear_combination c * h + m * h₁ + k * h₂

/-- The modulus after a rotation. -/
theorem formModulus_rotate (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) :
    formModulus (rotate t) * (1 - formModulus t) = 1 := by
  have h1 : ((t 0 : ℂ) + t 1) ≠ 0 := by exact_mod_cast (add_pos_of_formDet_pos ht h).ne'
  have h2 : ((t 2 : ℂ) + t 0) ≠ 0 := by
    have := add_pos_of_formDet_pos (t := rotate t) (fun i => by fin_cases i <;> simp [rotate, ht])
      (by rwa [formDet_rotate])
    exact_mod_cast this.ne'
  have hs : ((√(formDet t) : ℝ) : ℂ) ^ 2 = (formDet t : ℝ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]
  rw [formModulus, formModulus, formDet_rotate]
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_mul_eq_mul_div, div_eq_iff h2, one_sub_div h1, mul_div_assoc', div_eq_iff h1]
  simp only [formDet] at hs ⊢
  push_cast at hs ⊢
  linear_combination (-((√(t 0 * t 1 + t 1 * t 2 + t 2 * t 0) : ℝ) : ℂ) ^ 2) * Complex.I_sq + hs

/-- A point with small coordinates is a period only if it vanishes. -/
theorem eq_zero_of_isPeriod {τ : ℂ} (hτ : 0 < τ.im) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (h : IsPeriod τ (x + y * τ)) : x = 0 ∧ y = 0 := by
  obtain ⟨m, k, hmk⟩ := h
  have him := congrArg Complex.im hmk
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add, Complex.intCast_im, Complex.intCast_re] at him
  have hyk : y = k := mul_right_cancel₀ hτ.ne' him
  have hk : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hyk ▸ hy)
  rw [hk, Int.cast_zero] at hyk
  subst hyk
  have hxm : x = m := by
    have := congrArg Complex.re hmk
    simpa [hk] using this
  have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hxm ▸ hx)
  exact ⟨by rw [hxm, hm, Int.cast_zero], rfl⟩

variable {B : StableNodalCurve 0 3} {η : Fin 3 → ℝ} {s : ℝ}

/-- The coordinates of the point are small. -/
theorem formPoint_coordinates (ht : t ∈ stdSimplex ℝ (Fin 3)) (hη : ∀ i, |η i| ≤ 1)
    (hs : |s| ≤ 1) : |s * (η 2 * t 2 - η 1 * t 1) / 2| < 1 ∧
      |s * (η 1 * t 1 - η 0 * t 0) / 2| < 1 := by
  have hsum : t 0 + t 1 + t 2 = 1 := by
    have := ht.2
    rwa [Fin.sum_univ_three] at this
  have h : ∀ i, |η i * t i| ≤ t i := fun i => by
    rw [abs_mul, abs_of_nonneg (ht.1 i)]
    exact mul_le_of_le_one_left (ht.1 i) (hη i)
  have key : ∀ i j, |η i * t i - η j * t j| ≤ t i + t j := fun i j =>
    (abs_sub _ _).trans (add_le_add (h i) (h j))
  constructor <;> rw [abs_div, abs_mul, abs_two, div_lt_one two_pos]
  · nlinarith [key 2 1, abs_nonneg (η 2 * t 2 - η 1 * t 1), ht.1 0, ht.1 1, ht.1 2]
  · nlinarith [key 1 0, abs_nonneg (η 1 * t 1 - η 0 * t 0), ht.1 0, ht.1 1, ht.1 2]

/-- The point is a period only if it vanishes. -/
theorem formPoint_eq_zero_of_isPeriod (ht : t ∈ stdSimplex ℝ (Fin 3)) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) (hp : IsPeriod (formModulus t) (s * formPoint η t)) :
    s * (η 2 * t 2 - η 1 * t 1) = 0 ∧ s * (η 1 * t 1 - η 0 * t 0) = 0 := by
  obtain ⟨hx, hy⟩ := formPoint_coordinates ht hη hs
  obtain ⟨h1, h2⟩ := eq_zero_of_isPeriod (formModulus_im_pos ht.1 h) hx hy (by
    convert hp using 1
    rw [formPoint]
    push_cast
    ring)
  constructor <;> linarith

/-- **Multiplication of the lattice** does not change the torus with two marks. -/
theorem collision₂_eq_of_mapsPeriods {c τ τ' z : ℂ} (hτ' : 0 < τ'.im) (hc : MapsPeriods c τ τ')
    (hz : IsPeriod τ' (c * z) → c * z = 0) :
    collision₂ B ![z, τ] = collision₂ B ![c * z, τ'] := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [mul_zero]
    refine (if_pos rfl).trans ((congrArg (sectionFst B) (torusClass_eq_of_affine (τ := τ)
      (a := ![0]) (a' := ![0]) (isAdmissibleTorus_one hτ') hc 0 fun j => ?_)).trans
        (if_pos rfl).symm)
    fin_cases j
    simpa using isPeriod_zero τ'
  · have h1 := mul_ne_zero hc.1 h0
    refine (if_neg h0).trans (Eq.trans ?_ (if_neg h1).symm)
    exact torusClass_eq_of_affine (isAdmissibleTorus_two hτ' fun h => h1 (hz h)) hc 0 fun j => by
      fin_cases j <;> simpa using isPeriod_zero τ'

theorem rotate_mem (ht : t ∈ stdSimplex ℝ (Fin 3)) : rotate t ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => by fin_cases i <;> simp [rotate, ht.1], ?_⟩
  have := ht.2
  rw [Fin.sum_univ_three] at this ⊢
  simp only [rotate, Matrix.cons_val]
  linarith

/-- The multiple of the point is a period only if it vanishes. -/
theorem mul_formPoint_eq_zero (ht : t ∈ stdSimplex ℝ (Fin 3)) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) (hp : IsPeriod (formModulus t) (s * formPoint η t)) :
    s * formPoint η t = 0 := by
  obtain ⟨h1, h2⟩ := formPoint_eq_zero_of_isPeriod ht h hη hs hp
  have h1' : (s : ℂ) * (η 2 * t 2 - η 1 * t 1) = 0 := by exact_mod_cast h1
  have h2' : (s : ℂ) * (η 1 * t 1 - η 0 * t 0) = 0 := by exact_mod_cast h2
  rw [formPoint]
  linear_combination h1' / 2 + h2' * formModulus t / 2

/-- **Rotation of the triangle.** -/
theorem formFamily_rotate (ht : t ∈ stdSimplex ℝ (Fin 3)) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) :
    formFamily B (rotate η) s (rotate t) = formFamily B η s t := by
  have hrot := formModulus_rotate ht.1 h
  have hpt : s * formPoint (rotate η) (rotate t) =
      -formModulus (rotate t) * (s * formPoint η t) := by
    simp only [formPoint]
    rw [show rotate η 2 = η 1 from rfl, show rotate η 1 = η 0 from rfl,
      show rotate η 0 = η 2 from rfl, show rotate t 2 = t 1 from rfl,
      show rotate t 1 = t 0 from rfl, show rotate t 0 = t 2 from rfl]
    linear_combination (s * (η 0 * t 0 - η 1 * t 1) / 2 : ℂ) * hrot
  have ht' := rotate_mem ht
  have h' : 0 < formDet (rotate t) := by rwa [formDet_rotate]
  have hη' : ∀ i, |rotate η i| ≤ 1 := fun i => by fin_cases i <;> simp [rotate, hη]
  refine ((collision₂_eq_of_mapsPeriods (c := -formModulus (rotate t))
    (formModulus_im_pos ht'.1 h') (mapsPeriods_of_eq (c' := formModulus t - 1)
      (a := 0) (b := -1) (a' := 1) (b' := -1) (d := -1) (e := 1) (d' := -1) (e' := 0)
      ?_ ?_ ?_ ?_ ?_) fun hp => ?_).trans ?_).symm
  · linear_combination hrot
  · push_cast; ring
  · push_cast; linear_combination hrot
  · push_cast; ring
  · push_cast; linear_combination -hrot
  · rw [← hpt] at hp ⊢
    exact mul_formPoint_eq_zero ht' h' hη' hs hp
  · rw [← hpt]
    rfl

/-- The modulus after the reflection of a side. -/
theorem formModulus_side (h1 : t 1 = 0) (h : 0 < formDet t) :
    formModulus ![t 2, 0, t 0] * formModulus t = -1 := by
  have hD : formDet t = t 2 * t 0 := by simp [formDet, h1]
  have hD' : formDet ![t 2, 0, t 0] = t 2 * t 0 := by simp [formDet, mul_comm]
  rw [hD] at h
  have h0 : (t 0 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h.ne'
  have h2 : (t 2 : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h.ne'
  have hs : ((√(t 2 * t 0) : ℝ) : ℂ) ^ 2 = t 2 * t 0 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le, Complex.ofReal_mul]
  rw [formModulus, formModulus, hD, hD', h1]
  simp only [Matrix.cons_val, Complex.ofReal_zero, zero_add, add_zero]
  field_simp
  linear_combination hs * Complex.I ^ 2 + t 2 * t 0 * Complex.I_sq

/-- **Reflection of a side.** -/
theorem formFamily_side (ht : t ∈ stdSimplex ℝ (Fin 3)) (h1 : t 1 = 0) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) :
    formFamily B η s t = formFamily B ![η 2, 1, -η 0] s ![t 2, 0, t 0] := by
  have hrot := formModulus_side h1 h
  have hpt : s * formPoint ![η 2, 1, -η 0] ![t 2, 0, t 0] =
      -formModulus ![t 2, 0, t 0] * (s * formPoint η t) := by
    simp only [formPoint, Matrix.cons_val, h1]
    push_cast
    linear_combination (-(s * (η 0 * t 0)) / 2 : ℂ) * hrot
  have ht' : ![t 2, 0, t 0] ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => by fin_cases i <;> simp [ht.1], ?_⟩
    have := ht.2
    rw [Fin.sum_univ_three] at this ⊢
    simp only [Matrix.cons_val]
    linarith
  have h' : 0 < formDet ![t 2, 0, t 0] := by
    simpa [formDet, h1, mul_comm] using h
  have hη' : ∀ i, |![η 2, 1, -η 0] i| ≤ 1 := fun i => by fin_cases i <;> simp [hη]
  refine (collision₂_eq_of_mapsPeriods (c := -formModulus ![t 2, 0, t 0])
    (formModulus_im_pos ht'.1 h') (mapsPeriods_of_eq (c' := formModulus t)
      (a := 0) (b := -1) (a' := 1) (b' := 0) (d := 0) (e := 1) (d' := -1) (e' := 0)
      ?_ ?_ ?_ ?_ ?_) fun hp => ?_).trans ?_
  · linear_combination -hrot
  · push_cast; ring
  · push_cast; linear_combination -hrot
  · push_cast; ring
  · push_cast; linear_combination hrot
  · rw [← hpt] at hp ⊢
    exact mul_formPoint_eq_zero ht' h' hη' hs hp
  · rw [← hpt]
    rfl

/-- The parameters of a torus with a point which is not a non-zero period are good. -/
theorem isGood₂_of_isPeriod {τ z : ℂ} (hτ : 0 < τ.im) (hz : IsPeriod τ z → z = 0) :
    IsGood₂ B ![z, τ] := by
  refine ⟨?_, hτ, hz⟩
  rcases eq_or_ne z 0 with rfl | h0
  · exact continuousAt_collision₂ hτ
  · refine ((continuousAt_torusClass_two hτ fun h => h0 (hz h)).comp_of_eq
      (f := fun w : Fin 2 → ℂ => (w 1, w 0)) (Continuous.continuousAt (by fun_prop)) rfl).congr ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne
      (show (![z, τ] : Fin 2 → ℂ) 0 ≠ 0 from h0)] with w hw
    exact (if_neg hw).symm

/-- The parameters of the family are good. -/
theorem isGood₂_formFamily (ht : t ∈ stdSimplex ℝ (Fin 3)) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) : IsGood₂ B ![s * formPoint η t, formModulus t] :=
  isGood₂_of_isPeriod (formModulus_im_pos ht.1 h) (mul_formPoint_eq_zero ht h hη hs)

theorem continuousAt_formModulus (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) :
    ContinuousAt formModulus t := by
  have h1 : ((t 0 : ℂ) + t 1) ≠ 0 := by exact_mod_cast (add_pos_of_formDet_pos ht h).ne'
  unfold formModulus formDet
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h1

/-- The family is continuous off the cusps. -/
theorem continuousAt_formFamily (ht : t ∈ stdSimplex ℝ (Fin 3)) (h : 0 < formDet t)
    (hη : ∀ i, |η i| ≤ 1) (hs : |s| ≤ 1) :
    ContinuousAt (fun p : (Fin 3 → ℝ) × ℝ => formFamily B η p.2 p.1) (t, s) := by
  have hm : ContinuousAt (fun p : (Fin 3 → ℝ) × ℝ => formModulus p.1) (t, s) :=
    (continuousAt_formModulus ht.1 h).comp_of_eq continuousAt_fst rfl
  have hp : ContinuousAt (fun p : (Fin 3 → ℝ) × ℝ => (p.2 : ℂ) * formPoint η p.1) (t, s) := by
    unfold formPoint
    fun_prop
  refine ContinuousAt.comp_of_eq (g := collision₂ B)
    (f := fun p : (Fin 3 → ℝ) × ℝ => ![(p.2 : ℂ) * formPoint η p.1, formModulus p.1])
    (isGood₂_formFamily ht h hη hs).1 ?_ rfl
  exact continuousAt_pi.2 fun i => by fin_cases i; exacts [hp, hm]

end GromovWitten
