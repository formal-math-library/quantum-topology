import Canon.Subfactor.RadicalQuotient

/-!
# First properties of C*-quotients by radicals

From positivity for the involution alone the form is hermitian; the radical is two-sided, stable
under the involution and equal to the null space of `a ↦ f (a* a)`.

## Main results

* `FurtherTheory.RadicalQuotient.map_st`: a positive form is hermitian.
* `FurtherTheory.RadicalQuotient.form_eq_zero_of_null`: Cauchy–Schwarz for a null vector.
* `FurtherTheory.RadicalQuotient.eq_zero_iff_null`, `eq_zero_iff_right`: the descriptions of the
  kernel.
-/

namespace FurtherTheory.RadicalQuotient

open ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℂ A] {f : A →ₗ[ℂ] ℂ} {st : A → A}

/-- A conjugate-linear map is additive. -/
theorem st_add (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b) (a b : A) :
    st (a + b) = st a + st b := by
  simpa using hst 1 a b

/-- A conjugate-linear map fixes zero. -/
theorem st_zero (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b) : st 0 = 0 := by
  simpa using st_add hst 0 0

/-- A conjugate-linear map conjugates scalars. -/
theorem st_smul (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b) (c : ℂ) (a : A) :
    st (c • a) = conj c • st a := by
  simpa [st_zero hst] using hst c 0 a

omit [Algebra ℂ A] in
/-- An anti-multiplicative involution fixes one. -/
theorem st_one (hmul : ∀ a b, st (a * b) = st b * st a) (hinv : ∀ a, st (st a) = a) :
    st 1 = 1 := by
  have h := hmul (st 1) 1
  rw [mul_one, hinv, mul_one] at h
  exact h.symm

/-- The value of a positive form at the square of a moved vector, written out. -/
theorem form_expand (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b) (c : ℂ)
    (x y : A) :
    f (st (x + c • y) * (x + c • y)) = f (st x * x) + c * f (st x * y) + conj c * f (st y * x) +
      conj c * c * f (st y * y) := by
  simp only [hst, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  ring

/-- The sesquilinear form of a positive form is hermitian. -/
theorem form_conj (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0) (x y : A) :
    f (st y * x) = conj (f (st x * y)) := by
  have h1 := (hpos (x + (1 : ℂ) • y)).2
  have h2 := (hpos (x + Complex.I • y)).2
  rw [form_expand hst] at h1 h2
  simp [Complex.mul_im, (hpos x).2, (hpos y).2] at h1 h2
  apply Complex.ext <;> simp <;> linarith

/-- A positive form is hermitian. -/
theorem map_st (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hmul : ∀ a b, st (a * b) = st b * st a) (hinv : ∀ a, st (st a) = a)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0) (a : A) :
    f (st a) = conj (f a) := by
  simpa [st_one hmul hinv] using form_conj hst hpos 1 a

/-- A vector of square zero is orthogonal to every vector. -/
theorem form_eq_zero_of_null (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0) {x : A}
    (hx : f (st x * x) = 0) (y : A) : f (st y * x) = 0 := by
  have hline : ∀ w : ℂ, 0 ≤ (conj w * f (st x * y) + w * f (st y * x) +
      w * conj w * f (st y * y)).re := fun w => by
    have h := (hpos (x + conj w • y)).1
    rwa [form_expand hst, hx, zero_add, Complex.conj_conj] at h
  by_contra h0
  have hreal : ∀ t : ℝ, 0 ≤ 2 * t * Complex.normSq (f (st y * x)) +
      t ^ 2 * Complex.normSq (f (st y * x)) * (f (st y * y)).re := fun t => by
    have h := hline (t * conj (f (st y * x)))
    rw [form_conj hst hpos y x] at h
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.add_re] at h
    rw [mul_assoc, Complex.re_ofReal_mul] at h
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, (hpos y).2, Complex.normSq_apply] at h ⊢
    nlinarith
  have hn : 0 < Complex.normSq (f (st y * x)) := Complex.normSq_pos.2 h0
  have hY : 0 ≤ (f (st y * y)).re := (hpos y).1
  have h := hreal (-1 / ((f (st y * y)).re + 1))
  have hd : (0 : ℝ) < (f (st y * y)).re + 1 := by linarith
  field_simp at h
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →ₐ[ℂ] (H →L[ℂ] H)}

/-- The form vanishes on the kernel. -/
theorem form_eq_zero (h : Subfactor.IsRadicalCStarQuotient f st π) {a : A} (ha : π a = 0) :
    f a = 0 := by
  simpa using (h.ker_eq_radical a).1 ha 1

/-- The kernel is the null space of the form. -/
theorem eq_zero_iff_null (h : Subfactor.IsRadicalCStarQuotient f st π) (a : A) :
    π a = 0 ↔ f (st a * a) = 0 := by
  refine ⟨fun ha => form_eq_zero h (by simp [ha]), fun ha => ?_⟩
  have hsta : π (st a) = 0 := (h.ker_eq_radical _).2 fun b => by
    have h1 := form_eq_zero_of_null h.st_add_smul h.nonneg ha b
    rw [form_conj h.st_add_smul h.nonneg b a, h1, map_zero]
  simpa [h.map_adjoint] using congrArg star hsta

/-- The kernel is also the radical with the variable on the right. -/
theorem eq_zero_iff_right (h : Subfactor.IsRadicalCStarQuotient f st π) (a : A) :
    π a = 0 ↔ ∀ b, f (b * a) = 0 :=
  ⟨fun ha b => form_eq_zero h (by simp [ha]), fun ha => (eq_zero_iff_null h a).2 (ha _)⟩

end FurtherTheory.RadicalQuotient
