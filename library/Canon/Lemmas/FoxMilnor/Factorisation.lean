/-
The algebraic back end of the Fox–Milnor theorem: from relations between characteristic
polynomials to a factorisation `± T ^ n * f * f(T⁻¹)`.
-/
import Canon.Lemmas.FoxMilnor.InvolutionNorm
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.LaurentPolynomial.FoxMilnor

/-!
# The Fox–Milnor factorisation of an integral Laurent polynomial

Let `D` be an integral Laurent polynomial with `D(1) = ± 1`.  Suppose that over the rationals `D`
is associated to `D(T⁻¹)` and that `D * h ^ 2 * a` is associated to `a(T⁻¹) * g ^ 2` for some
nonzero rational Laurent polynomials `a`, `g`, `h`.  Then `D = ± T ^ n * f * f(T⁻¹)` for an
integral Laurent polynomial `f` with `f(1) = ± 1`
(`FoxMilnor.exists_eq_T_mul_mul_invert_of_associated`).  In the proof of the Fox–Milnor theorem
the two relations come from duality on infinite cyclic covers and from a Mayer–Vietoris sequence,
`D` being an Alexander polynomial of the slice knot.

The proof has two steps.  Over `ℚ[T;T⁻¹]`, a unique factorisation domain on which `T ↦ T⁻¹` is an
involution, the relations make `D` a norm up to a unit
(`UniqueFactorizationMonoid.exists_associated_mul_map_of_associated`).  Gauss's lemma for Laurent
polynomials (`LaurentPolynomial.exists_int_associated_and_dvd`) then gives the integral
factorisation, in which the remaining unit is `± T ^ n` because `D(1) = ± 1`.

The file also gives the form in which the relations arise from characteristic polynomials
(`FoxMilnor.exists_eq_T_mul_mul_invert_of_mul_eq_mul`), and shows that the conclusion makes the
absolute value at `-1` the square of an odd integer (the determinant of a slice knot).
-/

open LaurentPolynomial

namespace LaurentPolynomial

/-- Changing coefficients commutes with the substitution `T ↦ T⁻¹`. -/
theorem mapRingHom_invert {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ φ (invert f) = invert (AddMonoidAlgebra.mapRingHom ℤ φ f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp only [map_mul, invert_C, invert_T, mapRingHom_C, mapRingHom_T]

/-- An integral Laurent polynomial that becomes a unit over the rationals is a monomial. -/
theorem exists_eq_C_mul_T_of_isUnit_mapRingHom {u : ℤ[T;T⁻¹]}
    (hu : IsUnit (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) u)) :
    ∃ (c : ℤ) (n : ℤ), u = C c * T n := by
  obtain ⟨n, a, -, h⟩ := isUnit_iff_exists_C_mul_T.mp hu
  refine ⟨u.coeff n, n, ?_⟩
  rw [← single_eq_C_mul_T]
  ext m
  have hm := congrArg (fun z : ℚ[T;T⁻¹] => z.coeff m) h
  simp only [AddMonoidAlgebra.coeff_mapRingHom, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single] at hm
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [Finsupp.single_eq_of_ne hmn] at hm ⊢
    exact Int.cast_eq_zero.mp hm

end LaurentPolynomial

namespace FoxMilnor

/-- The divisibility test of Gauss's lemma passes from an integral Laurent polynomial `g` to
`g(T⁻¹)`. -/
theorem invert_dvd_of_mapRingHom_dvd {g : ℤ[T;T⁻¹]}
    (hg : ∀ f : ℤ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) g ∣
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f → g ∣ f)
    {x : ℤ[T;T⁻¹]}
    (h : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (invert g) ∣
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) x) : invert g ∣ x := by
  have h1 := map_dvd (invert (R := ℚ)) h
  rw [← mapRingHom_invert, ← mapRingHom_invert, invert_invert] at h1
  have h2 := map_dvd (invert (R := ℤ)) (hg _ h1)
  rwa [invert_invert] at h2

/-- **The Fox–Milnor factorisation.**  Let `D` be an integral Laurent polynomial with
`D(1) = ± 1`, and let `a`, `g`, `h` be nonzero rational Laurent polynomials.  If over the
rationals `D` is associated to `D(T⁻¹)` and `D * h ^ 2 * a` is associated to `a(T⁻¹) * g ^ 2`,
then `D = ± T ^ n * f * f(T⁻¹)` for an integer `n` and an integral Laurent polynomial `f` with
`f(1) = ± 1`. -/
theorem exists_eq_T_mul_mul_invert_of_associated {D : ℤ[T;T⁻¹]}
    (hD : eval₂ (RingHom.id ℤ) 1 D = 1 ∨ eval₂ (RingHom.id ℤ) 1 D = -1)
    {a g h : ℚ[T;T⁻¹]} (ha : a ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hsymm : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) D)
      (invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) D)))
    (hrel : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) D * (h * h) * a)
      (invert a * (g * g))) :
    ∃ f : ℤ[T;T⁻¹], (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
      ∃ n : ℤ, D = T n * (f * invert f) ∨ D = -(T n * (f * invert f)) := by
  have := LaurentPolynomial.uniqueFactorizationMonoid ℚ
  set ι := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hι
  have hD0 : D ≠ 0 := by
    rintro rfl
    rcases hD with h | h <;> simp at h
  have hιD0 : ι D ≠ 0 := fun h0 =>
    hD0 (mapRingHom_intCast_injective (by rw [h0, map_zero]))
  -- over the rationals `D` is a norm up to a unit
  obtain ⟨f', hf'⟩ := UniqueFactorizationMonoid.exists_associated_mul_map_of_associated
    (invert (R := ℚ)).toRingEquiv (fun x => invert_invert x) hιD0 ha hg hh hsymm hrel
  have hf'' : Associated (ι D) (f' * invert f') := hf'
  have hf'0 : f' ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hf''
    exact hιD0 (associated_zero_iff_eq_zero _ |>.mp hf'')
  -- Gauss's lemma
  obtain ⟨f, hfa, hfd⟩ := exists_int_associated_and_dvd f' hf'0
  have hιf0 : ι f ≠ 0 := fun h0 => hf'0 (by
    rw [h0] at hfa
    exact (associated_zero_iff_eq_zero _).mp hfa.symm)
  obtain ⟨q, rfl⟩ : f ∣ D :=
    hfd D ((hfa.dvd.trans (dvd_mul_right f' _)).trans hf''.symm.dvd)
  have hq : Associated (ι q) (ι (invert f)) := by
    rw [map_mul] at hf''
    have h1 : Associated (ι q) (invert f') := hf''.of_mul_left hfa hιf0
    rw [mapRingHom_invert]
    exact h1.trans (hfa.symm.map (invert (R := ℚ)))
  obtain ⟨u, rfl⟩ : invert f ∣ q := invert_dvd_of_mapRingHom_dvd hfd hq.symm.dvd
  have hιif0 : ι (invert f) ≠ 0 := by
    rw [mapRingHom_invert]
    exact (map_ne_zero_iff _ (invert (R := ℚ)).injective).mpr hιf0
  have hu : IsUnit (ι u) := by
    rw [map_mul] at hq
    have h1 : Associated (ι (invert f) * ι u) (ι (invert f) * 1) := by rwa [mul_one]
    exact associated_one_iff_isUnit.mp (h1.of_mul_left (Associated.refl _) hιif0)
  obtain ⟨c, n, rfl⟩ := exists_eq_C_mul_T_of_isUnit_mapRingHom hu
  -- the value at `1`
  have heval : eval₂ (RingHom.id ℤ) 1 (f * (invert f * (C c * T n))) =
      eval₂ (RingHom.id ℤ) 1 f * (eval₂ (RingHom.id ℤ) 1 f * c) := by
    simp only [map_mul, eval₂_invert, inv_one, eval₂_C, eval₂_T, RingHom.id_apply, one_zpow,
      Units.val_one, mul_one]
  rw [heval] at hD
  have hunit : IsUnit (eval₂ (RingHom.id ℤ) 1 f * (eval₂ (RingHom.id ℤ) 1 f * c)) :=
    Int.isUnit_iff.mpr hD
  have hf1 : IsUnit (eval₂ (RingHom.id ℤ) 1 f) := (IsUnit.mul_iff.mp hunit).1
  have hc : IsUnit c := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hunit).2).2
  refine ⟨f, Int.isUnit_iff.mp hf1, n, ?_⟩
  rcases Int.isUnit_iff.mp hc with rfl | rfl
  · left
    simp only [map_one, one_mul]
    ring
  · right
    simp only [map_neg, map_one, neg_mul, one_mul, mul_neg]
    ring

/-- **The Fox–Milnor factorisation, from relations between characteristic polynomials.**  Let `Δ`
be an integral Laurent polynomial with `Δ(1) = ± 1` and let `c`, `a`, `b`, `g`, `h` be rational
Laurent polynomials, `a`, `g`, `h` nonzero.  Suppose that `Δ` or `Δ(T⁻¹)` is associated to `c` over
the rationals, that `c` is associated to `c(T⁻¹)` and `b` to `a(T⁻¹)`, and that
`c * h ^ 2 * a = b * g ^ 2`.  Then `Δ = ± T ^ n * f * f(T⁻¹)` for an integer `n` and an integral
Laurent polynomial `f` with `f(1) = ± 1`. -/
theorem exists_eq_T_mul_mul_invert_of_mul_eq_mul {Δ : ℤ[T;T⁻¹]}
    (hΔ : eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1)
    {c a b g h : ℚ[T;T⁻¹]} (ha : a ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hΔc : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) c ∨
      Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (invert Δ)) c)
    (hc : Associated c (invert c)) (hba : Associated b (invert a))
    (hrel : c * (h * h) * a = b * (g * g)) :
    ∃ f : ℤ[T;T⁻¹], (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
      ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  have hΔc' : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) c := by
    rcases hΔc with h1 | h1
    · exact h1
    · rw [mapRingHom_invert] at h1
      have h2 := h1.map (invert (R := ℚ))
      rw [invert_invert] at h2
      exact h2.trans hc.symm
  refine exists_eq_T_mul_mul_invert_of_associated hΔ ha hg hh ?_ ?_
  · exact (hΔc'.trans hc).trans (hΔc'.symm.map (invert (R := ℚ)))
  · have h1 : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ * (h * h) * a)
        (c * (h * h) * a) := (hΔc'.mul_right _).mul_right _
    rw [hrel] at h1
    exact h1.trans (hba.mul_right _)

/-- **The determinant of the Fox–Milnor form.**  If `D = ± T ^ n * f * f(T⁻¹)` with
`f(1) = ± 1`, then `|D(-1)|` is the square of an odd integer. -/
theorem exists_odd_abs_eval₂_neg_one_eq_sq {D : ℤ[T;T⁻¹]}
    (h : ∃ f : ℤ[T;T⁻¹], (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
      ∃ n : ℤ, D = T n * (f * invert f) ∨ D = -(T n * (f * invert f))) :
    ∃ m : ℤ, Odd m ∧ |eval₂ (RingHom.id ℤ) (-1) D| = m ^ 2 := by
  obtain ⟨f, hf, n, hn⟩ := h
  refine ⟨eval₂ (RingHom.id ℤ) (-1) f, odd_eval₂_neg_one_of_eval₂_one hf, ?_⟩
  have hT : |eval₂ (RingHom.id ℤ) (-1) (T n : ℤ[T;T⁻¹])| = 1 :=
    abs_eval₂_neg_one_of_isUnit (isUnit_T n)
  have hinv : eval₂ (RingHom.id ℤ) (-1) (invert f) = eval₂ (RingHom.id ℤ) (-1) f := by
    rw [eval₂_invert, inv_neg, inv_one]
  have hval : |eval₂ (RingHom.id ℤ) (-1) (T n * (f * invert f))| =
      eval₂ (RingHom.id ℤ) (-1) f ^ 2 := by
    rw [map_mul, map_mul, hinv, abs_mul, hT, one_mul, ← sq, abs_pow, sq_abs]
  rcases hn with rfl | rfl
  · exact hval
  · rw [map_neg, abs_neg]
    exact hval

end FoxMilnor
