import Canon.FoamCategories.Webster.Decategorification

/-!
# Classes and the units of the degrees

The exponents of the series are multiples of `1 / det C` and the degrees of an object are multiples
of `1 / D`, and the two are compared as rational numbers.  In equal units the degrees of an object
are the exponents of the series.

## Main results

* `Supplements.Webster.isSameSeries_self_iff`
* `FloerLinks.Webster.isClass_iff_of_eq_index`
-/

universe u v

open scoped LaurentPolynomial TensorProduct

namespace Supplements.Webster

open FoamCat.Webster

variable {N M : ℤ} {f f' g g' F G : ℤ → ℤ}

/-- In equal units two families of coefficients are those of one series if they are equal. -/
theorem isSameSeries_self_iff (hN : N ≠ 0) : IsSameSeries N N f g ↔ ∀ j, f j = g j :=
  ⟨fun h j => h.1 j j rfl, fun h => ⟨fun i j hij => by rw [mul_right_cancel₀ hN hij, h],
    fun i hi => absurd (dvd_mul_left N i) hi, fun j hj => absurd (dvd_mul_left N j) hj⟩⟩

/-- The coefficients in one unit are determined by those in the other. -/
theorem eq_of_isSameSeries (h : IsSameSeries N M f g) (h' : IsSameSeries N M f' g) (i : ℤ) :
    f i = f' i := by
  by_cases hi : N ∣ i * M
  · obtain ⟨j, hj⟩ := hi
    rw [h.1 i j (hj.trans (mul_comm N j)), h'.1 i j (hj.trans (mul_comm N j))]
  · rw [h.2.1 i hi, h'.2.1 i hi]

/-- The coefficients of the series `0`. -/
theorem isSameSeries_zero (hf : ∀ i, f i = 0) (hg : ∀ j, g j = 0) : IsSameSeries N M f g :=
  ⟨fun i j _ => by rw [hf, hg], fun i _ => hf i, fun j _ => hg j⟩

/-- The coefficients of the series `1`. -/
theorem isSameSeries_one (hN : N ≠ 0) (hM : M ≠ 0) (hf : ∀ i, f i = if i = 0 then 1 else 0)
    (hg : ∀ j, g j = if j = 0 then 1 else 0) : IsSameSeries N M f g :=
  ⟨fun i j hij => by
      have h : i = 0 ↔ j = 0 := by
        rw [← mul_eq_zero_iff_right hM, hij, mul_eq_zero_iff_right hN]
      rw [hf, hg, if_congr h rfl rfl],
    fun i hi => by rw [hf, if_neg]; rintro rfl; exact hi (by simp),
    fun j hj => by rw [hg, if_neg]; rintro rfl; exact hj (by simp)⟩

/-- The coefficients of the sum of two series. -/
theorem isSameSeries_add (h : IsSameSeries N M f g) (h' : IsSameSeries N M f' g')
    (hF : ∀ i, F i = f i + f' i) (hG : ∀ j, G j = g j + g' j) : IsSameSeries N M F G :=
  ⟨fun i j hij => by rw [hF, hG, h.1 i j hij, h'.1 i j hij],
    fun i hi => by rw [hF, h.2.1 i hi, h'.2.1 i hi, add_zero],
    fun j hj => by rw [hG, h.2.2 j hj, h'.2.2 j hj, add_zero]⟩

/-- The coefficients of a multiple of a series, moved by the exponent `b / N = a / M`. -/
theorem isSameSeries_shift (h : IsSameSeries N M f g) {a b c : ℤ} (hab : a * N = b * M)
    (hF : ∀ i, F i = c * f (i + b)) (hG : ∀ j, G j = c * g (j + a)) : IsSameSeries N M F G :=
  ⟨fun i j hij => by rw [hF, hG, h.1 (i + b) (j + a) (by linear_combination hij - hab)],
    fun i hi => by
      rw [hF, h.2.1 (i + b) fun hd => hi ((dvd_add_left (dvd_mul_left N a)).1 (by
        rwa [hab, ← add_mul])), mul_zero],
    fun j hj => by
      rw [hG, h.2.2 (j + a) fun hd => hj ((dvd_add_left (dvd_mul_left M b)).1 (by
        rwa [← hab, ← add_mul])), mul_zero]⟩

end Supplements.Webster

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- For degrees in units of `1 / D` with `D` the determinant of the Cartan matrix, the degrees of
an object are the exponents of the series. -/
theorem isClass_iff_of_eq_index (hD : (D : ℤ) = C.index) {X : Cat C Q D (labels C w r)}
    {x : Completion col r} :
    IsClass Q D col X x ↔ ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
      {ν | ∃ t, a ν t ≠ 0}.Finite ∧
      (∀ (ν : Multiset I) (s : StendhalTriple (labels C w r) ν) (j : ℤ),
        QSeries.coeff (∑ᶠ t, a ν t * gram C Q D (labels C w r) s t) j =
          eulerCoeff C Q D (labels C w r) s (X ν) j) ∧
      x = ∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) := by
  have hD' : C.index.natAbs = D := by rw [← hD, Int.natAbs_natCast]
  simp only [IsClass, hD', hD, Supplements.Webster.isSameSeries_self_iff (C.index_ne_zero hC)]

end FloerLinks.Webster
