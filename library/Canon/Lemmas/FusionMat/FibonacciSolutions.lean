import Canon.Lemmas.FusionMat.Fibonacci

/-!
# The F-symbols with the Fibonacci fusion rules

Over an algebraically closed field every solution of the pentagon equation for the fusion rule
`τ ⊗ τ = 1 ⊕ τ`, with invertible blocks and normalised at the unit, is a gauge transform of the
F-symbols of a `FSymbol.Fibonacci.Datum`.

## Main results

* `FSymbol.Fibonacci.exists_datum_gauge_eq`
-/

namespace FSymbol.Fibonacci

variable {k : Type*} [Field k] {F G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → k}

/-- If one of two neighbouring factors is the unit, the normalised F-symbols are `1`. -/
theorem eq_one_of_normalized (hs : Supported fusion F) (hP : Pentagon F)
    (hn : Normalized fusion 0 F) (hG : IsInverse fusion F G) :
    F 0 1 0 1 1 1 = 1 ∧ F 0 1 1 0 1 0 = 1 ∧ F 0 1 1 1 1 1 = 1 ∧ F 1 1 0 0 0 1 = 1 ∧
      F 1 1 0 1 1 1 = 1 := by
  have h₁ : F 0 0 1 1 0 1 = 1 := hn 0 1 1 (by decide)
  have h₂ : F 1 0 0 1 1 0 = 1 := hn 1 0 1 (by decide)
  have h₃ : F 0 0 1 1 0 0 = 0 := hs.eq_zero (by decide)
  have h₄ : F 1 0 0 1 0 0 = 0 := hs.eq_zero (by decide)
  have key {a : k} (h : a ≠ 0) (h' : a = a * a) : a = 1 :=
    mul_left_cancel₀ h (by rw [← h', mul_one])
  refine ⟨key (hG.ne_zero hs (by decide) (by decide) (by decide)) ?_,
    key (hG.ne_zero hs (by decide) (by decide) (by decide)) ?_,
    key (hG.ne_zero hs (by decide) (by decide) (by decide)) ?_,
    key (hG.ne_zero hs (by decide) (by decide) (by decide)) ?_,
    key (hG.ne_zero hs (by decide) (by decide) (by decide)) ?_⟩
  · simpa [Fin.sum_univ_two, h₁, h₃] using hP 0 0 1 0 1 0 1 1 1
  · simpa [Fin.sum_univ_two, h₁, h₃, hn 0 0 0 (by decide)] using hP 0 0 1 1 0 0 1 0 0
  · simpa [Fin.sum_univ_two, h₁, h₃] using hP 0 0 1 1 1 0 1 1 1
  · simpa [Fin.sum_univ_two, h₂, h₄, hn 0 0 0 (by decide)] using hP 1 1 0 0 0 0 0 0 1
  · simpa [Fin.sum_univ_two, h₂, h₄] using hP 1 1 0 0 1 1 1 0 1

/-- **Every Fibonacci category has parameters**: over an algebraically closed field the F-symbols
for the Fibonacci fusion rules are the gauge transforms of those of a `Datum`. -/
theorem exists_datum_gauge_eq [IsAlgClosed k] (hs : Supported fusion F) (hP : Pentagon F)
    (hn : Normalized fusion 0 F) (hG : IsInverse fusion F G) :
    ∃ (d : Datum k) (g : Fin 2 → Fin 2 → Fin 2 → kˣ),
      UnitalGauge 0 g ∧ gauge g (fSymbol d.a d.b) = F := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := eq_one_of_normalized hs hP hn hG
  have z₁ : F 0 1 1 0 1 1 = 0 := hs.eq_zero (by decide)
  have z₂ : F 1 1 1 0 1 0 = 0 := hs.eq_zero (by decide)
  have z₃ : F 1 1 1 0 0 1 = 0 := hs.eq_zero (by decide)
  have n₁ : F 1 0 1 0 1 1 = 1 := hn 1 1 0 (by decide)
  have n₂ : F 1 0 1 1 1 1 = 1 := hn 1 1 1 (by decide)
  have h₁ := hP 1 1 1 1 0 0 1 0 1
  have h₂ := hP 1 1 1 1 0 0 1 1 1
  have h₃ := hP 1 1 1 1 1 1 0 1 0
  have h₄ := hP 1 1 1 1 1 1 0 0 1
  have h₅ := hP 1 1 1 1 1 1 0 1 1
  simp only [Fin.sum_univ_two, e₂, e₄, e₅, z₁, z₂, z₃, n₁] at h₁ h₂ h₃ h₄ h₅
  have hp : F 1 1 1 1 0 0 ≠ 0 := fun h => by
    rw [h] at h₁ h₃
    exact one_ne_zero (by linear_combination h₁ + F 1 1 1 0 1 1 * h₃)
  have hq : F 1 1 1 1 0 1 ≠ 0 := fun h => hp (by simpa [h] using h₄)
  have ht : F 1 1 1 1 1 1 ≠ 0 := fun h => by simp [h, hp, hq] at h₂
  have hf1 : F 1 1 1 0 1 1 = 1 := mul_right_cancel₀ (mul_ne_zero hq ht) (by linear_combination -h₅)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self (F 1 1 1 1 0 0)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hp (by simpa using hb)
  rw [hf1] at h₁ h₂ h₃
  have h₆ : F 1 1 1 1 1 1 = -F 1 1 1 1 0 0 := mul_left_cancel₀ hq (by linear_combination -h₂)
  refine ⟨⟨F 1 1 1 1 0 0, b, hb.symm, by linear_combination -h₁ - h₃⟩,
    fun i j l => if i = 1 ∧ j = 1 ∧ l = 0 then .mk0 (F 1 1 1 1 0 1 / b) (div_ne_zero hq hb0) else 1,
    fun i => by fin_cases i <;> simp, ?_⟩
  funext i j l m x y
  by_cases h : fusion i j x ∧ fusion x l m ∧ fusion j l y ∧ fusion i y m
  · have hr : b / F 1 1 1 1 0 1 * b = F 1 1 1 1 1 0 := by
      field_simp
      linear_combination -hb - h₃
    have n₃ : F 0 0 0 0 0 0 = 1 := hn 0 0 0 (by decide)
    have n₄ : F 0 0 1 1 0 1 = 1 := hn 0 1 1 (by decide)
    have n₅ : F 1 0 0 1 1 0 = 1 := hn 1 0 1 (by decide)
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> fin_cases x <;> fin_cases y <;>
      first
      | exact absurd h (by decide)
      | simp [FSymbol.gauge, fSymbol, fusion, e₁, e₂, e₃, e₄, e₅, n₁, n₂, n₃, n₄, n₅, hf1, h₆, hr,
          hb0]
  · rw [hs.eq_zero h, FSymbol.gauge, fSymbol, if_neg h, mul_zero]

end FSymbol.Fibonacci
