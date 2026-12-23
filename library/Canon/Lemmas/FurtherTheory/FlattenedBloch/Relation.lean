/-
The lifted five-term relation in free integers.
-/
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# The lifted five-term relation with its five free integers

Over given shapes `x ≠ y` the lifted five-term configurations form one orbit of `ℤ⁵`: the first
integers of the first two flattenings and the second integers of the first three are free, and the
others follow. The classes of the extended pre-Bloch group satisfy one relation for each choice.

## Main results

* `FurtherTheory.FlattenedBlochGroup.exists_configuration`: the configurations over `x ≠ y`.
* `FurtherTheory.FlattenedBlochGroup.fiveTerm_eq_zero`: the relation of a configuration.
* `FurtherTheory.FlattenedBlochGroup.transfer`: the transfer relation between classes.
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex

open scoped Real

/-- The alternating sum of the classes of a lifted five-term configuration is zero. -/
theorem fiveTerm_eq_zero {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) :
    PreBlochGroup.symbol (F 0) - PreBlochGroup.symbol (F 1) + PreBlochGroup.symbol (F 2) -
      PreBlochGroup.symbol (F 3) + PreBlochGroup.symbol (F 4) = 0 := by
  have h : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • PreBlochGroup.symbol (F i) = 0 := by
    simp only [PreBlochGroup.symbol, ← map_zsmul, ← map_sum]
    exact (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨F, hF, rfl⟩))
  rw [← h]
  simp [Fin.sum_univ_five]
  abel

/-- The transfer relation between the classes of flattenings of one shape. -/
theorem transfer (z : PreBloch.Shape) (p q p' q' : ℤ) :
    PreBlochGroup.symbol ⟨z, p, q⟩ + PreBlochGroup.symbol ⟨z, p', q'⟩ =
      PreBlochGroup.symbol ⟨z, p, q'⟩ + PreBlochGroup.symbol ⟨z, p', q⟩ := by
  rw [← sub_eq_zero, ← sub_sub]
  simp only [PreBlochGroup.symbol, ← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨z, p, q, p', q', rfl⟩))

/-- A logarithm of `c` is its principal logarithm moved by an even number of half periods. -/
theorem exists_eq_log_add {w c : ℂ} (h : exp w = c) : ∃ n : ℤ, w = log c + n * π * I := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (h.trans (exp_log (h ▸ exp_ne_zero w)).symm)
  exact ⟨2 * k, by rw [hk]; push_cast; ring⟩

/-- Over two shapes `x ≠ y` there are the lifted five-term configurations of every choice of the
five free integers `a`, `b`, `c`, `d`, `e`. -/
theorem exists_configuration (x y : PreBloch.Shape) (hxy : x ≠ y) :
    ∃ (u v w : PreBloch.Shape) (k : Fin 5 → ℤ), u.1 = y.1 / x.1 ∧
      v.1 = (1 - x.1⁻¹) / (1 - y.1⁻¹) ∧ w.1 = (1 - x.1) / (1 - y.1) ∧
      ∀ a b c d e : ℤ, IsLiftedFiveTerm ![⟨x, a, c⟩, ⟨y, b, d⟩, ⟨u, b - a + k 0, e⟩,
        ⟨v, b - a + d - c + k 1, e - d + k 2⟩, ⟨w, d - c + k 3, e - d - a + k 4⟩] := by
  obtain ⟨x, hx₀, hx₁⟩ := x
  obtain ⟨y, hy₀, hy₁⟩ := y
  have hxy : x ≠ y := fun h => hxy (Subtype.ext h)
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have ix : (1 : ℂ) - x⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hx₁ (inv_eq_one.1 e.symm)
  have iy : (1 : ℂ) - y⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hy₁ (inv_eq_one.1 e.symm)
  have hz₂ : y / x ≠ 0 ∧ y / x ≠ 1 :=
    ⟨div_ne_zero hy₀ hx₀, fun e => hxy ((div_eq_one_iff_eq hx₀).1 e).symm⟩
  have hz₃ : (1 - x⁻¹) / (1 - y⁻¹) ≠ 0 ∧ (1 - x⁻¹) / (1 - y⁻¹) ≠ 1 :=
    ⟨div_ne_zero ix iy, fun e => hxy (by simpa using (div_eq_one_iff_eq iy).1 e)⟩
  have hz₄ : (1 - x) / (1 - y) ≠ 0 ∧ (1 - x) / (1 - y) ≠ 1 :=
    ⟨div_ne_zero ex ey, fun e => hxy (by simpa using (div_eq_one_iff_eq ey).1 e)⟩
  have e₂ : exp (log (1 - y / x)) = 1 - y / x := exp_log (sub_ne_zero.2 hz₂.2.symm)
  obtain ⟨p₂, h₂⟩ := exists_eq_log_add (w := log y - log x) (c := y / x)
    (by rw [exp_sub, exp_log hx₀, exp_log hy₀])
  obtain ⟨p₃, h₃⟩ := exists_eq_log_add (w := log y - log x - log (1 - y) + log (1 - x))
    (c := (1 - x⁻¹) / (1 - y⁻¹)) (by
      rw [exp_add, exp_sub, exp_sub, exp_log hx₀, exp_log hy₀, exp_log ex, exp_log ey]
      field_simp
      ring)
  obtain ⟨q₃, k₃⟩ := exists_eq_log_add (w := log (1 - y / x) - log (1 - y))
    (c := 1 - (1 - x⁻¹) / (1 - y⁻¹)) (by
      rw [exp_sub, exp_log ey, e₂]
      field_simp
      ring)
  obtain ⟨p₄, h₄⟩ := exists_eq_log_add (w := log (1 - x) - log (1 - y)) (c := (1 - x) / (1 - y))
    (by rw [exp_sub, exp_log ex, exp_log ey])
  obtain ⟨q₄, k₄⟩ := exists_eq_log_add (w := log (1 - y / x) - log (1 - y) + log x)
    (c := 1 - (1 - x) / (1 - y)) (by
      rw [exp_add, exp_sub, exp_log hx₀, exp_log ey, e₂]
      field_simp
      ring)
  refine ⟨⟨_, hz₂⟩, ⟨_, hz₃⟩, ⟨_, hz₄⟩, ![p₂, p₃, -q₃, p₄, -q₄], rfl, rfl, rfl,
    fun a b c d e => ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · fin_cases i <;> rfl
  all_goals simp only [Flattening.logParam, Matrix.cons_val]; push_cast
  · linear_combination -h₂
  · linear_combination -h₃
  · linear_combination k₃
  · linear_combination -h₄
  · linear_combination k₄

end FurtherTheory.FlattenedBlochGroup
