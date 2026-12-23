/-
Kauffman quotients at the parameters of the classical groups are fusion categories.
-/
import Canon.Lemmas.FurtherNotions.KauffmanQuotient.Semisimple

/-!
# The Kauffman quotients that are fusion categories

* `FurtherNotions.KauffmanQuotient.isFusion`: the quotient of the completed Kauffman skein category at
  the parameters of an orthogonal or a symplectic group is a fusion category, apart from the group
  `O(2)` and from `O(N)` when `q ^ 2` has order `N`, which have infinitely many simple objects.
-/

namespace FurtherNotions.KauffmanQuotient

open CategoryTheory MonoidalCategory TensorCat TubaWenzl FurtherTheory.AssociatedFusion

universe v u

/-- The quotient at the parameters of an orthogonal or a symplectic group at a root of unity is a
fusion category. It is assumed only that an object makes a linear braided category this quotient. -/
theorem isFusion {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] {V : D} {q r : ℂ}
    {symplectic : Bool} {N l : ℕ} (hN : 1 ≤ N) (hq2 : q ^ 2 ≠ 1) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hG : if symplectic then 2 * N + 1 < l ∧ r = -q ^ (2 * N + 1)
      else N < l ∧ N ≠ 2 ∧ (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) : IsFusion ℂ D := by
  have hl0 : 0 < l := by
    cases symplectic
    · exact (Nat.zero_le N).trans_lt hG.1
    · exact (Nat.zero_le _).trans_lt hG.1
  have hq : q ≠ 0 := fun h0 => hl.ne_zero hl0.ne' (by simp [h0])
  obtain ⟨hT, hS⟩ := isTensor_isSemisimple (symplectic := symplectic) hN hq2 hl hl0
    (by cases symplectic; exacts [hG.2.2, hG.2]) hd h
  obtain ⟨a, rfl⟩ := hT.abelian
  have hfin := finite_simpleClasses (symplectic := symplectic) hN hl
    (by cases symplectic; exacts [⟨hG.1.le, hG.2.2⟩, hG]) (fun hs hN1 => ?_) hd h
  · have := isMultifusion_of_finite_simpleClasses ℂ D hfin
    exact { this with unit_end := hT.unit_end }
  · subst hs
    obtain ⟨hNl, hN2, hr⟩ := hG
    have key : ∀ m : ℕ, 0 < m → m < l → q ^ (2 * m) ≠ 1 := fun m hm hml h1 =>
      (Nat.le_of_dvd hm (hl.dvd_of_pow_eq_one m (by rw [← pow_mul, h1]))).not_gt hml
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hr
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hsq : r ^ 2 = q ^ (2 * (n + 1)) := by
      rcases hr with rfl | ⟨-, rfl⟩ <;> ring
    refine ⟨fun h0 => key n (by omega) (by omega) ?_, fun h0 => key (n + 2) (by omega) hNl ?_⟩
    · refine mul_right_cancel₀ (pow_ne_zero 2 hq) ?_
      rw [one_mul, ← pow_add, ← h0, hsq, mul_add, mul_one, h0]
    · have h1 : r ^ 2 * q ^ 2 = 1 := by rw [h0]; field_simp
      rw [← h1, hsq, ← pow_add]
      rfl

end FurtherNotions.KauffmanQuotient
