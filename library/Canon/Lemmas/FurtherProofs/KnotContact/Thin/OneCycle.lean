/-
The strands of a thin knot form one cycle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords

/-!
# The strands of a thin knot form one cycle

A thin knot passes once through each of its points, so it follows `n` different strands before it
closes up.

## Main result

* `KnotContact.Thin.IsKnot.sameCycle`
-/

open Braid

noncomputable section

namespace KnotContact.Thin

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}

/-- The strands of a thin knot form one cycle. -/
theorem IsKnot.sameCycle (h : IsConfLoop ρ r z) (hK : IsKnot r z ε K) (i j : Fin n) :
    ρ.SameCycle i j := by
  obtain ⟨l, hl⟩ := hK
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.pos.ne'
  have hK (k : ℤ) : K 0 (k * (2 * Real.pi) / n) = point r z ε ((ρ ^ k) l) 0 := by
    rw [hl, mul_div_cancel₀ _ hn, ← point_add h, zero_add]
  have hinj : Function.Injective fun k : Fin n => (ρ ^ (k : ℤ)) l := fun a b hab => by
    obtain ⟨-, q, hq⟩ := K.injective
      ((hK a).trans ((congrArg (point r z ε · 0) hab).trans (hK b).symm))
    have h1 : ((a : ℤ) : ℝ) - (b : ℤ) = n * q := by
      field_simp at hq
      linarith
    have h2 : (a : ℤ) - b = n * q := by exact_mod_cast h1
    have h3 : (a : ℤ) - b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨q, h2⟩ (by
      rw [abs_lt]
      omega)
    exact Fin.ext (by omega)
  have key (j : Fin n) : ρ.SameCycle l j := by
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj j
    exact ⟨k, hk⟩
  exact (key i).symm.trans (key j)

end KnotContact.Thin

end
