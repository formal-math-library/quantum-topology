import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cocycles of degree four on the group with two elements

A normalised cocycle of degree `4` on the group with two elements is determined by its value at the
quadruple of nontrivial elements. Over an algebraically closed field any two of them differ by the
coboundary of a cochain whose value at the triple of nontrivial elements is a square root.

## Main results

* `FurtherNotions.exists_coboundary_of_two`: the cochain.
-/

universe u

namespace FurtherNotions

open HigherFusion

variable {k : Type u} [Field k] [IsAlgClosed k] {ω ω' : (Fin 4 → Multiplicative (ZMod 2)) → kˣ}

/-- **Normalised cocycles of degree four on the group with two elements are cohomologous** over an
algebraically closed field. -/
theorem exists_coboundary_of_two (hω : IsNormalizedCocycle ω) (hω' : IsNormalizedCocycle ω') :
    ∃ ψ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → kˣ,
      (∀ a b, ψ a 1 b = 1) ∧ ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
        ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d] := by
  let g : Multiplicative (ZMod 2) := .ofAdd 1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (ω ![g, g, g, g] * (ω' ![g, g, g, g])⁻¹ : kˣ).1 (n := 2) two_pos
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact Units.ne_zero _ (hr.symm.trans (zero_pow two_ne_zero))
  have hs : Units.mk0 r hr₀ ^ 2 * ω' ![g, g, g, g] = ω ![g, g, g, g] :=
    mul_inv_eq_iff_eq_mul.1 (Units.ext hr).symm |>.symm
  have key : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = g := by decide
  have hgg : g * g = 1 := by decide
  have hg : g ≠ 1 := by decide
  have one : ∀ {q : Fin 4 → Multiplicative (ZMod 2)} (i), q i = 1 → ω q = 1 ∧ ω' q = 1 :=
    fun i h => ⟨hω.apply_eq_one _ ⟨i, h⟩, hω'.apply_eq_one _ ⟨i, h⟩⟩
  refine ⟨fun a b c => if a = 1 ∨ b = 1 ∨ c = 1 then 1 else Units.mk0 r hr₀,
    fun a b => if_pos (Or.inr (Or.inl rfl)), fun a b c d => ?_⟩
  rcases key a with rfl | rfl
  · simp [one (q := ![1, b, c, d]) 0 rfl]
  rcases key b with rfl | rfl
  · simp [one (q := ![g, 1, c, d]) 1 rfl]
  rcases key c with rfl | rfl
  · simp [one (q := ![g, g, 1, d]) 2 rfl]
  rcases key d with rfl | rfl
  · simp [one (q := ![g, g, g, 1]) 3 rfl]
  · simp [← hs, hgg, hg, pow_two]

end FurtherNotions
