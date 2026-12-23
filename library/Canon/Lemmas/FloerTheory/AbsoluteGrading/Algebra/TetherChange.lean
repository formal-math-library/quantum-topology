/-
The change of the centred value under a change of the tether of one system.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Algebra.PairValue

/-!
# A change of tether

When a cycle of class `z` is added to the tether of the first system, the class of a point moves
by `z`, its number by `γ + w z l` for a term `γ` of the system alone, and the winding vector by
some `δ` with `δ - 2 z` in the system.  The centred value then changes by a term of that system
alone.

## Main results

* `FloerTheory.AbsoluteGrading.pairValue_tether_left`: the change.
* `FloerTheory.AbsoluteGrading.pairValue_tether_right`: the same for the second system.
-/

open Module LinearMap.BilinForm

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {w : LinearMap.BilinForm K H} {La Lb : Submodule K H} {ka kb l z δ : H}

/-- The class of a point reaches the moved centre. -/
theorem IsCentred.tether_left (h : IsCentred La Lb ka kb l) (hδ : δ - (2 : K) • z ∈ La) :
    IsCentred La Lb (ka + δ) kb (l + z) := by
  obtain ⟨A, hA, B, hB, e⟩ := h
  refine ⟨A + (2 : K)⁻¹ • (δ - (2 : K) • z), La.add_mem hA (La.smul_mem _ hδ), B, hB, ?_⟩
  rw [centre] at e ⊢
  linear_combination (norm := module) e

/-- **The change of the value under a change of tether of the first system.** -/
theorem pairValue_tether_left (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
    (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) (hl : IsCentred La Lb ka kb l)
    (hδ : δ - (2 : K) • z ∈ La) (g γ : K) :
    pairValue w La Lb (ka + δ) kb (l + z) (g + γ + w z l) =
      pairValue w La Lb ka kb l g + γ + w z ka - w δ ka / 4 - w δ z / 2 := by
  obtain ⟨A, hA, B, hB, e⟩ := hl
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ La, δ = (2 : K) • z + a := ⟨_, hδ, by module⟩
  have ha' : (2 : K)⁻¹ • a ∈ La := La.smul_mem _ ha
  have e' : l + z + (A + (2 : K)⁻¹ • a) - B = centre (K := K) (ka + ((2 : K) • z + a)) kb := by
    rw [centre] at e ⊢
    linear_combination (norm := module) e
  rw [pairValue_eq hw hLa hLb hA hB e, pairValue_eq hw hLa hLb (add_mem hA ha') hB e']
  have hl' : l = centre (K := K) ka kb - A + B := by linear_combination (norm := module) e
  subst hl'
  simp only [chainShift, centre, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hLa A hA a ha, hLa a ha A hA, hw.self_eq_zero,
    ← hw.neg_eq z A, ← hw.neg_eq z B, ← hw.neg_eq z a]
  ring

/-- **The change of the value under a change of tether of the second system.** -/
theorem pairValue_tether_right (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
    (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) (hl : IsCentred La Lb ka kb l)
    (hδ : δ - (2 : K) • z ∈ Lb) (g γ : K) :
    pairValue w La Lb ka (kb + δ) (l - z) (g - γ + w z l) =
      pairValue w La Lb ka kb l g - (γ + w z kb - w δ kb / 4 - w δ z / 2) := by
  have hswap : ∀ {p q m : H}, IsCentred La Lb p q m → IsCentred Lb La q p (-m) := by
    rintro p q m ⟨A, hA, B, hB, e⟩
    exact ⟨B, hB, A, hA, by rw [centre_swap, ← e]; abel⟩
  have hc := (hswap hl).tether_left hδ
  have h := pairValue_tether_left hw hLb hLa (hswap hl) hδ (-g) γ
  have e1 := pairValue_swap (g := -g) hw hLb hLa (hswap hl)
  have e2 := pairValue_swap (g := -g + γ + w z (-l)) hw hLb hLa hc
  rw [neg_neg, neg_neg] at e1
  rw [show -(-l + z) = l - z by abel, show -(-g + γ + w z (-l)) = g - γ + w z l by
    rw [map_neg]; ring] at e2
  rw [e2, h, e1]
  ring

end FloerTheory.AbsoluteGrading
