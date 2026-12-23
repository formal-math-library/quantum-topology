/-
The binding of an open book with two more binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPoint

/-!
# The binding with two more circles

The new binding is the old one with the circles over the zeros `-i` and `i` of the pair function.

## Main results

* `FurtherProofs.ContactClass.pairFunction_eq_zero_iff`: the zeros of the pair function.
* `FurtherProofs.ContactClass.IsPairBook.apply_old`, `apply_left`, `apply_right`: the circles.
* `FurtherProofs.ContactClass.IsPairBook.mem_binding_iff`: the new binding.
* `FurtherProofs.ContactClass.IsPairBook.card_eq`: the number of circles.
-/

open Set Function
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- Far from its zeros the pair function is real and positive. -/
theorem pairFunction_of_le {ζ : ℂ} (h : 9 / 2 ≤ ‖ζ‖) : pairFunction ζ = (‖ζ‖ ^ 2 - 1 : ℝ) := by
  have h1 : Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  rw [pairFunction, h1]
  apply Complex.ext <;> simp [-Complex.ofReal_pow]

/-- The zeros of the pair function. -/
theorem pairFunction_eq_zero_iff {ζ : ℂ} :
    pairFunction ζ = 0 ↔ ζ = Complex.I ∨ ζ = -Complex.I := by
  rcases le_total ‖ζ‖ 4 with h | h
  · rw [pairFunction_eq h, mul_eq_zero, map_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm]
  · refine iff_of_false (fun h0 => ?_) ?_
    · have h1 := congrArg Complex.re h0
      rw [pairFunction, Complex.zero_re] at h1
      nlinarith
    · rintro (rfl | rfl) <;> norm_num at h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- The old binding circles stay. -/
theorem apply_old (i : Fin n) (t : ℝ) : L' (e i) t = L i t := by
  obtain ⟨r, hr, hT⟩ := h.exists_tube_eq
  rw [← T'.core, ← T.core, hT i t 0 (by simpa using hr.le)]

/-- The circle over the zero `-i`. -/
theorem apply_left (t : ℝ) : L' a t = roundMap T j t₀ σ (-Complex.I) t := by
  obtain ⟨κ, -, hT⟩ := h.tube_left
  rw [← T'.core, hT t 0 (by simp), mul_zero, zero_mul, pairPoint]
  congr 1
  ring

/-- The circle over the zero `i`. -/
theorem apply_right (t : ℝ) : L' b t = roundMap T j t₀ σ Complex.I (-t) := by
  obtain ⟨κ, -, hT⟩ := h.tube_right
  rw [← T'.core, hT t 0 (by simp), map_zero, mul_zero, zero_mul, pairPoint]
  congr 1
  ring

/-- There are two more circles. -/
theorem card_eq : n' = n + 2 := by
  have h1 := Set.ncard_add_ncard_compl (range e)
  rw [h.range_eq, compl_compl, ncard_pair h.ne, ← h.range_eq, ← image_univ,
    ncard_image_of_injective _ h.injective, ncard_univ, Nat.card_fin, Nat.card_fin] at h1
  exact h1.symm

/-- The new binding. -/
theorem mem_binding_iff {x : M} : x ∈ ⋃ i, range (L' i) ↔ x ∈ ⋃ i, range (L i) ∨
    ∃ ζ θ, (ζ = Complex.I ∨ ζ = -Complex.I) ∧ roundMap T j t₀ σ ζ θ = x := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, t, rfl⟩
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      exact Or.inl ⟨i, t, (h.apply_old i t).symm⟩
    · rw [h.range_eq, notMem_compl_iff] at hk
      rcases hk with rfl | rfl
      · exact Or.inr ⟨_, t, Or.inr rfl, (h.apply_left t).symm⟩
      · exact Or.inr ⟨_, -t, Or.inl rfl, (h.apply_right t).symm⟩
  · rintro (⟨i, t, rfl⟩ | ⟨_, θ, rfl | rfl, rfl⟩)
    · exact ⟨e i, t, h.apply_old i t⟩
    · exact ⟨b, -θ, by rw [h.apply_right, neg_neg]⟩
    · exact ⟨a, θ, h.apply_left θ⟩

end IsPairBook

end FurtherProofs.ContactClass
