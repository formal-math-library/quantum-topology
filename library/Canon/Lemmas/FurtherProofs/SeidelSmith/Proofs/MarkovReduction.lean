import Canon.Braid.Markov.Proofs

/-!
# Graded modules and Markov moves

Graded modules that belong to data for braids are an invariant of oriented links as soon as they
exist and do not depend on the data for each braid, and are kept by conjugation with a generator and
by both stabilisations.

## Main results

* `SeidelSmith.nonempty_equiv_of_markovMoves`
-/

open Braid
open scoped Manifold

namespace SeidelSmith

/-- A property of pairs of braids of one strand number that is reflexive, transitive and holds for
the conjugates by a generator holds for all conjugates. -/
theorem conj_of_generators {n : ℕ} {r : BraidGroup n → BraidGroup n → Prop} (hr : Equivalence r)
    (h : ∀ i β, r β ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i)) (α β : BraidGroup n) :
    r β (α⁻¹ * β * α) := by
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective n α
  induction g using FreeGroup.induction_on generalizing β with
  | C1 => simpa using hr.refl β
  | of i => exact h i β
  | inv_of i _ =>
    have := h i (BraidGroup.mk n (FreeGroup.of i)⁻¹⁻¹ * β * BraidGroup.mk n (FreeGroup.of i)⁻¹)
    refine hr.symm ?_
    simpa [mul_assoc] using this
  | mul v w hv hw =>
    have := hr.trans (hv β) (hw _)
    simpa [mul_assoc] using this

/-- **Reduction to Markov moves.** Graded modules that belong to data for braids are an invariant
of oriented links if each braid has data, and all data of one braid, of a braid and its conjugate by
a generator, and of a braid and its two stabilisations give isomorphic modules. -/
theorem nonempty_equiv_of_markovMoves {R : Type*} [Semiring R] {A : ∀ n, BraidGroup n → Type*}
    {V : ∀ {n} {β : BraidGroup n}, A n β → ℤ → Type*}
    [∀ {n} {β : BraidGroup n} (D : A n β) k, AddCommMonoid (V D k)]
    [∀ {n} {β : BraidGroup n} (D : A n β) k, Module R (V D k)]
    (hex : ∀ n, 1 ≤ n → ∀ β : BraidGroup n, Nonempty (A n β))
    (hind : ∀ n, 1 ≤ n → ∀ (β : BraidGroup n) (D D' : A n β) (k : ℤ),
      Nonempty (V D k ≃ₗ[R] V D' k))
    (hconj : ∀ n, 1 ≤ n → ∀ (i : Fin (n - 1)) (β : BraidGroup n) (D : A n β)
      (D' : A n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i)) (k : ℤ), Nonempty (V D k ≃ₗ[R] V D' k))
    (hstab : ∀ (b : Bool) (n) (i : Fin n), i.val + 1 = n → ∀ (β : BraidGroup n) (D : A n β)
      (D' : A (n + 1) (BraidGroup.inclSucc n β *
        BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) (k : ℤ),
      Nonempty (V D k ≃ₗ[R] V D' k))
    {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (β : BraidGroup n) (β' : BraidGroup n') (m : ℕ)
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hK : IsClosure β K) (hK' : IsClosure β' K') (h : K.Equivalent K')
    (D : A n β) (D' : A n' β') (k : ℤ) : Nonempty (V D k ≃ₗ[R] V D' k) := by
  let r : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop := fun x y =>
    (1 ≤ x.1 ↔ 1 ≤ y.1) ∧ (1 ≤ x.1 → ∀ (D : A x.1 x.2) (D' : A y.1 y.2) (k : ℤ),
      Nonempty (V D k ≃ₗ[R] V D' k))
  have hr : Equivalence r := by
    refine ⟨fun x => ⟨Iff.rfl, fun h => hind _ h _⟩, fun {x y} h => ⟨h.1.symm, fun hy D D' k =>
      (h.2 (h.1.2 hy) D' D k).map LinearEquiv.symm⟩, fun {x y z} h h' => ⟨h.1.trans h'.1,
        fun hx D D' k => ?_⟩⟩
    obtain ⟨D₁⟩ := hex y.1 (h.1.1 hx) y.2
    obtain ⟨e⟩ := h.2 hx D D₁ k
    obtain ⟨e'⟩ := h'.2 (h.1.1 hx) D₁ D' k
    exact ⟨e.trans e'⟩
  have hs : ∀ x y, IsStabilisation x y → r x y := by
    rintro ⟨n, β⟩ y ⟨i, hi, rfl | rfl⟩
    · exact ⟨⟨fun _ => Nat.le_add_left 1 n, fun _ => by simp only at hi ⊢; omega⟩,
        fun _ => hstab true n i hi β⟩
    · exact ⟨⟨fun _ => Nat.le_add_left 1 n, fun _ => by simp only at hi ⊢; omega⟩,
        fun _ => hstab false n i hi β⟩
  have hM : ∀ x y, MarkovEquiv x y → r x y := fun x y hxy => by
    refine hr.eqvGen_iff.1 (Relation.EqvGen.mono ?_ _ _ hxy)
    rintro ⟨n, β⟩ y (⟨α, rfl⟩ | h | h)
    · exact conj_of_generators (r := fun β β' => r ⟨n, β⟩ ⟨n, β'⟩)
        ⟨fun _ => hr.refl _, hr.symm, hr.trans⟩ (fun i β => ⟨Iff.rfl, fun hn => hconj n hn i β⟩) α β
    · exact hs _ _ h
    · exact hr.symm (hs _ _ h)
  exact (hM ⟨n, β⟩ ⟨n', β'⟩ ((equivalent_closures_iff_markovEquiv_proved hn hn' β β' K K' hK hK').1
    ⟨rfl, h⟩)).2 hn D D' k

end SeidelSmith
