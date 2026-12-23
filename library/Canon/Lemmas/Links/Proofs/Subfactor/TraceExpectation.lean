import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Other.Proofs.Subfactor.LambdaLattice

/-!
# Trace-preserving conditional expectations as a relation and as a map

`Subfactor.IsTraceExpectation tr S R E` says that a map `E` is, on a star-subalgebra `R` with the
faithful trace `tr`, the conditional expectation onto a smaller star-subalgebra `S`.
`Canon.Subfactor.IsTraceExpectation tr S x y` relates two elements: `y` is an expectation of `x`
onto `S`. The relation is the graph of the map, and it asks nothing of the functional `tr`.

## Main results

* `Published.Links.TraceExpectation.isTraceExpectation_iff`: a map is an expectation exactly when
  `tr` is a faithful trace on `R ⊇ S` and the graph of the map over `R` is the relation.
* `Published.Links.TraceExpectation.exists_isTraceExpectation`: in a standard λ-lattice the
  relation is the graph of an expectation.
* `Published.Links.TraceExpectation.isTraceExpectation_zero_iff`,
  `Published.Links.TraceExpectation.not_isTraceExpectation_zero`: for the zero functional, which is
  no faithful trace, the relation is not the graph of a map, and there is no expectation.
-/

open scoped ComplexOrder

namespace Published.Links.TraceExpectation

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ}
  {S R : StarSubalgebra ℂ B} {E : B → B}

/-- The relation `Canon.Subfactor.IsTraceExpectation` is the graph of the conditional expectation
`Subfactor.IsTraceExpectation`. In full, a map `E` is the conditional expectation of `R` onto `S`
that preserves the faithful trace `tr` of `R` exactly when `S` is contained in `R`, the functional
`tr` is a faithful trace on `R`, and an element `y` is related to an element `x` of `R` if and only
if it is the value `E x`. -/
theorem isTraceExpectation_iff :
    Subfactor.IsTraceExpectation tr S R E ↔
      S ≤ R ∧ (∀ a ∈ R, ∀ b ∈ R, tr (a * b) = tr (b * a)) ∧
        (∀ y ∈ R, y ≠ 0 → 0 < tr (star y * y)) ∧
          ∀ x ∈ R, ∀ y, Canon.Subfactor.IsTraceExpectation tr S x y ↔ E x = y := by
  have hpos : ∀ z : ℂ, (∃ r : ℝ, 0 < r ∧ z = r) ↔ 0 < z := fun z =>
    ⟨fun ⟨r, hr, hz⟩ => hz ▸ Complex.zero_lt_real.2 hr, fun hz =>
      ⟨z.re, (Complex.pos_iff.1 hz).1, Complex.ext rfl (Complex.pos_iff.1 hz).2.symm⟩⟩
  constructor
  · intro h
    refine ⟨h.le, h.tr_mul_comm, fun y hy hy0 => (hpos _).1 (h.tr_star_mul_self_pos y hy hy0),
      fun x hx y => ⟨fun hy => h.apply_eq_of_forall_tr_mul hx hy.1 hy.2, ?_⟩⟩
    rintro rfl
    exact h.apply_mem x hx
  · rintro ⟨hS, hc, hp, hE⟩
    exact ⟨hS, fun x hx => (hE x hx _).2 rfl, hc, fun y hy hy0 => (hpos _).2 (hp y hy hy0)⟩

/-- In a standard λ-lattice the relation `Canon.Subfactor.IsTraceExpectation` to each of the
algebras is the graph of a conditional expectation `Subfactor.IsTraceExpectation` of the union. -/
theorem exists_isTraceExpectation (L : Canon.Subfactor.StandardLambdaLattice) (i j : ℕ) :
    ∃ E : L.Alg → L.Alg, Subfactor.IsTraceExpectation L.tr (L.alg i j) ⊤ E ∧
      ∀ x y, Canon.Subfactor.IsTraceExpectation L.tr (L.alg i j) x y ↔ E x = y := by
  have := L.finiteDimensional i j
  obtain ⟨E, hE⟩ := Subfactor.exists_isTraceExpectation_of_finite (tr := L.tr) (S := L.alg i j)
    (R := ⊤) le_top (fun a _ b _ => L.tr_mul_comm a b) fun y _ hy => by
      have h := Complex.pos_iff.1 (L.tr_star_mul_self_pos y hy)
      exact ⟨_, h.1, Complex.ext rfl h.2.symm⟩
  exact ⟨E, hE, fun x y => (isTraceExpectation_iff.1 hE).2.2.2 x StarSubalgebra.mem_top y⟩

/-- For the zero functional every element of `S` is related to every element. -/
theorem isTraceExpectation_zero_iff {x y : B} :
    Canon.Subfactor.IsTraceExpectation 0 S x y ↔ y ∈ S :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- The zero functional has no conditional expectation, as it is not faithful. -/
theorem not_isTraceExpectation_zero [Nontrivial B] : ¬ Subfactor.IsTraceExpectation 0 S R E := by
  intro h
  obtain ⟨r, hr, h0⟩ := h.tr_star_mul_self_pos 1 (one_mem R) one_ne_zero
  exact hr.ne (Complex.ofReal_injective h0)

end Published.Links.TraceExpectation
