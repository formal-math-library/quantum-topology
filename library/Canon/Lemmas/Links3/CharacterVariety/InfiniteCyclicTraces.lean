import Canon.CharacterVariety.Character
import Canon.Lemmas.AlgebraicSet.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Traces of the representations of the infinite cyclic group

The traces of the powers of a matrix `A` of determinant one are polynomials in the trace of `A`.
So a character of the infinite cyclic group in `SL₂(ℂ)` is known from its value at the generator,
and every regular function on the set of characters is a polynomial in that value.

* `Published3.InfiniteCyclic.trace_zpow`: the trace of a power as a Chebyshev polynomial.
* `Published3.InfiniteCyclic.bijective_traceFunction`: evaluation at the generator is a bijection
  from the characters to `ℂ`.
* `Published3.InfiniteCyclic.bijective_aeval`: every regular function is a polynomial in the trace
  function of the generator, in one way.
* `Published3.InfiniteCyclic.finite_zeroLocus`, `Published3.InfiniteCyclic.isClosed_singleton`: the
  closed subsets are those of a line.
* `Published3.InfiniteCyclic.existsUnique_eval`: the homomorphisms from the ring of regular
  functions to `ℂ` are the evaluations at the characters.
-/

namespace Published3.InfiniteCyclic

open CharacterVariety Matrix Polynomial Topology

/-- The trace of the `n`-th power of a matrix of determinant one is a polynomial in its trace, a
Chebyshev polynomial. -/
theorem trace_zpow {R : Type*} [CommRing R] (A : SpecialLinearGroup (Fin 2) R) (n : ℤ) :
    Matrix.trace (A ^ n).1 = (Chebyshev.C R n).eval (Matrix.trace A.1) := by
  have h2 : ∀ m : ℤ, Matrix.trace (A ^ (m + 2)).1 =
      Matrix.trace A.1 * Matrix.trace (A ^ (m + 1)).1 - Matrix.trace (A ^ m).1 := by
    intro m
    have hd := A.2
    rw [det_fin_two] at hd
    have e1 : A ^ (m + 1) = A ^ m * A := zpow_add_one A m
    have e2 : A ^ (m + 2) = A ^ m * A * A := by
      rw [← zpow_add_one, ← zpow_add_one, add_assoc, one_add_one_eq_two]
    rw [e1, e2]
    simp only [SpecialLinearGroup.coe_mul, trace_fin_two, mul_apply, Fin.sum_univ_two]
    linear_combination (-(A ^ m).1 0 0 - (A ^ m).1 1 1) * hd
  induction n using Chebyshev.induct with
  | zero => simp [trace_fin_two]
  | one => simp
  | add_two n h1 h0 =>
    rw [h2, Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, h1, h0]
  | neg_add_one n h0 h1 =>
    have h := h2 (-n - 1)
    rw [show (-n - 1 + 2 : ℤ) = -n + 1 by ring, show (-n - 1 + 1 : ℤ) = -n by ring] at h
    rw [Chebyshev.C_sub_one, eval_sub, eval_mul, eval_X, ← h1, ← h0]
    linear_combination h

/-- The value of a character of the infinite cyclic group at a power of the generator is a
polynomial in its value at the generator. -/
theorem character_apply (χ : characterSet (Multiplicative ℤ)) (n : ℤ) :
    χ.1 (.ofAdd n) = (Chebyshev.C ℂ n).eval (χ.1 (.ofAdd 1)) := by
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ, character, character, ← trace_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- Evaluation at the generator is injective on the characters of the infinite cyclic group, and
takes every complex value. -/
theorem bijective_traceFunction :
    Function.Bijective (traceFunction (Multiplicative.ofAdd (1 : ℤ))) := by
  constructor
  · intro χ χ' h
    refine Subtype.ext (funext fun n => ?_)
    have h' : χ.1 (.ofAdd 1) = χ'.1 (.ofAdd 1) := h
    exact ((character_apply χ n.toAdd).trans (h' ▸ rfl)).trans (character_apply χ' n.toAdd).symm
  · intro t
    let A : SpecialLinearGroup (Fin 2) ℂ := ⟨!![t, -1; 1, 0], by simp⟩
    refine ⟨characterMapB (zpowersHom _ A), ?_⟩
    have h : zpowersHom _ A (.ofAdd 1) = A := zpow_one A
    simp [traceFunction, characterMapB, character, h, A, trace_fin_two]

/-- The trace functions are regular. -/
theorem traceFunction_mem {G : Type*} [Group G] (g : G) :
    traceFunction g ∈ characterCoordinateRing G :=
  Algebra.subset_adjoin (Set.mem_range_self g)

/-- The value at a character of a polynomial in a regular function. -/
theorem aeval_apply {G : Type*} [Group G] (f : characterCoordinateRing G) (p : ℂ[X])
    (χ : characterSet G) : (aeval f p).1 χ = p.eval (f.1 χ) := by
  have h : ((Pi.evalAlgHom ℂ (fun _ : characterSet G => ℂ) χ).comp
      (characterCoordinateRing G).val) (aeval f p) = p.eval (f.1 χ) := by
    rw [← aeval_algHom_apply, ← coe_aeval_eq_eval]
    rfl
  exact h

/-- Every regular function on the characters of the infinite cyclic group is a polynomial in the
trace function of the generator, and only one polynomial gives it. -/
theorem bijective_aeval :
    Function.Bijective (aeval (R := ℂ) (⟨_, traceFunction_mem (.ofAdd 1)⟩ :
      characterCoordinateRing (Multiplicative ℤ))) := by
  constructor
  · intro p q h
    refine Polynomial.funext fun t => ?_
    obtain ⟨χ, rfl⟩ := bijective_traceFunction.surjective t
    have h' := congrArg (fun f => f.1 χ) h
    simp only [aeval_apply] at h'
    exact h'
  · rintro ⟨f, hf⟩
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      refine ⟨Chebyshev.C ℂ n.toAdd, Subtype.ext (funext fun χ => ?_)⟩
      rw [aeval_apply]
      exact (character_apply χ n.toAdd).symm
    | algebraMap r => exact ⟨C r, aeval_C _ r⟩
    | add f g hf hg hf' hg' =>
      obtain ⟨p, hp⟩ := hf'
      obtain ⟨q, hq⟩ := hg'
      exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
    | mul f g hf hg hf' hg' =>
      obtain ⟨p, hp⟩ := hf'
      obtain ⟨q, hq⟩ := hg'
      exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

/-- A regular function other than zero vanishes at finitely many characters. -/
theorem finite_zeroLocus (f : characterCoordinateRing (Multiplicative ℤ)) (hf : f ≠ 0) :
    (AlgebraicSet.zeroLocus _ {f}).Finite := by
  obtain ⟨p, rfl⟩ := bijective_aeval.surjective f
  have hp : p ≠ 0 := fun h => hf (h ▸ map_zero _)
  refine Set.Finite.of_finite_image ((p.rootSet_finite ℂ).subset ?_)
    bijective_traceFunction.injective.injOn
  rintro _ ⟨χ, hχ, rfl⟩
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact ⟨hp, (aeval_apply _ p χ).symm.trans (hχ _ rfl)⟩

/-- A single character is a closed subset. -/
theorem isClosed_singleton (χ : characterSet (Multiplicative ℤ)) :
    IsClosed[AlgebraicSet.zariskiTopology (characterCoordinateRing (Multiplicative ℤ))] {χ} := by
  refine (AlgebraicSet.isClosed_iff _ _).2
    ⟨{⟨_, traceFunction_mem (.ofAdd 1)⟩ - algebraMap ℂ _ (χ.1 (.ofAdd 1))}, ?_⟩
  ext χ'
  rw [Set.mem_singleton_iff, ← bijective_traceFunction.injective.eq_iff, ← sub_eq_zero,
    AlgebraicSet.mem_zeroLocus]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

/-- There are infinitely many characters. -/
theorem infinite_univ : (Set.univ : Set (characterSet (Multiplicative ℤ))).Infinite :=
  Set.infinite_univ_iff.2 (.of_surjective _ bijective_traceFunction.surjective)

/-- Every homomorphism from the ring of regular functions to `ℂ` is evaluation at a single
character. -/
theorem existsUnique_eval (φ : characterCoordinateRing (Multiplicative ℤ) →ₐ[ℂ] ℂ) :
    ∃! χ, χ ∈ Set.univ ∧ ∀ f, φ f = f.1 χ := by
  obtain ⟨χ, hχ⟩ := bijective_traceFunction.surjective (φ ⟨_, traceFunction_mem (.ofAdd 1)⟩)
  refine ⟨χ, ⟨trivial, fun f => ?_⟩, fun χ' h => bijective_traceFunction.injective ?_⟩
  · obtain ⟨p, rfl⟩ := bijective_aeval.surjective f
    refine Eq.trans ?_ (aeval_apply _ p χ).symm
    exact (aeval_algHom_apply φ _ p).symm.trans
      ((congrFun (coe_aeval_eq_eval _) p).trans (congrArg (p.eval ·) hχ.symm))
  · exact (h.2 ⟨_, traceFunction_mem (.ofAdd 1)⟩).symm.trans hχ.symm

end Published3.InfiniteCyclic
