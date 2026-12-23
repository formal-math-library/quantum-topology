/-
The polynomial representations of a classical group are its algebraic representations.
-/
import Canon.LinearAlgebraicGroup.Basic
import Canon.RepresentationTheory.PolynomialRep

/-!
# Polynomial and algebraic representations of a group of matrices

A finite-dimensional representation of a linear algebraic group is algebraic when its matrix
coefficients are regular functions: polynomials in the entries and the inverse of the determinant.
If the determinant has finite order on the group, as on the orthogonal, the symplectic and the
special linear groups, its inverse is a polynomial too, and these are the polynomial
representations.

## Main results

* `FDRep.isPolynomial_iff_forall_mem_regularFunctions`.
-/

universe u v

namespace FDRep

open Matrix LinearAlgebraicGroup

/-- **Polynomial representations are the algebraic ones.**  Let `G` be a group of matrices whose
determinants have a common finite order, as in the orthogonal, the symplectic and the special linear
groups.  A finite-dimensional representation of `G` is polynomial exactly when its matrix
coefficients are regular functions on `G`, restrictions of regular functions on `GL n k`. -/
theorem isPolynomial_iff_forall_mem_regularFunctions {k : Type u} [Field k] [Infinite k]
    {G : Type v} [Group G] {n : Type} [Fintype n] [DecidableEq n] (ι : G →* Matrix n n k) {m : ℕ}
    (hm : m ≠ 0) (hι : ∀ g, (ι g).det ^ m = 1) (V : FDRep k G) :
    IsPolynomial ι V ↔ ∀ (v : V) (φ : V →ₗ[k] k),
      ∃ f ∈ regularFunctions n k, ∀ g, φ (V.ρ g v) = f (ι.toHomUnits g) := by
  refine forall₂_congr fun v φ => ⟨fun ⟨p, hp⟩ => ?_, fun ⟨f, hf, h⟩ => ?_⟩
  · let x (i : n × n) (g : GL n k) : k := (g : Matrix n n k) i.1 i.2
    refine ⟨MvPolynomial.aeval x p, ?_, fun g => (hp g).trans ?_⟩
    · exact Algebra.adjoin_mono Set.subset_union_left
        ((Algebra.adjoin_range_eq_range_aeval k x).ge ⟨p, rfl⟩)
    · exact (MvPolynomial.comp_aeval_apply x
        (Pi.evalAlgHom k (fun _ => k) (ι.toHomUnits g)) p).symm
  · suffices ∃ p : MvPolynomial (n × n) k, ∀ g,
        f (ι.toHomUnits g) = MvPolynomial.eval (Function.uncurry (ι g)) p from
      this.imp fun p hp g => (h g).trans (hp g)
    clear h
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ | rfl := hf
      · exact ⟨.X i, fun g => by simp [Function.uncurry]⟩
      · refine ⟨(Matrix.of fun i j => .X (i, j)).det ^ (m - 1), fun g => ?_⟩
        have e : (MvPolynomial.eval (Function.uncurry (ι g))).mapMatrix
            (Matrix.of fun i j => .X (i, j)) = ι g := by ext; simp [Function.uncurry]
        rw [map_pow, RingHom.map_det, e]
        exact inv_eq_of_mul_eq_one_right ((mul_pow_sub_one hm _).trans (hι g))
    | algebraMap c => exact ⟨.C c, fun g => (MvPolynomial.eval_C c).symm⟩
    | add f f' _ _ hf hf' =>
      obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro hf hf'
      exact ⟨p + q, fun g => by simp [hp, hq]⟩
    | mul f f' _ _ hf hf' =>
      obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro hf hf'
      exact ⟨p * q, fun g => by simp [hp, hq]⟩

end FDRep
