import Canon.AffineVariety.Zariski
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Constructible

/-!
# Constructible subsets of the affine line

## Main results

* `AffineVariety.finite_or_finite_compl_of_isConstructible`: they are finite or have finite
  complement.
-/

namespace AffineVariety

open Topology

variable {k : Type*} [Field k]

/-- A polynomial in one variable vanishes everywhere or at finitely many points. -/
theorem finite_setOf_eval_eq_zero (p : MvPolynomial (Fin 1) k) :
    {x | MvPolynomial.eval x p = 0} = Set.univ ∨ {x | MvPolynomial.eval x p = 0}.Finite := by
  set q : Polynomial k := MvPolynomial.aeval (fun _ => Polynomial.X) p with hq
  have h : ∀ x : Fin 1 → k, q.eval (x 0) = MvPolynomial.eval x p := by
    intro x
    have e : (Polynomial.aeval (x 0)).comp (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial k)) =
        MvPolynomial.aeval x := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.aeval_X, Subsingleton.elim i 0]
    exact DFunLike.congr_fun e p
  rcases eq_or_ne q 0 with h0 | h0
  · refine Or.inl (Set.eq_univ_of_forall fun x => ?_)
    rw [Set.mem_ofPred_eq, ← h, h0, Polynomial.eval_zero]
  · refine Or.inr (Set.Finite.of_finite_image (f := fun x : Fin 1 → k => x 0) ?_ ?_)
    · refine (q.rootSet_finite k).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Polynomial.mem_rootSet]
      exact ⟨h0, (h x).trans hx⟩
    · exact fun x _ y _ hxy => funext fun i => by rw [Subsingleton.elim i 0]; exact hxy

/-- A constructible subset of the affine line is finite or has finite complement. -/
theorem finite_or_finite_compl_of_isConstructible {s : Set (Fin 1 → k)}
    (hs : @IsConstructible _ (zariskiTopology k (Fin 1)) s) : s.Finite ∨ sᶜ.Finite := by
  let := zariskiTopology k (Fin 1)
  induction hs using BooleanSubalgebra.closure_bot_sup_induction with
  | mem U hU =>
    obtain ⟨S, hS⟩ := (isClosed_iff_isAlgebraicSet _).1 hU.1.isClosed_compl
    by_cases h : ∀ p ∈ S, {x | MvPolynomial.eval x p = 0} = Set.univ
    · left
      have e : Uᶜ = Set.univ := by
        rw [hS]
        exact Set.eq_univ_of_forall fun x p hp => (h p hp).ge (Set.mem_univ x)
      rw [Set.compl_univ_iff.1 e]
      exact Set.finite_empty
    · right
      push Not at h
      obtain ⟨p, hp, hp'⟩ := h
      rw [hS]
      exact ((finite_setOf_eval_eq_zero p).resolve_left hp').subset fun x hx => hx p hp
  | bot => exact Or.inl Set.finite_empty
  | sup U _ V _ hU hV =>
    have e : (U ⊔ V)ᶜ = Uᶜ ∩ Vᶜ := Set.compl_union ..
    rw [e]
    rcases hU with hU | hU
    · rcases hV with hV | hV
      · exact Or.inl (hU.union hV)
      · exact Or.inr (hV.subset Set.inter_subset_right)
    · exact Or.inr (hU.subset Set.inter_subset_left)
  | compl U _ hU =>
    rw [compl_compl]
    exact hU.symm

end AffineVariety
