import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.Complex.Basic

/-!
# The union of a tower of algebras

A tower of star-algebras may be given as a sequence of maps `A 0 → A 1 → ⋯` or as an increasing
sequence of subalgebras of one algebra.  When the maps are injective, the first is the second inside
the union of the algebras.

## Main definitions and results

* `Published2.Links.Subfactor.Union`: the union.
* `Published2.Links.Subfactor.toUnion`: the maps to the union, which are injective when the maps of
  the tower are, by `Published2.Links.Subfactor.toUnion_injective`.
* `Published2.Links.Subfactor.exists_functional`: functionals on the union.
-/

universe u

namespace Published2.Links.Subfactor

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))

/-- The map from a level of a tower to a later one. -/
def transition (i j : ℕ) (h : i ≤ j) : A i →⋆ₐ[ℂ] A j :=
  Nat.leRec (motive := fun j _ => A i →⋆ₐ[ℂ] A j) (StarAlgHom.id ℂ (A i))
    (fun j _ f => (ι j).comp f) h

theorem transition_self (i : ℕ) : transition ι i i le_rfl = StarAlgHom.id ℂ (A i) :=
  Nat.leRec_self ..

theorem transition_succ {i j : ℕ} (h : i ≤ j) :
    transition ι i (j + 1) (h.trans j.le_succ) = (ι j).comp (transition ι i j h) :=
  Nat.leRec_succ ..

instance : DirectedSystem A (transition ι · · ·) where
  map_self i x := by rw [transition_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ k hjk ih =>
      rw [transition_succ ι hjk, transition_succ ι (hij.trans hjk)]
      exact congrArg (ι k) ih

/-- The union of the algebras of a tower. -/
abbrev Union : Type u := DirectLimit A (transition ι)

/-- The map from a level of a tower to the union. -/
noncomputable def toUnion (k : ℕ) : A k →⋆ₐ[ℂ] Union ι where
  toAlgHom := DirectLimit.Algebra.of A (transition ι) k
  map_star' _ := rfl

theorem toUnion_succ (k : ℕ) (x : A k) : toUnion ι (k + 1) (ι k x) = toUnion ι k x := by
  have h := DirectLimit.Algebra.of_f (R := ℂ) (G := A) (f := transition ι) k.le_succ x
  rw [transition_succ ι le_rfl, transition_self] at h
  exact h

variable {ι}

/-- The levels of a tower of injective maps are subalgebras of the union. -/
theorem toUnion_injective (hι : ∀ k, Function.Injective (ι k)) (k : ℕ) :
    Function.Injective (toUnion ι k) :=
  DirectLimit.mk_injective _ (fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => rw [transition_self]; exact Function.injective_id
    | succ j hij ih => rw [transition_succ ι hij]; exact (hι j).comp ih) k

/-- Compatible functionals on the levels give one on the union. -/
theorem exists_functional (φ : ∀ k, A k →ₗ[ℂ] ℂ) (hφ : ∀ k x, φ (k + 1) (ι k x) = φ k x) :
    ∃ t : Union ι →ₗ[ℂ] ℂ, ∀ k x, t (toUnion ι k x) = φ k x :=
  ⟨DirectLimit.Module.lift ℂ ℕ A (transition ι) φ fun i j hij x => by
    induction j, hij using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ j hij ih => rw [transition_succ ι hij]; exact (hφ j _).trans ih, fun _ _ => rfl⟩

end Published2.Links.Subfactor
