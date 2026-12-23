/-
The spectral sequence of a filtered complex whose steps are numbered anew.
-/
import Canon.Lemmas.Homology.PageHomology

/-!
# Filtrations numbered anew

If the steps of the filtrations of a complex are numbered anew, then so are the pages of its
spectral sequence, and nothing else changes.

## Main results

* `FilteredComplex.exists_page_equiv_add`: the pages are numbered anew.
-/

namespace FilteredComplex

variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- If the step `i + n` of every filtration gets the number `i`, then so does the page `i + n`:
there is an isomorphism of pages under which the classes of one element correspond. -/
theorem exists_page_equiv_add (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) {n i q : ℤ} (r : ℤ) (h : i + n = q) :
    ∃ e : page dIn dOut (fun j => FA (j + n)) (fun j => FB (j + n)) (fun j => FC (j + n)) r i ≃ₗ[R]
        page dIn dOut FA FB FC r q,
      ∀ (x : ↥(cycles dOut (fun j => FB (j + n)) (fun j => FC (j + n)) r i))
        (y : ↥(cycles dOut FB FC r q)), (x : B) = y →
          e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  subst h
  refine exists_subquotient_congr ?_ ?_
  · simp only [cycles, add_right_comm i r n]
  · simp only [boundaries, cycles]
    ring_nf

end FilteredComplex
