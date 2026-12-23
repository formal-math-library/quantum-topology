/-
The Euler characteristic of hat link Floer homology does not depend on the coefficients.
-/
import Canon.KnotFloer.HatHomology
import Canon.Lemmas.Grid.EulerCharacteristic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Euler characteristic of the integral groups

The graded Euler characteristic of the hat grid homology of a link is the same over all domains of
coefficients, since it is determined by the signed count of the grid states.  So the integral groups
have that of the groups over the field with two elements, in every Alexander multi-grading.

## Main results

* `FurtherNotions.KnotFloer.gradedEulerChar_gridHomology_eq`: two domains of coefficients.
* `FurtherNotions.KnotFloer.finsum_negOnePow_finrank_hatLinkHomology`: the integral groups.
-/

open AddMonoidAlgebra Module

namespace FurtherNotions.KnotFloer

/-- The coefficients of the graded Euler characteristic. -/
theorem coeff_gradedEulerChar {k A : Type*} [Semiring k] {H : ℤ → A → Type*}
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)]
    (h : {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0}.Finite) (s : A) :
    (gradedEulerChar k H).coeff s = ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * (finrank k (H d s) : ℤ) := by
  classical
  have e : ∀ d : ℤ, (d.negOnePow : ℤ) * (finrank k (H d s) : ℤ) ≠ 0 →
      d ∈ (h.toFinset.filter (·.2 = s)).image Prod.fst := fun d hd => by
    refine Finset.mem_image.2 ⟨(d, s), Finset.mem_filter.2 ⟨h.mem_toFinset.2 fun h0 => hd ?_, rfl⟩,
      rfl⟩
    rw [h0, Nat.cast_zero, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ e, Finset.sum_image, Finset.sum_filter, gradedEulerChar,
    finsum_eq_sum_of_support_subset (s := h.toFinset) _
      ((support_gradedEulerChar_term_subset H).trans h.coe_toFinset.ge),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hp
    · rw [hp]
    · rfl
  · exact fun p hp q hq hpq => Prod.ext hpq
      ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm)

variable {n : ℕ} (G : Grid.Diagram n)

/-- **The Euler characteristic of grid homology** does not depend on the coefficients. -/
theorem gradedEulerChar_gridHomology_eq {k k' : Type*} [CommRing k] [IsDomain k]
    [IsNoetherianRing k] [CommRing k'] [IsDomain k'] [IsNoetherianRing k']
    {S S' : Grid.EmptyRectB n → ℤˣ} (hS : Grid.IsSignFunction k S)
    (hS' : Grid.IsSignFunction k' S') (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    gradedEulerChar k (fun d s => G.gridHomology k S Z d s) =
      gradedEulerChar k' (fun d s => G.gridHomology k' S' Z d s) := by
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ h => ?_)
    ((G.gradedEulerChar_gridHomology_mul_prod k hS Z hZ).trans
      (G.gradedEulerChar_gridHomology_mul_prod k' hS' Z hZ).symm)
  have h0 := congrArg (fun x : AddMonoidAlgebra ℤ (G.Component → ℚ) => x.coeff 0) h
  simp [AddMonoidAlgebra.one_def] at h0

/-- **The integral hat link Floer groups** have the Euler characteristic of those over the field
with two elements. -/
theorem finsum_negOnePow_finrank_hatLinkHomology (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (s : G.Component → ℚ) :
    ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * (finrank ℤ (_root_.KnotFloer.hatLinkHomology G S u d s) : ℤ) =
      ∑ᶠ d : ℤ, (d.negOnePow : ℤ) * (finrank (ZMod 2)
        (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u.1) d s) : ℤ) := by
  have hZ : ∀ c, ∃ z ∈ Finset.univ.image u.1, G.comp z = c := fun c =>
    ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩
  have h2 : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) :=
    Grid.isSignFunction_of_two_eq_zero rfl _
  have hfin : ∀ {k : Type} [CommRing k] [Nontrivial k] {S : Grid.EmptyRectB n → ℤˣ},
      Grid.IsSignFunction k S → {p : ℤ × (G.Component → ℚ) |
        finrank k (G.gridHomology k S (Finset.univ.image u.1) p.1 p.2) ≠ 0}.Finite := fun hS => by
    refine (G.finite_setOf_nontrivial_gridHomology _ hS _ hZ).subset fun p hp => ?_
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hp Module.finrank_zero_of_subsingleton
  have h := congrArg (·.coeff s) (gradedEulerChar_gridHomology_eq G (S.isSignFunction ℤ) h2
    (Finset.univ.image u.1) hZ)
  rwa [coeff_gradedEulerChar (hfin (S.isSignFunction ℤ)), coeff_gradedEulerChar (hfin h2)] at h

end FurtherNotions.KnotFloer
