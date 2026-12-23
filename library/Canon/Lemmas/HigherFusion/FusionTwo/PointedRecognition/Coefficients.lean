/-
Coefficients of natural isomorphisms between functors with single basis vectors at each summand.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal

/-!
# Coefficients

Between functors whose basis vectors correspond to the summands of the source every natural
transformation is monomial, so an invertible one is given by a family of units.

## Main results

* `HigherFusion.GradedTwoVect.eq_monoHom_of_injective`: such transformations are monomial.
* `HigherFusion.GradedTwoVect.exists_eq_monoIso`: the invertible ones have units as coefficients.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {A B : GradedTwoVect k G} {f g : A ⟶ B}
  (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b) (ht : ∀ b, g.tgt (e b) = f.tgt b)

/-- A natural transformation into a functor with at most one basis vector at each summand is
monomial. -/
theorem eq_monoHom_of_injective (hg : Function.Injective g.src) (η : f ⟶ g) :
    η = monoHom e (fun b => η.mat b (e b)) hs ht := by
  ext b c
  change η.mat b c = if e b = c then η.mat b (e b) else 0
  split_ifs with h
  · rw [h]
  · exact η.mat_eq_zero b c fun hh => h (hg ((hs b).trans hh.1))

/-- The coefficients of a natural isomorphism into a functor with at most one basis vector at
each summand are units. -/
theorem exists_eq_monoIso (hg : Function.Injective g.src) (η : f ≅ g) :
    ∃ c : f.basis → kˣ, η = monoIso e c hs ht := by
  have h : ∀ b, η.hom.mat b (e b) * η.inv.mat (e b) b = 1 := fun b => by
    have h' := congrArg (fun t => t.mat b b) η.hom_inv_id
    simp only [id_mat, if_pos, comp_mat] at h'
    rw [Finset.sum_eq_single (e b) (fun c _ hc => mul_eq_zero_of_left
      (η.hom.mat_eq_zero b c fun hh => hc (hg (((hs b).trans hh.1).symm))) _)
      (fun hn => absurd (Finset.mem_univ _) hn)] at h'
    exact h'
  refine ⟨fun b => Units.mk0 _ (left_ne_zero_of_mul_eq_one (h b)), Iso.ext ?_⟩
  exact eq_monoHom_of_injective e hs ht hg η.hom

/-- Two monomial transformations with one bijection are equal only with equal coefficients. -/
theorem coefficient_eq_of_monoHom_eq {c c' : f.basis → k} {e' : f.basis ≃ g.basis} {hs' ht'}
    (hg : Function.Injective g.src) (h : monoHom e c hs ht = monoHom e' c' hs' ht')
    (b : f.basis) : c b = c' b := by
  have he : e' b = e b := hg ((hs' b).trans (hs b).symm)
  have h' := congrArg (fun t => t.mat b (e b)) h
  rw [monoHom_mat_apply, ← he, monoHom_mat_apply] at h'
  exact h'

end HigherFusion.GradedTwoVect

end
