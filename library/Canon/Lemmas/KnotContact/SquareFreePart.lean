/-
The part of a polynomial without its trivial factors as a product of prime factors.
-/
import Canon.Lemmas.KnotContact.FactorRemovalExists
import Mathlib.RingTheory.Radical.Basic

/-!
# The non-trivial part is a product of prime factors

The square-free part of an element of a factorial ring without its discarded factors is, up to a
unit, the product of its normalised prime factors that are kept, each taken once.  If all factors
are kept it is the radical.

## Main results

* `KnotContact.isNontrivialPart_iff_associated_prod`: the product of the kept prime factors.
* `KnotContact.isNontrivialPart_true_iff_associated_radical`: the radical.
-/

namespace KnotContact

open UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R] {a b : R}

/-- The element `b` is the non-trivial part of `a ≠ 0` exactly if it is, up to a unit, the product
of the normalised prime factors of `a` in the class of factors to be kept, each taken once. -/
theorem isNontrivialPart_iff_associated_prod {keep : R → Prop} [DecidablePred keep]
    (hkeep : ∀ p q : R, Associated p q → keep p → keep q) (ha : a ≠ 0) :
    IsNontrivialPart keep a b ↔ Associated b (((primeFactors a).filter keep).prod id) := by
  have : Nontrivial R := ⟨a, 0, ha⟩
  have key : ∀ {b : R}, IsNontrivialPart keep a b →
      Associated b (((primeFactors a).filter keep).prod id) := fun {b} h => by
    have e : (primeFactors a).filter keep = primeFactors b := by
      ext p
      rw [Finset.mem_filter, mem_primeFactors, mem_primeFactors, mem_normalizedFactors_iff' ha,
        mem_normalizedFactors_iff' h.1.ne_zero]
      exact ⟨fun H => ⟨H.1.1, H.1.2.1, (h.2 p H.1.1).2 ⟨H.1.2.2, H.2⟩⟩,
        fun H => ⟨⟨H.1, H.2.1, ((h.2 p H.1).1 H.2.2).1⟩, ((h.2 p H.1).1 H.2.2).2⟩⟩
    rw [e]
    exact (radical_associated h.1.isRadical h.1.ne_zero).symm
  refine ⟨key, fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_isNontrivialPart hkeep ha
  have h := h.trans (key hc).symm
  exact ⟨h.squarefree_iff.2 hc.1, fun p hp => h.dvd_iff_dvd_right.trans (hc.2 p hp)⟩

/-- If every factor is kept, the non-trivial part is the radical, up to a unit. -/
theorem isNontrivialPart_true_iff_associated_radical (ha : a ≠ 0) :
    IsNontrivialPart (fun _ : R => True) a b ↔ Associated b (radical a) := by
  rw [isNontrivialPart_iff_associated_prod (fun _ _ _ _ => trivial) ha, Finset.filter_true, radical]

end KnotContact
