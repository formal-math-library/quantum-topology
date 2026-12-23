/-
A normalised Alexander grading is fixed by the differences of its values.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The shift of a normalised Alexander grading

In a knot complex on the generators of a doubly pointed diagram the numbers of generators of the
Alexander gradings `s` and `-s` have the same parity, whatever the path.  A function with this
symmetry on an oddly large finite set is the only translate of itself with it: two of them would
make the parities periodic, so zero.  So one constant normalises a given level for all paths.

## Main results

* `FloerAnalysis.Surgery.eq_of_symmetric_parities`: the constant is unique.
-/

open Module Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- A level on an oddly large finite set has at most one translate for which opposite levels are
equally frequent modulo two. -/
theorem eq_of_symmetric_parities {G : Type*} [Finite G] (hodd : Odd (Nat.card G)) (f : G → ℤ)
    {k k' : ℤ}
    (h : ∀ s, ({x | f x + k = -s}.ncard : ZMod 2) = {x | f x + k = s}.ncard)
    (h' : ∀ s, ({x | f x + k' = -s}.ncard : ZMod 2) = {x | f x + k' = s}.ncard) : k = k' := by
  classical
  have := Fintype.ofFinite G
  by_contra hne
  let g : ℤ → ZMod 2 := fun t => ({x | f x = t}.ncard : ZMod 2)
  have hg : ∀ c t, (∀ s, ({x | f x + c = -s}.ncard : ZMod 2) = {x | f x + c = s}.ncard) →
      g t = g (-t - 2 * c) := fun c t hc => by
    have e : ∀ s, {x | f x + c = s} = {x | f x = s - c} := fun s => by
      ext x
      simp only [mem_ofPred_eq]
      omega
    have := hc (t + c)
    rw [e, e, show t + c - c = t by ring, show -(t + c) - c = -t - 2 * c by ring] at this
    exact this.symm
  have hper : ∀ t, g t = g (t + 2 * (k - k')) := fun t => by
    rw [hg k t h, hg k' _ h']
    congr 1
    ring
  have hperN : ∀ (n : ℕ) t, g t = g (t + 2 * (k - k') * n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [ih t, hper]
      congr 1
      push_cast
      ring
  -- far out no generator has the level
  have hzero : ∀ t, g t = 0 := fun t => by
    have hinj : Function.Injective fun n : ℕ => t + 2 * (k - k') * (n : ℤ) := fun m n hmn => by
      have h2 : 2 * (k - k') ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 hne)
      exact_mod_cast mul_left_cancel₀ h2 (add_left_cancel hmn)
    obtain ⟨u, ⟨n, hn⟩, hu⟩ :=
      (infinite_range_of_injective hinj).exists_notMem_finite (finite_range f)
    rw [hperN n t]
    simp only at hn
    simp only [g, hn]
    rw [eq_empty_of_forall_notMem (s := {x | f x = u}) fun x hx => hu ⟨x, hx⟩, ncard_empty,
      Nat.cast_zero]
  have hcard : (Nat.card G : ZMod 2) = ∑ t ∈ Finset.univ.image f, g t := by
    simp only [g]
    rw [← Nat.cast_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.image f)
        fun y _ => Finset.mem_image_of_mem f (Finset.mem_univ y)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [ncard_eq_toFinset_card']
    congr 1
    ext y
    simp
  rw [hodd.natCast_zmod_two, Finset.sum_eq_zero fun t _ => hzero t] at hcard
  exact one_ne_zero hcard

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
