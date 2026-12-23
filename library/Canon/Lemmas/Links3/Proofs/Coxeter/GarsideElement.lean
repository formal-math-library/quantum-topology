import Canon.Lemmas.Links3.Proofs.Coxeter.ArtinMonoid
import Canon.Published3.Coxeter.ArtinReversal
import Canon.Published3.Coxeter.GarsideElement
import Canon.Published3.Coxeter.WeakMeet

/-!
# Meets, reversal and the Garside element of a finite Coxeter group

The proof of the `K(π, 1)` theorem for finite Coxeter groups uses the greatest common prefix of two
elements, `CoxeterMatrix.prefixMeet`, the anti-automorphism `CoxeterMatrix.garsideRev` of its monoid
and the central element `CoxeterMatrix.garsideCentral`. This file compares them with the official
meet in the weak order, the official reversal of the Artin monoid and the official Garside element.

## Main results

In the namespace `Published3.Links.ArtinMonoids`, with `garsideEquiv` the isomorphism of the two
monoids:

* `prefixMeet_eq_weakMeet`: the meets agree.
* `garsideEquiv_garsideRev`: the reversals agree.
* `garsideEquiv_garsideCentral`: the central element is the square of the Garside element.
-/

namespace Published3.Links.ArtinMonoids

open CoxeterSystem Coxeter Coxeter.ArtinMonoid

variable {B : Type*} (M : CoxeterMatrix B)

/-- **The meets agree.** The greatest common prefix of two elements of a finite Coxeter group is
their official meet in the weak order. -/
theorem prefixMeet_eq_weakMeet [Fintype B] [DecidableEq B] [Finite M.Group] (v w : M.Group) :
    M.prefixMeet v w = weakMeet M.toCoxeterSystem v w := by
  obtain ⟨h1, h2, h3⟩ := (exists_meet M.toCoxeterSystem v w).choose_spec
  exact CoxeterMatrix.IsPrefix.antisymm M (h3 _ (M.prefixMeet_left v w) (M.prefixMeet_right v w))
    (M.isPrefix_prefixMeet h1 h2)

/-- The official reversal reads products of generators backwards. -/
theorem reverse_prod_generator (ω : List B) :
    reverse (ω.map (generator M)).prod = (ω.reverse.map (generator M)).prod := by
  induction ω with
  | nil => rfl
  | cons s ω ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, ← ih,
      List.map_singleton, List.prod_singleton, reverse, map_mul]
    rfl

/-- **The reversals agree.** The anti-automorphism that inverts the elements of the Coxeter group
is the official reversal, which fixes the generators of the Artin monoid. -/
theorem garsideEquiv_garsideRev (m : M.GarsideMonoid) :
    garsideEquiv M (M.garsideRev m).unop = reverse (garsideEquiv M m) := by
  induction m using M.garside_induction with
  | one => simp [reverse]
  | mul u m ih =>
    have hu : reverse (simpleElement M u) = simpleElement M u⁻¹ := by
      obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced u
      rw [simpleElement_wordProd M hω, reverse_prod_generator, ← wordProd_reverse,
        simpleElement_wordProd M hω.reverse]
    rw [map_mul, MulOpposite.unop_mul, map_mul, ih, M.garsideRev_simple,
      garsideEquiv_garsideSimple, ← hu, map_mul, garsideEquiv_garsideSimple, reverse, reverse,
      reverse, map_mul, MulOpposite.unop_mul]

/-- The longest element of a finite Coxeter group is that of the official Garside element. -/
theorem longest_eq_parabolicLongestElement [Fintype B] [DecidableEq B] [Finite M.Group] :
    M.longest = M.toCoxeterSystem.parabolicLongestElement Set.univ inferInstance := by
  refine (CoxeterMatrix.IsPrefix.eq_of_length_le M (M.isPrefix_longest _) ?_).symm
  refine (Set.exists_max_image (M.toCoxeterSystem.parabolicSubgroup Set.univ : Set M.Group)
    M.toCoxeterSystem.length (Set.toFinite _) ⟨1, one_mem _⟩).choose_spec.2 _ ?_
  rw [parabolicSubgroup, Set.image_univ, M.toCoxeterSystem.subgroup_closure_range_simple]
  exact Subgroup.mem_top _

/-- **The central element** of the monoid of a finite Coxeter group is the square of the official
Garside element. -/
theorem garsideEquiv_garsideCentral [Fintype B] [DecidableEq B] [Finite M.Group] :
    garsideEquiv M M.garsideCentral = garsideElement M ^ 2 := by
  rw [CoxeterMatrix.garsideCentral, map_mul, garsideEquiv_garsideSimple, ← pow_two,
    longest_eq_parabolicLongestElement, garsideElement]

end Published3.Links.ArtinMonoids
