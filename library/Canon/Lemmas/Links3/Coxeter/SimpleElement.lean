/-
Simple elements of an Artin monoid.
-/
import Canon.Lemmas.Links3.Coxeter.Matsumoto
import Canon.Published3.Coxeter.ArtinMonoid

/-!
# Simple elements of an Artin monoid

* `Published3.Coxeter.ArtinMonoid.braidRelationsHold`: the generators satisfy the braid relations.
* `Published3.Coxeter.ArtinMonoid.simpleElement_wordProd`: the simple element of `w` is the product
  along every reduced word of `w`.
* `Published3.Coxeter.ArtinMonoid.simpleElement_mul`: simple elements multiply when lengths add up.
-/

namespace Published3.Coxeter.ArtinMonoid

open CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B)

/-- The generators of the Artin monoid satisfy the braid relations. -/
theorem braidRelationsHold : M.BraidRelationsHold (generator M) := by
  intro s t
  have key (ω : List B) : (ω.map (generator M)).prod =
      PresentedMonoid.mk (braidRel M) (FreeMonoid.ofList ω) := by
    induction ω with
    | nil => rfl
    | cons a ω ih =>
      rw [List.map_cons, List.prod_cons, ih, FreeMonoid.ofList_cons, map_mul]
      rfl
  rw [key, key]
  by_cases hst : s = t
  · rw [hst]
  by_cases h0 : M s t = 0
  · rw [braidWord, braidWord, M.symmetric t s, h0]
    rfl
  · exact PresentedMonoid.mk_eq_mk_of_rel ⟨s, t, hst, h0, rfl, rfl⟩

/-- The simple element of `w` is the product along every reduced word of `w`. -/
theorem simpleElement_wordProd {ω : List B} (hω : M.toCoxeterSystem.IsReduced ω) :
    simpleElement M (M.toCoxeterSystem.wordProd ω) = (ω.map (generator M)).prod := by
  have h := (M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd ω)).choose_spec
  exact prod_map_eq_of_isReduced (T := Set.univ) M.toCoxeterSystem
    (fun s _ t _ => braidRelationsHold M s t) h.1 hω (fun _ _ => trivial) (fun _ _ => trivial)
    h.2.symm

/-- The simple element of a simple reflection is the generator. -/
theorem simpleElement_simple (s : B) :
    simpleElement M (M.toCoxeterSystem.simple s) = generator M s := by
  have h := simpleElement_wordProd M (ω := [s]) (by
    rw [CoxeterSystem.IsReduced, wordProd_singleton, length_simple, List.length_singleton])
  rw [wordProd_singleton] at h
  exact h.trans (mul_one _)

/-- Simple elements multiply like the elements of the Coxeter group when the lengths add up. -/
theorem simpleElement_mul {u v : M.Group} (h : M.toCoxeterSystem.length (u * v) =
    M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    simpleElement M u * simpleElement M v = simpleElement M (u * v) := by
  obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced u
  obtain ⟨ω', hω', rfl⟩ := M.toCoxeterSystem.exists_isReduced v
  have hr : M.toCoxeterSystem.IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hω.eq, hω'.eq, List.length_append]
  rw [← wordProd_append, simpleElement_wordProd M hr, simpleElement_wordProd M hω,
    simpleElement_wordProd M hω', List.map_append, List.prod_append]

end Published3.Coxeter.ArtinMonoid
