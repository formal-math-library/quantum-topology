import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.List.PairSublist

/-!
# The morphisms of the associative operad as based maps with ordered fibres

Lurie describes the category of operators of the associative operad so: a morphism from `⟨m⟩` to
`⟨n⟩` is a based map with a linear order on each fibre, and the fibres of a composite have the
lexicographic order. In `CategoryTheory.Ass.Hom` the order of a fibre is recorded as a list, where
`i` comes before `i'` exactly when `[i, i']` is a sublist.

## Main results

* `CategoryTheory.Ass.Hom.existsUnique_linearOrder`: the lists give linear orders of the fibres.
* `CategoryTheory.Ass.Hom.existsUnique_of_linearOrder`: every choice of linear orders occurs once.
* `CategoryTheory.Ass.Hom.pair_sublist_comp_iff`: composites have the lexicographic order.
-/

namespace CategoryTheory.Ass.Hom

variable {m n : ℕ}

/-- **The order of a fibre.** For a morphism `f` of the associative operad there is exactly one
linear order of the fibre over `j` for which `i` is less than `i'` when it comes before `i'` in the
list of the fibre. -/
theorem existsUnique_linearOrder (f : Ass.Hom m n) (j : Fin n) :
    ∃! L : LinearOrder {i : Fin m // f.toFinPointed.hom.toFun (some i) = some j},
      ∀ i i', L.lt i i' ↔ [i.1, i'.1].Sublist (f.fibre j) := by
  classical
  have : IsStrictTotalOrder {i : Fin m // f.toFinPointed.hom.toFun (some i) = some j}
      fun i i' => [i.1, i'.1].Sublist (f.fibre j) :=
    { irrefl i := List.nodup_iff_sublist.1 (f.nodup j) i.1
      trans _ _ _ := List.pair_sublist_trans (f.nodup j)
      trichotomous i i' h h' := Subtype.ext <| by_contra fun hne =>
        (List.pair_sublist_total ((f.mem_fibre _ j).2 i.2) ((f.mem_fibre _ j).2 i'.2) hne).elim
          h h' }
  exact ⟨linearOrderOfSTO _, fun _ _ => Iff.rfl, fun _ hL => LinearOrder.ext_lt hL⟩

/-- **Every choice of linear orders of the fibres** of a based map comes from exactly one morphism
of the associative operad. -/
theorem existsUnique_of_linearOrder (α : FinPointed.of m ⟶ FinPointed.of n)
    (L : ∀ j, LinearOrder {i : Fin m // α.hom.toFun (some i) = some j}) :
    ∃! f : Ass.Hom m n, f.toFinPointed = α ∧
      ∀ j i i', (L j).lt i i' ↔ [i.1, i'.1].Sublist (f.fibre j) := by
  choose F hF hm hs using fun j => List.exists_pair_sublist_iff
    (r := fun a b => ∃ ha hb, (L j).lt ⟨a, ha⟩ ⟨b, hb⟩) (fun _ _ ⟨ha, hb, _⟩ => ⟨ha, hb⟩)
    (fun _ ⟨_, _, h⟩ => @lt_irrefl _ (L j).toPreorder _ h)
    (fun _ _ _ ⟨ha, _, h⟩ ⟨_, hc, h'⟩ => ⟨ha, hc, @lt_trans _ (L j).toPreorder _ _ _ h h'⟩)
    fun _ _ ha hb hne => (@lt_or_gt_of_ne _ (L j) ⟨_, ha⟩ ⟨_, hb⟩ (hne ∘ congrArg Subtype.val)).imp
      (⟨ha, hb, ·⟩) (⟨hb, ha, ·⟩)
  refine ⟨⟨α, F, hF, fun i j => hm j i⟩, ⟨rfl, fun j i i' =>
    ⟨fun h => (hs j _ _).2 ⟨i.2, i'.2, h⟩, fun h => ((hs j _ _).1 h).2.2⟩⟩, ?_⟩
  rintro f ⟨rfl, h⟩
  exact Ass.Hom.ext rfl (funext fun j => List.eq_of_pair_sublist (f.nodup j) (hF j)
    (fun i => (f.mem_fibre i j).trans (hm j i).symm) fun i i' hi => (hs j _ _).2
      ⟨(f.mem_fibre i j).1 (List.left_mem_of_pair_sublist hi),
        (f.mem_fibre i' j).1 (List.right_mem_of_pair_sublist hi), (h j _ _).2 hi⟩)

/-- **Composites have the lexicographic order**: in the fibre of `f ≫ g` over `k` the element `a`
comes before `b` when it does so in a fibre of `f` over an element of the fibre of `g`, or when the
image of `a` comes before that of `b` in the fibre of `g`. -/
theorem pair_sublist_comp_iff {x y z : Assoc} (f : x ⟶ y) (g : y ⟶ z) (k : Fin z) {a b : Fin x} :
    [a, b].Sublist (fibre (f ≫ g) k) ↔ (∃ j ∈ fibre g k, [a, b].Sublist (fibre f j)) ∨
      ∃ j j', [j, j'].Sublist (fibre g k) ∧ a ∈ fibre f j ∧ b ∈ fibre f j' :=
  List.pair_sublist_flatMap

end CategoryTheory.Ass.Hom
