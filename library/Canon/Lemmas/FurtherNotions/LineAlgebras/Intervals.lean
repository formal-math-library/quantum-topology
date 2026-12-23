/-
Finite families of open intervals of the line, and the orders of their members.
-/
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut

/-!
# Families of open intervals of the line

A morphism of finite families of non-empty open intervals is a map of pointed sets that embeds the
intervals with one image, disjointly, in an interval of the target.  The intervals with one image
are ordered from left to right, so that the category of these families maps to the category of
finite sets with ordered fibres, whose nerve is the associative ∞-operad.

## Main definitions

* `FurtherNotions.LineAlgebras.IntervalFam`: the category of finite families of open intervals.
* `FurtherNotions.LineAlgebras.orders`: the functor that remembers the order of the intervals.
-/

universe u

open CategoryTheory Set
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

/-! ### Intervals one after the other -/

/-- Every element of `U` is smaller than every element of `V`. -/
def Precedes (U V : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, x < y

theorem Precedes.mono {U U' V V' : Set ℝ} (h : Precedes U V) (hU : U' ⊆ U) (hV : V' ⊆ V) :
    Precedes U' V' :=
  fun x hx y hy => h x (hU hx) y (hV hy)

/-- Of two disjoint intervals the one with a smaller element precedes the other. -/
theorem precedes_of_lt {U V : Set ℝ} (hU : U.OrdConnected) (hV : V.OrdConnected)
    (hd : Disjoint U V) {u v : ℝ} (hu : u ∈ U) (hv : v ∈ V) (h : u < v) : Precedes U V := by
  intro x hx y hy
  by_contra hyx
  rw [not_lt] at hyx
  rcases le_total y u with hyu | huy
  · exact Set.disjoint_left.1 hd hu (hV.out hy hv ⟨hyu, h.le⟩)
  · exact Set.disjoint_left.1 hd (hU.out hu hx ⟨huy, hyx⟩) hy

/-! ### The category of families of intervals -/

/-- A finite family of non-empty open intervals of the line. -/
structure IntervalFam : Type where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  interval : Fin card → {I : Set ℝ // IsBasic univ I}

namespace IntervalFam

/-- The member of index `i`, a set of real numbers. -/
abbrev mem (X : IntervalFam) (i : Fin X.card) : Set ℝ :=
  (X.interval i).1

theorem nonempty_mem (X : IntervalFam) (i : Fin X.card) : (X.mem i).Nonempty :=
  (X.interval i).2.2.1

theorem ordConnected_mem (X : IntervalFam) (i : Fin X.card) : (X.mem i).OrdConnected :=
  (X.interval i).2.2.2.1

/-- The family as a family of disc-like open subsets of the line. -/
abbrev toFam (X : IntervalFam) : Fam.{u} (univ : Set ℝ) :=
  Fam.of fun i => ⟨X.mem i, (X.interval i).2.isDiscLike⟩

instance : Category IntervalFam where
  Hom X Y := {α : Fin X.card → Option (Fin Y.card) // Fam.IsAdmissible X.toFam.{0} Y.toFam α}
  id _ := ⟨some, Fam.isAdmissible_some _⟩
  comp f g := ⟨fun i => (f.1 i).bind g.1, f.2.bind g.2⟩
  id_comp _ := rfl
  comp_id _ := Subtype.ext (funext fun _ => Option.bind_fun_some _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Option.bind_assoc _ _ _)

variable {X Y Z : IntervalFam}

/-- The members with one image, from left to right. -/
theorem exists_orderedFibre (f : X ⟶ Y) (j : Fin Y.card) :
    ∃ l : List (Fin X.card), l.Nodup ∧ (∀ i, i ∈ l ↔ f.1 i = some j) ∧
      l.Pairwise fun a b => Precedes (X.mem a) (X.mem b) := by
  choose p hp using X.nonempty_mem
  let l := ((List.finRange X.card).filter fun i => f.1 i = some j).mergeSort
    fun a b => decide (p a ≤ p b)
  have hmem : ∀ i, i ∈ l ↔ f.1 i = some j := fun i => by
    simp only [l, List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have hnd : l.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)
  have hs : l.Pairwise fun a b => decide (p a ≤ p b) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  refine ⟨l, hnd, hmem, (hs.and hnd).imp_of_mem fun {a b} ha hb h => ?_⟩
  have hd : Disjoint (X.mem a) (X.mem b) := f.2.1 a b j ((hmem a).1 ha) ((hmem b).1 hb) h.2
  exact precedes_of_lt (X.ordConnected_mem a) (X.ordConnected_mem b) hd (hp a) (hp b)
    (lt_of_le_of_ne (of_decide_eq_true h.1) fun hab =>
      Set.disjoint_left.1 hd (hp a) (hab ▸ hp b))

/-- The linear orders from left to right on the sets of intervals with one image. -/
def orderMap (f : X ⟶ Y) : Ass.Hom X.card Y.card where
  toFinPointed := FinPointed.ofPartial f.1
  fibre j := (exists_orderedFibre f j).choose
  nodup j := (exists_orderedFibre f j).choose_spec.1
  mem_fibre i j := (exists_orderedFibre f j).choose_spec.2.1 i

theorem pairwise_fibre_orderMap (f : X ⟶ Y) (j : Fin Y.card) :
    ((orderMap f).fibre j).Pairwise fun a b => Precedes (X.mem a) (X.mem b) :=
  (exists_orderedFibre f j).choose_spec.2.2

/-- The orders are the only ones from left to right. -/
theorem eq_orderMap (f : X ⟶ Y) (g : Ass.Hom X.card Y.card)
    (hg : ∀ i, g.toFinPointed.hom.toFun (some i) = f.1 i)
    (hp : ∀ j, (g.fibre j).Pairwise fun a b => Precedes (X.mem a) (X.mem b)) :
    g = orderMap f := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · rcases o with _ | i
    · exact g.toFinPointed.hom.map_point
    · exact hg i
  · refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => ?_) (hp j) (pairwise_fibre_orderMap f j)
      ((List.perm_ext_iff_of_nodup (g.nodup j) ((orderMap f).nodup j)).2 fun i => ?_)
    · obtain ⟨x, hx⟩ := X.nonempty_mem a
      obtain ⟨y, hy⟩ := X.nonempty_mem b
      exact absurd ((h x hx y hy).trans (h' y hy x hx)) (lt_irrefl _)
    · rw [g.mem_fibre, (orderMap f).mem_fibre, hg]
      rfl

end IntervalFam

open IntervalFam

/-- The functor that remembers, of a family of intervals, the order in which the intervals lie in
those of another family. -/
def orders : IntervalFam ⥤ Assoc where
  obj X := X.card
  map f := orderMap f
  map_id X := (eq_orderMap (𝟙 X) (𝟙 (show Assoc from X.card) :) (fun _ => rfl)
    fun _ => List.pairwise_singleton _ _).symm
  map_comp {X Y Z} f g := by
    let P : Ass.Hom X.card Z.card := @CategoryStruct.comp Assoc _ X.card Y.card Z.card
      (orderMap f) (orderMap g)
    refine (eq_orderMap (f ≫ g) P (fun _ => rfl) fun k => ?_).symm
    refine List.pairwise_flatMap.2 ⟨fun b _ => pairwise_fibre_orderMap f b,
      (pairwise_fibre_orderMap g k).imp fun h a ha a' ha' => h.mono ?_ ?_⟩
    · exact f.2.2 _ _ (((orderMap f).mem_fibre _ _).1 ha)
    · exact f.2.2 _ _ (((orderMap f).mem_fibre _ _).1 ha')

end FurtherNotions.LineAlgebras

end
