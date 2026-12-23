import Canon.FoamCategories.Webster.Diagram
import Canon.FurtherNotions.RibbonTangleFunctor.Proofs.Reading

/-!
# Slices of diagrams as ribbon tangles

A slice of a diagram of a coloured framed tangle is a crossing, a cup or a cap with parallel strands
on both sides of it.  The class that `FoamCat.Webster.Diagram.tangleClass` has for it is read from
the ribbon tangle of the slice in space, in which the ribbons have the opposite directions: an end
`(c, true)` of a ribbon graph is the end `(c, false)` of a ribbon.

## Main results

* `FoamCat.Webster.reads_slice`: an elementary tangle between vertical bands.
* `FoamCat.Webster.reads_crossing`, `FoamCat.Webster.reads_crossingInv`,
  `FoamCat.Webster.reads_cupClass`, `FoamCat.Webster.reads_capClass`: the elementary tangles.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB TangleStacking
open ComparisonTheorems.RibbonTangleFunctor

universe v u

namespace FoamCat.Webster

/-- The ends of ribbons that belong to the row of a list. -/
theorem word_listRow {V : Type u} : ∀ L : List (V × Bool),
    word (listRow L) = L.map fun a => (a.1, !a.2)
  | [] => rfl
  | [_] => rfl
  | _ :: b :: L => congrArg (List.cons _) (word_listRow (b :: L))

/-- The ends of ribbons that belong to the row of a concatenation. -/
theorem word_listRow_append {V : Type u} (L M : List (V × Bool)) :
    word (listRow (L ++ M)) = word (listRow L) ++ word (listRow M) := by
  simp only [word_listRow, List.map_append]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {L R M M' : List (V × Bool)} {x y z w : TangObjCS V}

/-- Composites with rebracketings are read from the same tangle. -/
theorem reads_rebracket_comp {X Y : FreeMonoidalCategory (V × Bool)} {Z : GraphCat V} {g : x ⟶ y}
    (s : X ⟶ Y) {f : @Quiver.Hom (GraphCat V) _ Y Z} (hX : word X = x) (hg : Reads g f) :
    Reads g (GraphCat.rebracket s ≫ f) := by
  simpa using (reads_rebracket s hX rfl).comp hg

/-- Composites with rebracketings are read from the same tangle. -/
theorem reads_comp_rebracket {X : GraphCat V} {Y Z : FreeMonoidalCategory (V × Bool)} {g : x ⟶ y}
    {f : @Quiver.Hom (GraphCat V) _ X Y} (s : Y ⟶ Z) (hY : word Y = y) (hg : Reads g f) :
    Reads g (f ≫ GraphCat.rebracket s) := by
  simpa using hg.comp (reads_rebracket s hY rfl)

/-- **Slices.**  A graph with parallel strands on both sides of it is read from the tangle of the
graph with vertical bands on both sides of it. -/
theorem reads_slice {K K' : List (V × Bool)} {f : graphRow M ⟶ graphRow M'} {g : x ⟶ y}
    (h : Reads g f) (hx : word (listRow M) = x) (hy : word (listRow M') = y)
    (hz : word (listRow L) = z) (hw : word (listRow R) = w)
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) :
    Reads (z ◁ g ▷ w) (slice f hK hK') := by
  subst hK hK' hx hy hz hw
  rw [slice, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, place]
  refine reads_rebracket_comp _ ?_ (reads_comp_rebracket _ ?_ (Reads.whiskerLeft
    (reads_rebracket_comp _ ?_ (reads_comp_rebracket _ ?_ (h.whiskerRight rfl))) rfl))
  · exact (word_listRow_append _ _).trans (congrArg _ (word_listRow_append _ _))
  · exact congrArg _ (word_listRow_append _ _)
  · exact word_listRow_append _ _
  · rfl

/-- Positive crossings. -/
theorem reads_crossing {K : RibbonTangle V} {a b : V × Bool}
    (h : IsCrossing K true (a.1, !a.2) (b.1, !b.2)) :
    Reads (TangHomCS.mk ⟨K, h.1, h.2.1⟩)
      (GraphCat.homMk (RibbonDiagramB.crossing (FreeMonoidalCategory.of a)
        (FreeMonoidalCategory.of b))) := by
  obtain ⟨a, d⟩ := a
  obtain ⟨b, e⟩ := b
  cases d <;> cases e <;> exact ⟨_, _, h.isReadAs, rfl, rfl⟩

/-- Negative crossings. -/
theorem reads_crossingInv {K : RibbonTangle V} {a b : V × Bool}
    (h : IsCrossing K false (b.1, !b.2) (a.1, !a.2)) :
    Reads (TangHomCS.mk ⟨K, h.1, h.2.1⟩)
      (GraphCat.homMk (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of a)
        (FreeMonoidalCategory.of b))) := by
  obtain ⟨a, d⟩ := a
  obtain ⟨b, e⟩ := b
  cases d <;> cases e <;> exact ⟨_, _, h.isReadAs, rfl, rfl⟩

/-- Cups. -/
theorem reads_cupClass {K : RibbonTangle V} {c : V} {b : Bool} (h : IsCup K (c, b)) :
    Reads (TangHomCS.mk ⟨K, h.1, h.2.1⟩) (cupClass c b) := by
  cases b
  · exact ⟨_, _, h.isReadAs, rfl, rfl⟩
  · exact ⟨_, _, h.isReadAs, rfl, Category.assoc (GraphCat.homMk (RibbonDiagramB.cup c))
      (GraphCat.homMk (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (c, false))
        (FreeMonoidalCategory.of (c, true))))
      (GraphCat.homMk ((RibbonDiagramB.id (FreeMonoidalCategory.of (c, false))).tensor
        (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (c, true)))))⟩

/-- Caps. -/
theorem reads_capClass {K : RibbonTangle V} {c : V} {b : Bool} (h : IsCap K (c, !b)) :
    Reads (TangHomCS.mk ⟨K, h.1, h.2.1⟩) (capClass c b) := by
  cases b
  · exact ⟨_, _, h.isReadAs, rfl, rfl⟩
  · exact ⟨_, _, h.isReadAs, rfl, rfl⟩

end FoamCat.Webster
