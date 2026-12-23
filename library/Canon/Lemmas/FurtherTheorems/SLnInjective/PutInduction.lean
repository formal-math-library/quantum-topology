/-
Framed tangles are composites of crossings, cups and caps between vertical strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Tangle.Ribbon.Generation

/-!
# Induction over framed tangles

## Main results

* `FurtherTheorems.SLnInjective.put_induction`: a property of vertical strands and of crossings, cups
  and caps between vertical strands that composites keep holds for all framed tangles.
-/

open CategoryTheory TangleB

namespace FurtherTheorems.SLnInjective

/-- **Induction over framed tangles.** A property of vertical strands and of crossings, cups and
caps between vertical strands that composites keep holds for all framed tangles. -/
theorem put_induction {P : ∀ {s t : List Bool}, (FT.of s ⟶ FT.of t) → Prop}
    (id : ∀ s : List Bool, P (𝟙 (FT.of s)))
    (comp : ∀ {s t r : List Bool} (f : FT.of s ⟶ FT.of t) (g : FT.of t ⟶ FT.of r),
      P f → P g → P (f ≫ g))
    (cup : ∀ {s t : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [] ++ b)
      (ht : t = a ++ [x, !x] ++ b), P (put (cupOf x) a b hs ht))
    (cap : ∀ {s t : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [x, !x] ++ b)
      (ht : t = a ++ [] ++ b), P (put (capOf x) a b hs ht))
    (hfront : ∀ {s t : List Bool} (a b : List Bool) (x y : Bool) (hs : s = a ++ [x, y] ++ b)
      (ht : t = a ++ [y, x] ++ b), P (put (front [x] [y]) a b hs ht))
    (hback : ∀ {s t : List Bool} (a b : List Bool) (x y : Bool) (hs : s = a ++ [y, x] ++ b)
      (ht : t = a ++ [x, y] ++ b), P (put (back [x] [y]) a b hs ht))
    {s t : List Bool} (f : FT.of s ⟶ FT.of t) : P f := by
  obtain ⟨W, h, rfl⟩ := FramedHom.stacking.exists_wordClass_eq f
  induction W generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact id s
  | cons k W ih =>
    obtain rfl : s = k.src := h.1
    have hk : (FramedHom.stacking.slabClass k : FT.of k.src ⟶ FT.of k.tgt) =
        put (RibbonCat.genClass k.gen : FT.of k.gen.dom ⟶ FT.of k.gen.cod) k.left k.right
          (List.append_assoc ..).symm (List.append_assoc ..).symm :=
      eq_of_heq ((putRight_putLeft _ _ _).symm.trans (heq_put ..).symm)
    refine comp (t := k.tgt) (FramedHom.stacking.slabClass k) _ ?_ (ih h.2)
    rw [hk]
    rcases k with ⟨l, ⟨_ | _, x, y⟩ | x | _ | _, m⟩
    · have e : (FramedHom.crossing false x y : FT.of [x, y] ⟶ FT.of [y, x]) = back [y] [x] :=
        Homfly.crossing_false_eq_braiding x y
      exact (congrArg (fun f => P (put f l m _ _)) e).mpr (hback l m y x _ _)
    · have e : (FramedHom.crossing true x y : FT.of [x, y] ⟶ FT.of [y, x]) = front [x] [y] :=
        Homfly.crossing_true_eq_braiding x y
      exact (congrArg (fun f => P (put f l m _ _)) e).mpr (hfront l m x y _ _)
    · exact cup l m x _ _
    · exact cap l m true _ _
    · exact cap l m false _ _

end FurtherTheorems.SLnInjective
