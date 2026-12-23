/-
Words of slabs of clasps.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspRing

/-!
# The words of the clasps

A clasp is drawn by a cup, two crossings and a cap, and a kinked clasp by one more crossing before
the cap.  In the presented ribbon category these words of slabs stand for the clasps.

## Main definitions

* `FurtherTheory.CylinderValues.claspWord`, `FurtherTheory.CylinderValues.kinkedWord`.

## Main results

* `FurtherTheory.CylinderValues.ofWord_claspWord_true`,
  `FurtherTheory.CylinderValues.ofWord_claspWord_false`,
  `FurtherTheory.CylinderValues.ofWord_kinkedWord`.
-/

open CategoryTheory MonoidalCategory Pivotal TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FurtherTheory.CylinderValues

/-- A cup, two crossings of sign `p` with the first strand of the lower arc, and the cap of this
arc. -/
def claspWord (p s t : Bool) : List (Slab sig) :=
  [⟨[], .cup s, [t, !t]⟩, ⟨[s], .box (p, !s, t), [!t]⟩, ⟨[s], .box (p, t, !s), [!t]⟩,
    ⟨[s, !s], .cap (!t), []⟩]

/-- A cup, two negative crossings with the first strand of the lower arc, and the cap of this arc
after a positive crossing of its two strands. -/
def kinkedWord (s t : Bool) : List (Slab sig) :=
  [⟨[], .cup s, [t, !t]⟩, ⟨[s], .box (false, !s, t), [!t]⟩, ⟨[s], .box (false, t, !s), [!t]⟩,
    ⟨[s, !s], .box (true, t, !t), []⟩, ⟨[s, !s], .cap t, []⟩]

/-- The word of a clasp joins the ends of its two arcs. -/
theorem isPath_claspWord (p s t : Bool) : IsPath [t, !t] (claspWord p s t) [s, !s] := by
  cases s <;> cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The word of a kinked clasp joins the ends of its two arcs. -/
theorem isPath_kinkedWord (s t : Bool) : IsPath [t, !t] (kinkedWord s t) [s, !s] := by
  cases s <;> cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A clasp with the associators written out. -/
theorem linkedArcs_eq {C : Type*} [Category C] [MonoidalCategory C] {A A' P P' : C}
    (η : 𝟙_ C ⟶ A ⊗ A') (m : A' ⊗ P ⟶ A' ⊗ P) (e : P ⊗ P' ⟶ 𝟙_ C) :
    linkedArcs η m e = (λ_ (P ⊗ P')).inv ≫ η ▷ (P ⊗ P') ≫ (α_ A A' (P ⊗ P')).hom ≫
      A ◁ ((α_ A' P P').inv ≫ m ▷ P' ≫ (α_ A' P P').hom) ≫ (α_ A A' (P ⊗ P')).inv ≫
      (A ⊗ A') ◁ e ≫ (ρ_ (A ⊗ A')).hom := by
  unfold linkedArcs
  monoidal

/-- **The word with positive crossings** stands for the clasp with the double braiding. -/
theorem ofWord_claspWord_true (s t : Bool) :
    ofWord (claspWord true s t) (isPath_claspWord true s t) = mirrorHook s t := by
  unfold mirrorHook
  rw [linkedArcs_eq, monodromy, braiding_pt_pt, braiding_pt_pt]
  refine congrArg TangleB.RibbonCat.proj.map (Autonomous.WordCat.homMk_congr ?_)
  simp [Autonomous.WordCat.Word.comp, Autonomous.WordCat.Word.whiskerLeft,
    Autonomous.WordCat.Word.whiskerRight, Autonomous.WordCat.Word.gen,
    Autonomous.WordCat.Word.ofEq, Slab.addLeft]
  rfl

/-- **The word with negative crossings** stands for the clasp with the inverse double braiding. -/
theorem ofWord_claspWord_false (s t : Bool) :
    ofWord (claspWord false s t) (isPath_claspWord false s t) = hook s t := by
  unfold hook
  rw [linkedArcs_eq, braiding_pt_pt, braiding_pt_pt]
  refine congrArg TangleB.RibbonCat.proj.map (Autonomous.WordCat.homMk_congr ?_)
  simp [Autonomous.WordCat.Word.comp, Autonomous.WordCat.Word.whiskerLeft,
    Autonomous.WordCat.Word.whiskerRight, Autonomous.WordCat.Word.gen,
    Autonomous.WordCat.Word.ofEq, Slab.addLeft]
  rfl

/-- **The word with the kink** stands for the kinked clasp. -/
theorem ofWord_kinkedWord (s t : Bool) :
    ofWord (kinkedWord s t) (isPath_kinkedWord s t) = kinkedHook s t := by
  unfold kinkedHook
  rw [linkedArcs_eq, braiding_pt_pt, braiding_pt_pt, braiding_pt_pt]
  refine congrArg TangleB.RibbonCat.proj.map (Autonomous.WordCat.homMk_congr ?_)
  simp [Autonomous.WordCat.Word.comp, Autonomous.WordCat.Word.whiskerLeft,
    Autonomous.WordCat.Word.whiskerRight, Autonomous.WordCat.Word.gen,
    Autonomous.WordCat.Word.ofEq, Slab.addLeft]
  rfl

end FurtherTheory.CylinderValues

end
