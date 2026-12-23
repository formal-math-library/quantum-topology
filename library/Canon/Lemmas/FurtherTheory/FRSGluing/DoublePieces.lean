/-
The pieces of the double of a cut world sheet.
-/
import Canon.DefectTQFT.FRS.GluingMap
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces

/-!
# The pieces of the double of a cut world sheet

The double of a world sheet that is cut along an interval or a circle consists of what is left of
the double of the old sheet and of hemispheres over the half-discs or caps.  These are the
conditions on the pieces in `IsIntervalGluingMap` and `IsCircleGluingMap`.

## Main definitions

* `FurtherTheory.FRSGluing.IsIntervalPieces Y D D' K`, `FurtherTheory.FRSGluing.IsCirclePieces`.
-/

open CategoryTheory MonoidalCategory Set TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2)
open DefectTQFT.RoundSheets (spacePoint)

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}

/-- The pieces `K` of the double `D'` of a sheet cut along an interval lie over those of the
sheet. -/
structure IsIntervalPieces {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (D : Double X) (D' : Double Y.sheet)
    {F : Unit → S2 → D.surface.surface.carrier}
    (K : CutPieces (M := D.surface.surface) F ε D'.surface.surface) : Prop where
  collar : ∀ i u, |height u| < ε → let p := spacePoint u
    D.incl (F i u) = sheetPoint D (f (p.1, p.2.2)) p.2.1
  cap : ∀ i b, ∀ u ∈ polarCap ε b, let p := spacePoint u
    D'.incl (K.cap i b u) = sheetPoint D' (Y.cap b (p.1, p.2.2)) p.2.1
  rest : ∀ s ∉ equators F,
    D'.incl (K.rest s) = sheetPoint D' (Y.rest (D.incl s).1) (D.incl s).2

/-- The pieces `K` of the double `D'` of a sheet cut along a circle lie over those of the sheet. -/
structure IsCirclePieces {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {φ : bulkFields k A i j}
    {φ' : bulkFields k A i' j'} (Y : CircleCut X f ε i j i' j' φ φ') (D : Double X)
    (D' : Double Y.sheet) {F : Fin 2 → S2 → D.surface.surface.carrier}
    (K : CutPieces (M := D.surface.surface) F ε D'.surface.surface) : Prop where
  collar : ∀ u, |height u| < ε → let p := spacePoint u
    D.incl (F 0 u) = sheetPoint D (f p) 1 ∧
      D.incl (F 1 u) = sheetPoint D (f (p.1, -p.2.1, p.2.2)) (-1)
  cap : ∀ b, ∀ u ∈ polarCap ε b, let p := spacePoint u
    D'.incl (K.cap 0 b u) = sheetPoint D' (Y.cap b p) 1 ∧
      D'.incl (K.cap 1 b u) = sheetPoint D' (Y.cap b (p.1, -p.2.1, p.2.2)) (-1)
  rest : ∀ s ∉ equators F,
    D'.incl (K.rest s) = sheetPoint D' (Y.rest (D.incl s).1) (D.incl s).2

end FurtherTheory.FRSGluing

end
