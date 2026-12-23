/-
Glued values of cut world sheets through twice cut doubles.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedValues
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.CutTwice
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.GluingMapValue

/-!
# Glued values through twice cut doubles

A glued value of fields on a cut is the correlator of a cut sheet with these fields, carried to the
double of the sheet by a gluing cobordism.  In a theory of a modular category the gluing cobordisms
of the double, cut twice, and the folded cylinders give the same values.

## Main definitions

* `FurtherNotions.SurfaceGluing.IsCutCircleValue`, `FurtherNotions.SurfaceGluing.IsCutIntervalValue`: glued
  values, with the double cut twice.

## Main results

* `FurtherNotions.SurfaceGluing.isCircleValue_iff`, `FurtherNotions.SurfaceGluing.isIntervalValue_iff`: the
  folded cylinders give the same values.
-/

open CategoryTheory MonoidalCategory DGGPR
open DefectTQFT DefectTQFT.FRS

noncomputable section

universe v

namespace FurtherNotions.SurfaceGluing

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  (Z : RTTheory k θ d) (Xd : Double X)

/-- The vector `w` is a glued value of the fields `φ`, `φ'` on a circle cut, through the double, cut
twice. -/
def IsCutCircleValue (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ) {i j i' j' : C} (e : i ≅ i'ᘁ)
    (e' : j ≅ j'ᘁ) (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') (w : Z.obj Xd.surface) :
    Prop :=
  ∃ (Y : CircleCut X f r i j i' j' φ φ') (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface)
    (glue : _) (N : DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
    Y.IsHandleData θ e e' Xd Yd Pc glue ∧ IsGluingCobordism Pc glue N ∧
      IsCorrelator Z Yd y ∧ Z.map N y = w

/-- The vector `w` is a glued value of the fields `ψ`, `ψ'` on an interval cut, through the double,
cut twice. -/
def IsCutIntervalValue (f : ℝ × ℝ → X.carrier) (r : ℝ) {M N : Mod C A} {U U' : C} (e : U ≅ U'ᘁ)
    (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') (w : Z.obj Xd.surface) : Prop :=
  ∃ (Y : IntervalCut X f r M N U U' ψ ψ') (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface)
    (glue : _) (W : DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
    Y.IsHandleData θ e Xd Yd Pc glue ∧ IsGluingCobordism Pc glue W ∧
      IsCorrelator Z Yd y ∧ Z.map W y = w

variable {Xd} {r : ℝ} [IsAlgClosed k] (hθ : TensorCat.IsModular k θ)
  (hd : d ^ 2 = TensorCat.premodularDim k θ)
include hθ hd

/-- **The glued values on a circle cut** are those of the folded cylinders. -/
theorem isCircleValue_iff {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {w : Z.obj Xd.surface} :
    IsCircleValue Z Xd f r e e' φ φ' w ↔ IsCutCircleValue Z Xd f r e e' φ φ' w := by
  constructor
  · rintro ⟨Y, Yd, Pc, glue, N, y, hH, hN, hy, hw⟩
    obtain ⟨P, B, N', hP, hN', h⟩ := (isCircleGluingMap_iff Z hθ hd).1
      ((FRSGluing.isCircleGluingMap_iff_exists Z).2 ⟨Pc, glue, N, hH, hN, rfl⟩)
    exact ⟨Y, Yd, P, B, N', y, hP, hN', hy, h ▸ hw⟩
  · rintro ⟨Y, Yd, Pc, glue, N, y, hH, hN, hy, hw⟩
    obtain ⟨P, g, N', hP, hN', h⟩ := (FRSGluing.isCircleGluingMap_iff_exists Z).1
      ((isCircleGluingMap_iff Z hθ hd).2 ⟨Pc, glue, N, hH, hN, rfl⟩)
    exact ⟨Y, Yd, P, g, N', y, hP, hN', hy, h ▸ hw⟩

/-- **The glued values on an interval cut** are those of the folded cylinders. -/
theorem isIntervalValue_iff {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C} {e : U ≅ U'ᘁ}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'} {w : Z.obj Xd.surface} :
    IsIntervalValue Z Xd f r e ψ ψ' w ↔ IsCutIntervalValue Z Xd f r e ψ ψ' w := by
  constructor
  · rintro ⟨Y, Yd, Pc, glue, W, y, hH, hW, hy, hw⟩
    obtain ⟨P, B, W', hP, hW', h⟩ := (isIntervalGluingMap_iff Z hθ hd).1
      ((FRSGluing.isIntervalGluingMap_iff_exists Z).2 ⟨Pc, glue, W, hH, hW, rfl⟩)
    exact ⟨Y, Yd, P, B, W', y, hP, hW', hy, h ▸ hw⟩
  · rintro ⟨Y, Yd, Pc, glue, W, y, hH, hW, hy, hw⟩
    obtain ⟨P, g, W', hP, hW', h⟩ := (FRSGluing.isIntervalGluingMap_iff_exists Z).1
      ((isIntervalGluingMap_iff Z hθ hd).2 ⟨Pc, glue, W, hH, hW, rfl⟩)
    exact ⟨Y, Yd, P, g, W', y, hP, hW', hy, h ▸ hw⟩

end FurtherNotions.SurfaceGluing

end
