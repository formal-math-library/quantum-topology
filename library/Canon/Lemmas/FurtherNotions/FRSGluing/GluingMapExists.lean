/-
The gluing maps of doubles exist.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePiecesExist
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Circle
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Interval
import Canon.Lemmas.FurtherTheory.FRSGluing.OutwardArcBalls
import Canon.Lemmas.FurtherNotions.FRSGluing.DoubleMarks
import Canon.Lemmas.FurtherNotions.FRSGluing.TwiceCutExists

/-!
# The gluing maps of doubles exist

If the caps over a cut interval or a cut circle are joined by a gluing cobordism, the double of the
old world sheet is cut twice into that of the cut sheet and some spheres, and there is a gluing map.

## Main results

* `FurtherNotions.FRSGluing.exists_isIntervalGluingMap`: the gluing map for an interval.
* `FurtherNotions.FRSGluing.exists_isCircleGluingMap`: the gluing map for a circle.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR TensorCat Manifold Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.CapModel DefectTQFT.FRS.HalfAngle
open DefectTQFT.MappingCylinder DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open CGP (planeEuclid)
open DefectTQFT.RoundSheets (ofSpace_spacePoint spacePoint sqLength_spacePoint)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section GluingMap

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  (Z : RTTheory k θ d) {ε : ℝ} {D : Double X}

/-- **The gluing map for an interval exists.** -/
theorem exists_isIntervalGluingMap {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ} {D' : Double Y.sheet}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) : ∃ g, IsIntervalGluingMap Z Y e D D' g := by
  obtain ⟨F, K, hK⟩ := exists_isIntervalPieces Y D D'
  obtain ⟨H, sphere, B, hs, hB⟩ := exists_isOutwardArcBalls (ι := Unit) (fun _ => U) (fun _ => U')
    fun _ => (ribbonScalarDim k θ U)⁻¹ • e.inv
  obtain ⟨T, hr, hc, rfl⟩ := exists_twiceCut (E := D.surface) K (hK.isMarked hH hW) hs
    fun _ hy _ hx => hK.mem_lagrangian hy hx
  exact ⟨_, F, H, T, B, hK.collar, hc ▸ hK.cap, hr ▸ hK.rest, hB, rfl⟩

/-- **The gluing map for a circle exists.** -/
theorem exists_isCircleGluingMap {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D' : Double Y.sheet} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e e' D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) : ∃ g, IsCircleGluingMap Z Y e e' D D' g := by
  obtain ⟨F, K, hK⟩ := exists_isCirclePieces Y D D'
  obtain ⟨H, sphere, B, hs, hB⟩ := exists_isOutwardArcBalls ![i, j] ![i', j']
    (circleCoupon (k := k) θ e e')
  obtain ⟨T, hr, hc, rfl⟩ := exists_twiceCut (E := D.surface) K (hK.isMarked hH hW) hs
    fun _ hy _ hx => hK.mem_lagrangian hy hx
  exact ⟨_, F, H, T, B, hK.collar, hc ▸ hK.cap, hr ▸ hK.rest, hB, rfl⟩

end GluingMap

end FurtherNotions.FRSGluing

end
