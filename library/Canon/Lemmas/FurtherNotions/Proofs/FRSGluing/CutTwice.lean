/-
The gluing cobordisms of twice cut doubles have the gluing maps as their values.
-/
import Canon.DefectTQFT.FRS.CutDoubles
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut
import Canon.Lemmas.FurtherNotions.FRSGluing.Composite
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BentBall
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion
import Canon.Lemmas.FurtherNotions.SurfaceGluing.FillingValue
import Canon.FurtherNotions.SurfaceGluing.OutwardBalls

/-!
# The value of the gluing cobordism

A surface that is cut twice, with a filling of the spheres, has a gluing cobordism.  In every theory
its value is the gluing map of the two cuts and the filling.  For the double of a world sheet that is
cut along a circle or an interval these are the gluing maps of the cut sheet.

## Main results

* `FurtherNotions.SurfaceGluing.exists_isGluingCobordism`: existence.
* `FurtherNotions.SurfaceGluing.map_of_isGluingCobordism`: the value.
* `FurtherNotions.SurfaceGluing.map_balls`: the value of the balls.
* `FurtherNotions.SurfaceGluing.isCircleGluingMap_iff`,
  `FurtherNotions.SurfaceGluing.isIntervalGluingMap_iff`: the gluing maps of a cut world sheet.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2)
open DefectTQFT.RoundSheets (spacePoint)
open FurtherTheory.FRSGluing (IsCircleGluingMap IsIntervalGluingMap)

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

/-- The round sphere meets the annulus `|z| < ε` in the points of height less than `ε`. -/
theorem spacePoint_mem_equatorialAnnulus {ε : ℝ} {u : S2} :
    spacePoint u ∈ equatorialAnnulus ε ↔ |FurtherTheory.FRSGluing.height u| < ε :=
  and_iff_right (RoundSheets.sqLength_spacePoint u)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

section Value

variable [RightRigidCategory C] {E S : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}
  {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S}

/-- **The gluing cobordism exists.** -/
theorem exists_isGluingCobordism (B : P.Filling k θ) : ∃ N, IsGluingCobordism P B N := by
  obtain ⟨L, I, F, G, M, N, hL, hI, hF, hG, hM, hN⟩ :=
    FRSGluing.exists_composite P.toTwiceCut B.balls
  exact ⟨N, M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩

/-- **The value of the gluing cobordism is the gluing map.** -/
theorem map_of_isGluingCobordism (Z : RTTheory k θ d) {B : P.Filling k θ}
    {N : DecoratedCobordism S E} (h : IsGluingCobordism P B N) :
    Z.map N = P.toTwiceCut.gluingMap Z B.balls := by
  obtain ⟨M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩ := h
  exact FRSGluing.map_composite Z P.toTwiceCut hL hI hF hG hM hN

/-- **The spheres have fillings**, for all pairings. -/
theorem exists_filling [Finite ι] (P : @CapPairs C _ _ _ E ι ε U U' S) (e : ∀ i, U i ≅ (U' i)ᘁ) :
    ∃ B : P.Filling k θ, B.pairing = e := by
  obtain ⟨B, hB⟩ := exists_isBallReading_of_isSpheres P.toTwiceCut.isSpheres
    fun i => copairing k θ (e i)
  exact ⟨⟨e, B, isOutwardArcBalls_iff.2 hB⟩, rfl⟩

/-- The pairings for the two circles over a circle of the sheet. -/
def circlePairing {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    ∀ n : Fin 2, ![i, j] n ≅ (![i', j'] n)ᘁ
  | 0 => e
  | 1 => e'

/-- The coupons of the arcs are the inverses of the pairings over the dimension. -/
theorem smul_inv_circlePairing {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    (fun n => (ribbonScalarDim k θ (![i, j] n))⁻¹ • (circlePairing e e' n).inv) =
      FurtherTheory.FRSGluing.circleCoupon (k := k) θ e e' := by
  funext n
  fin_cases n <;> rfl

end Value

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The morphism dual to a pairing is the coevaluation on the other side, followed by the inverse of
the pairing over the dimension. -/
theorem copairing_eq (hθ : IsRibbon θ) {U U' : C} (e : U ≅ U'ᘁ) : copairing k θ e =
    ModifiedTrace.twistedCoevaluation θ U' ≫ ((ribbonScalarDim k θ U)⁻¹ • e.inv) ▷ U' := by
  have h : ribbonScalarDim k θ U = ribbonScalarDim k θ U' := by
    rw [ribbonScalarDim_eq_of_iso k θ e]
    exact congrArg (endScalar k) (ribbonDim_rightDual hθ U')
  rw [copairing, h, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

variable [IsAlgClosed k] (Z : RTTheory k θ d) (hθ : IsModular k θ) (hd : d ^ 2 = premodularDim k θ)
include hθ hd

/-- **The value of the balls**: with the bands on one coupon they have the map of the balls with an
arc through the coupon. -/
theorem map_balls {E S : DecoratedSurface C} {ι : Type} [Finite ι] {ε : ℝ} {U U' : ι → C}
    {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} (B : P.Filling k θ)
    {p : ∀ i, U i ≅ (U' i)ᘁ} (hp : ∀ i, Supplements.fillingCoupon B i = copairing k θ (p i))
    {B' : DecoratedCobordism DecoratedSurface.empty P.spheres}
    (h : FurtherTheory.FRSGluing.IsOutwardArcBalls P.sphere U U'
      (fun i => (ribbonScalarDim k θ (U i))⁻¹ • (p i).inv) B') :
    Z.map B.balls = Z.map B' := by
  obtain ⟨hw, Ψ, hB⟩ := isOutwardArcBalls_iff.1 B.isOutwardArcBalls
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  refine map_eq_of_isOutwardArcBalls Z.isGraphTQFT.1 (M := M) (fun i => ?_) P.toTwiceCut.isSpheres
    hw hB h
  rw [show copairing k θ (B.pairing i) = _ from hp i, copairing_eq hθ.1.2]
  exact map_outwardBall Z hθ hd M _

/-- The gluing map of the two cuts, with a filling by balls with an arc through the coupon, is that
with the balls of the gluing cobordism. -/
theorem gluingMap_balls {E S : DecoratedSurface C} {ι : Type} [Finite ι] {ε : ℝ} {U U' : ι → C}
    {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} (B : P.Filling k θ)
    {p : ∀ i, U i ≅ (U' i)ᘁ} (hp : ∀ i, Supplements.fillingCoupon B i = copairing k θ (p i))
    {B' : DecoratedCobordism DecoratedSurface.empty P.spheres}
    (h : FurtherTheory.FRSGluing.IsOutwardArcBalls P.sphere U U'
      (fun i => (ribbonScalarDim k θ (U i))⁻¹ • (p i).inv) B') :
    P.toTwiceCut.gluingMap Z B.balls = P.toTwiceCut.gluingMap Z B' := by
  simp only [FurtherTheory.FRSGluing.TwiceCut.gluingMap, map_balls Z hθ hd B hp h]

variable {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ} {D : Double X}

/-- **The gluing maps for a circle are the values of the gluing cobordisms.** -/
theorem isCircleGluingMap_iff {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D' : Double Y.sheet}
    {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsCircleGluingMap Z Y e e' D D' g ↔
      ∃ (P : CapPairs D'.surface) (B : _) (N : DecoratedCobordism D'.surface D.surface),
        Y.IsHandleData θ e e' D D' P B ∧ IsGluingCobordism P B N ∧ g = Z.map N := by
  constructor
  · rintro ⟨F, H, T, B, h₁, h₂, h₃, hB, rfl⟩
    obtain ⟨B', hB'⟩ := exists_filling (k := k) (θ := θ) (.ofTwiceCut T) (circlePairing e e')
    obtain ⟨N, hN⟩ := exists_isGluingCobordism B'
    have hc := fun n => congrArg (copairing k θ) (congrFun hB' n)
    refine ⟨.ofTwiceCut T, B', N,
      ⟨fun u hu => h₁ u (spacePoint_mem_equatorialAnnulus.1 hu), h₂, h₃, hc 0, hc 1⟩, hN,
        ((map_of_isGluingCobordism Z hN).trans (gluingMap_balls Z hθ hd B' hc ?_)).symm⟩
    rw [smul_inv_circlePairing]
    exact hB
  · rintro ⟨P, B, N, ⟨h₁, h₂, h₃, h0, h1⟩, hN, rfl⟩
    obtain ⟨B', hB'⟩ := exists_isOutwardArcBalls_of_isSpheres P.toTwiceCut.isSpheres
      (FurtherTheory.FRSGluing.circleCoupon (k := k) θ e e')
    refine ⟨P.circle, P.spheres, P.toTwiceCut, B',
      fun u hu => h₁ u (spacePoint_mem_equatorialAnnulus.2 hu), h₂, h₃, hB',
      (map_of_isGluingCobordism Z hN).trans
        (gluingMap_balls Z hθ hd B (p := circlePairing e e') (Fin.forall_fin_two.2 ⟨h0, h1⟩) ?_)⟩
    rw [smul_inv_circlePairing]
    exact hB'

/-- **The gluing maps for an interval are the values of the gluing cobordisms.** -/
theorem isIntervalGluingMap_iff {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ} {D' : Double Y.sheet}
    {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsIntervalGluingMap Z Y e D D' g ↔
      ∃ (P : CapPairs D'.surface) (B : _) (W : DecoratedCobordism D'.surface D.surface),
        Y.IsHandleData θ e D D' P B ∧ IsGluingCobordism P B W ∧ g = Z.map W := by
  constructor
  · rintro ⟨F, H, T, B, h₁, h₂, h₃, hB, rfl⟩
    obtain ⟨B', hB'⟩ := exists_filling (k := k) (θ := θ) (.ofTwiceCut T) fun _ => e
    obtain ⟨W, hW⟩ := exists_isGluingCobordism B'
    have hc := fun n => congrArg (copairing k θ) (congrFun hB' n)
    exact ⟨.ofTwiceCut T, B', W,
      ⟨fun i u hu => h₁ i u (spacePoint_mem_equatorialAnnulus.1 hu), h₂, h₃, hc⟩, hW,
      ((map_of_isGluingCobordism Z hW).trans (gluingMap_balls Z hθ hd B' hc hB)).symm⟩
  · rintro ⟨P, B, W, ⟨h₁, h₂, h₃, hB⟩, hW, rfl⟩
    obtain ⟨B', hB'⟩ := exists_isOutwardArcBalls_of_isSpheres P.toTwiceCut.isSpheres
      fun _ => (ribbonScalarDim k θ U)⁻¹ • e.inv
    exact ⟨P.circle, P.spheres, P.toTwiceCut, B',
      fun i u hu => h₁ i u (spacePoint_mem_equatorialAnnulus.2 hu), h₂, h₃, hB',
      (map_of_isGluingCobordism Z hW).trans (gluingMap_balls Z hθ hd B hB hB')⟩

end FurtherNotions.SurfaceGluing

end
