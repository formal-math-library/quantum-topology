/-
The gluing maps of doubles are the values of the gluing cobordisms.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.HandlePieces
import Canon.Lemmas.FurtherNotions.FRSGluing.GluingMapExists
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BallAbsorptionExists
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.LensComparison
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.LensDataExists

/-!
# The gluing maps of doubles are the values of the gluing cobordisms

The gluing map for a cut interval or a cut circle comes from the double of the old world sheet, cut
twice, and from balls with arcs.  It is the linear map of every gluing cobordism of the caps over
the cut.

## Main results

* `FurtherNotions.FRSGluing.gluingMap_eq_map_of_isFoldedCobordism`: the case of a twice cut surface.
* `FurtherNotions.FRSGluing.isIntervalGluingMap_iff`: the case of an interval.
* `FurtherNotions.FRSGluing.isCircleGluingMap_iff`: the case of a circle.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open scoped Manifold

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section TwiceCut

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  (Z : RTTheory k θ d)
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C} {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}
  {glue : S.surface.carrier → E.surface.carrier} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}

/-- **The gluing map of a twice cut surface is the value of a gluing cobordism.** -/
theorem gluingMap_eq_map_of_isFoldedCobordism {N : DecoratedCobordism S E}
    {B : DecoratedCobordism DecoratedSurface.empty H} (hcaps : Matches T P σ)
    (hcoupon : ∀ i, Arrow.mk (P.coupon (σ i)) = Arrow.mk (coupon i))
    (hglue : ∀ x ∉ equators f, glue (T.rest x) = x) (hN : IsFoldedCobordism P glue N)
    (hL : S.lagrangian = N.toBordismB.pullLagrangian E.lagrangian)
    (hB : IsOutwardArcBalls T.sphere U U' coupon B) : T.gluingMap Z B = Z.map N := by
  refine gluingMap_eq_map Z fun A => ?_
  obtain ⟨X, R, hX, hR, ho⟩ := exists_isBallAbsorption T A B
  obtain ⟨X', hX'⟩ := A.exists_isGluing N
  obtain ⟨j, k, hj, Ψ, δ, Q, D, s, d, ρ, h⟩ :=
    exists_isLensData hcaps hcoupon hglue hN hX' hB
  obtain ⟨φ, hφ, hfig⟩ := exists_isBordismEquiv h hR ho hj
  refine ⟨X, X', hX, hX', φ, hφ, hfig, ?_⟩
  rw [hX.weight_eq, weight_eq_add hX' hL, hB.1, hN.1]

end TwiceCut

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  (Z : RTTheory k θ d) {ε : ℝ} {D : Double X}

/-- **The gluing map for an interval is the value of every gluing cobordism** of the caps over the
cut interval. -/
theorem isIntervalGluingMap_iff {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ} {D' : Double Y.sheet}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsIntervalGluingMap Z Y e D D' g ↔ g = Z.map W := by
  have key : ∀ {g}, IsIntervalGluingMap Z Y e D D' g → g = Z.map W := by
    rintro _ ⟨F, H, T, B, h1, h2, h3, hB, rfl⟩
    obtain ⟨hn, hc, hk, -, hg⟩ := (IsIntervalPieces.isFoldedData_iff (K := T.pieces)
      ⟨h1, h2, h3⟩).1 hH
    exact gluingMap_eq_map_of_isFoldedCobordism Z (σ := (Equiv.ofUnique Unit (Fin 1)).trans
      (finCongr hn.symm)) (fun _ => hc) (fun _ => hk) hg hW
      (lagrangian_eq_of_isFoldedData_interval hH hW) hB
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := exists_isIntervalGluingMap Z hH hW
  exact key hg ▸ hg

/-- **The gluing map for a circle is the value of every gluing cobordism** of the caps over the cut
circle. -/
theorem isCircleGluingMap_iff {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D' : Double Y.sheet} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e e' D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsCircleGluingMap Z Y e e' D D' g ↔ g = Z.map W := by
  have key : ∀ {g}, IsCircleGluingMap Z Y e e' D D' g → g = Z.map W := by
    rintro _ ⟨F, H, T, B, h1, h2, h3, hB, rfl⟩
    obtain ⟨hn, hc, hk, -, hg⟩ := (IsCirclePieces.isFoldedData_iff (K := T.pieces)
      ⟨h1, h2, h3⟩).1 hH
    exact gluingMap_eq_map_of_isFoldedCobordism Z (σ := finCongr hn.symm) hc hk hg hW
      (lagrangian_eq_of_isFoldedData_circle hH hW) hB
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := exists_isCircleGluingMap Z hH hW
  exact key hg ▸ hg

end FurtherNotions.FRSGluing

end
