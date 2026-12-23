/-
Coordinates of balls with outward arcs.
-/
import Canon.DefectTQFT.FRS.GluingMap

/-!
# Coordinates of balls with outward arcs

The clauses of `IsOutwardArcBalls` for given coordinates and a given width of the coupons.

## Main definitions

* `FurtherTheory.FRSGluing.IsArcReading sphere U U' coupon B Ψ δ`: in the coordinates `Ψ` the
  filling `B` is the round balls with their arcs.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type}

/-- The clauses of `IsOutwardArcBalls` for the coordinates `Ψ` and coupons of width `δ`. -/
structure IsArcReading (sphere : ι → S2 → H.surface.carrier) (U U' : ι → C)
    (coupon : ∀ i, (U' i)ᘁ ⟶ U i) (B : DecoratedCobordism DecoratedSurface.empty H)
    (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) (δ : ℝ) : Prop where
  isOpen : ∀ i, IsOpen {x | (Ψ x).1 = i}
  injective : Function.Injective Ψ
  range_eq : range Ψ = univ ×ˢ roundBall
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2)
  preserves : B.toBordismB.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2)
  outEnd : ∀ i u, Ψ (B.toBordismB.outEnd (sphere i u)) = (i, spacePoint u)
  figure_fst : B.graph.figure.1 =
    {z | ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
      ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = (if b then U' i else U i) ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
          ((0 : ℝ), (0 : ℝ), a * side b) ∧
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)}
  width : δ ∈ Ioo (0 : ℝ) 1
  figure_snd : B.graph.figure.2 =
    {w | ∃ i, w.2 = Arrow.mk (coupon i) ∧ IsSameCoupon
      (fun q : unitSquare =>
        (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))))
      (Ψ ∘ w.1)}

/-- Balls with outward arcs have such coordinates. -/
theorem isOutwardArcBalls_iff {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
    {coupon : ∀ i, (U' i)ᘁ ⟶ U i} {B : DecoratedCobordism DecoratedSurface.empty H} :
    IsOutwardArcBalls sphere U U' coupon B ↔
      B.weight = 0 ∧ ∃ Ψ δ, IsArcReading sphere U U' coupon B Ψ δ :=
  ⟨fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, δ, h8, h9⟩ =>
      ⟨h0, Ψ, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h0, Ψ, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, δ, h8, h9⟩⟩

end FurtherTheory.FRSGluing

end
