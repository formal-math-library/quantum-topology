/-
Vertical ribbons in the cube and the images that are vertical ribbons.
-/
import Canon.Lemmas.RibbonGraph.ZigzagTwistFigure

/-!
# Vertical ribbons

## Main definitions

* `FurtherNotions.KirbyCable.lineFigure`: a piece of a vertical ribbon.

## Main results

* `FurtherNotions.KirbyCable.curveFigureOn_map_eq_lineFigure`: a map that carries a curve to a vertical
  line.
-/

open CategoryTheory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyCable

variable {C : Type u} [Category.{v} C]

/-- The piece over the heights in `J` of a vertical ribbon in the cube at the place `y`. -/
def lineFigure (y : ℝ) (X : C) (b : Bool) (J : Set ℝ) : Figure C :=
  curveFigureOn J (fun z => ((1 / 2 : ℝ), y, z)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (outward b) X

/-- A vertical ribbon over the union of two sets of heights is the union of the two pieces. -/
theorem lineFigure_union (y : ℝ) (X : C) (b : Bool) (J K : Set ℝ) :
    lineFigure y X b (J ∪ K) = lineFigure y X b J ⊔ lineFigure y X b K :=
  curveFigureOn_union _ _ _ _ _ _

/-- A map of space keeps the depth of every point. -/
def KeepsDepth (μ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ d q, μ (d, q) = (d, (μ (0, q)).2)

/-- The composite of two maps that keep the depth keeps the depth. -/
theorem KeepsDepth.comp {μ ν : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hμ : KeepsDepth μ) (hν : KeepsDepth ν) :
    KeepsDepth (μ ∘ ν) := fun d q => by
  show μ (ν (d, q)) = (d, (μ (ν (0, q))).2)
  rw [hν d q, hν 0 q, hμ d, hμ 0]

/-- The depth is a direction that such a map keeps. -/
theorem KeepsDepth.fderiv_eq {μ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : KeepsDepth μ)
    (hμ : Differentiable ℝ μ) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ μ q (1, 0, 0) = (1, 0, 0) := by
  have h1 : HasDerivAt (fun d : ℝ => μ (d, q.2)) (fderiv ℝ μ q (1, 0, 0)) q.1 :=
    (hμ q).hasFDerivAt.comp_hasDerivAt (f := fun d => (d, q.2)) q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  refine h1.unique ?_
  rw [funext fun d => h d q.2]
  exact (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 _)

/-- **A curve that a map carries to a vertical line**, upwards or downwards. -/
theorem curveFigureOn_map_eq_lineFigure {μ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hμ : Differentiable ℝ μ)
    (hd : KeepsDepth μ) {Γ : ℝ → ℝ × ℝ × ℝ} (hΓ : Differentiable ℝ Γ) {a b p : ℝ} (hab : a < b)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {e : Bool} (hpos : ∀ r, 0 < outward e * deriv ρ r)
    (h : ∀ r ∈ Icc a b, μ (Γ r) = (1 / 2, p, ρ r)) (d : Bool) (X : C) :
    (curveFigureOn (Icc a b) Γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X).map μ =
      lineFigure p X (e == d) (ρ '' Icc a b) := by
  rw [curveFigureOn_map hμ hΓ, funext fun s => hd.fderiv_eq hμ (Γ s),
    curveFigureOn_vertical_image hab (hμ.comp hΓ) (ρ := ρ) (fun r _ => (hρ r).hasDerivAt)
      (ε := outward e) (by cases e <;> norm_num [outward]) (fun r _ => hpos r) h
      (f := fun _ => (1, 0, 0)) (lam := fun _ => 1) (fun _ _ => one_pos)
      (fun _ _ => (one_smul ℝ _).symm), lineFigure]
  congr 1
  cases e <;> cases d <;> norm_num [outward]

end FurtherNotions.KirbyCable

end
