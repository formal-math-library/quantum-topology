/-
Framed Heegaard diagrams of the open book with trivial monodromy.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Kuperberg.Presentation
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlabChart
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryBook

/-!
# The diagram of the open book with trivial monodromy

The open book with the page with `n` holes and trivial monodromy has a framed Heegaard diagram
whose surface consists of the pages `0` and `1 / 2`.  The lower circles run over the page `0` along
the vertical lines above the slots, the upper ones along the vertical lines below the slots, and the
framing is constant over the part of the page in which monodromies move points.  This is what is
needed to change the monodromy.

## Main definitions

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram n`: such diagrams.
-/

open Set Filter Topology Kuperberg
open scoped Manifold ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The part of the page with `n` holes in which monodromies move points: the closed box about the
slots without the open discs of radius `1 / 15` about them. -/
def movedPart (n : ℕ) : Set ℂ :=
  {p | -1 ≤ p.re ∧ p.re ≤ n - 1 / 2 ∧ |p.im| ≤ 1 ∧ ∀ k : Fin n, 1 / 15 ≤ ‖p - k.val‖}

/-- The closed curve `c` passes the part `K` of the slab in the chart `κ` once, downwards on the
vertical line `re p = x`, from above the height `a` to below the height `b`. -/
def PassesDown {X : Type*} (κ : EuclideanSpace ℝ (Fin 3) → X) (Q K : Set ℂ) (δ : ℝ)
    (c : Circle → X) (x a b : ℝ) : Prop :=
  ∃ (t₀ t₁ : ℝ) (y : ℝ → ℝ), 0 < t₀ ∧ t₀ < t₁ ∧ t₁ < 2 * π ∧ ContDiff ℝ ∞ y ∧ a < y t₀ ∧ y t₁ < b ∧
    (∀ t ∈ Icc t₀ t₁, deriv y t < 0 ∧ (x + y t * I : ℂ) ∈ Q ∧
      c (Circle.exp t) = κ (spaceCoord.symm (x + y t * I, 0))) ∧
    ∀ t ∈ Icc 0 (2 * π) \ Icc t₀ t₁, c (Circle.exp t) ∉ κ '' slabBox K δ

/-- **A framed Heegaard diagram of the open book with trivial monodromy**, whose page has `n`
holes. -/
structure TrivialBookDiagram (n : ℕ) where
  /-- The manifold. -/
  space : BordismB.ClosedOrientedManifold 3
  /-- The function whose zero set is the Heegaard surface. -/
  level : space.carrier → ℝ
  /-- The framing. -/
  frame : (y : space.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) y
  /-- The lower circles. -/
  lower : Fin n → Circle → space.carrier
  /-- The upper circles. -/
  upper : Fin n → Circle → space.carrier
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ level
  isFraming : Manifold.IsFraming space.orientation frame
  isHeegaardDiagram : Manifold3.IsHeegaardDiagram n {y | level y ≤ 0} {y | 0 ≤ level y} lower upper
  regular : ∀ y, level y = 0 → ∃ i, frameGradient frame level y i ≠ 0
  disjoint : ∀ i j z w, lower i z ≠ upper j w
  /-- The chart of the slab about the page `0`. -/
  slabChart : EuclideanSpace ℝ (Fin 3) → space.carrier
  /-- The region of the page which the chart shows. -/
  region : Set ℂ
  /-- The height of the slab. -/
  height : ℝ
  height_pos : 0 < height
  movedPart_subset : movedPart n ⊆ region
  isSlabChart : IsSlabChart space level region height slabChart
  /-- The direction of the first vector of the framing in the slab. -/
  direction : ℝ → ℂ
  /-- The length of the third vector of the framing in the slab. -/
  length : ℝ → ℝ
  continuous_direction : Continuous direction
  continuous_length : Continuous length
  direction_ne_zero : ∀ t, direction t ≠ 0
  length_pos : ∀ t, |t| < height → 0 < length t
  frame_slabChart : ∀ x ∈ slabBox (movedPart n) height, ∀ v, frame (slabChart x) v =
    mfderiv (𝓡 3) (𝓡 3) slabChart x
      (spaceCoord.symm (direction (x 2) * (spaceCoord v).1, length (x 2) * v 2))
  lower_passesDown : ∀ i, PassesDown slabChart region (movedPart n) height (lower i) i.val 1
    (1 / 15)
  upper_passesDown : ∀ j, PassesDown slabChart region (movedPart n) height (upper j) j.val
    (-(1 / 15)) (-1)
  lower_rotation : ∀ i, ∃ ϑ ψ ψ₀, IsCircleRotation frame level (lower i) (-1) ϑ ψ (1 / 2) ψ₀
  upper_rotation : ∀ j, ∃ ϑ ψ ψ₀, IsCircleRotation frame level (upper j) 1 ϑ ψ (1 / 2) ψ₀
  lower_baseChart : ∀ i, ∃ χ, IsBaseChart space.orientation frame level χ ∧ χ 0 = lower i 1 ∧
    ∀ v, χ v ∉ slabChart '' slabBox (movedPart n) height
  upper_baseChart : ∀ j, ∃ χ, IsBaseChart space.orientation frame level χ ∧ χ 0 = upper j 1 ∧
    ∀ v, χ v ∉ slabChart '' slabBox (movedPart n) height
  /-- The chart about the singularity of index two. -/
  chart : EuclideanSpace ℝ (Fin 3) → space.carrier
  isIndexTwoChart : IsIndexTwoChart space.orientation frame level chart
  chart_notMem : ∀ v, chart v ∉ slabChart '' slabBox (movedPart n) height
  exists_pair : ∃ χu χl : EuclideanSpace ℝ (Fin 3) → space.carrier,
    IsZeroChart space.orientation frame level χu 1 ∧
    IsZeroChart space.orientation frame level χl 1 ∧
    0 < frameGradient frame level (χu 0) 0 ∧ frameGradient frame level (χl 0) 0 < 0 ∧
    chart '' unitDisc ∩ {p | IsCombingZero frame level p} = {χu 0, χl 0} ∧
    ∀ v, χu v ∉ slabChart '' slabBox (movedPart n) height ∧
      χl v ∉ slabChart '' slabBox (movedPart n) height
  chart_ne : ∀ v, ‖v‖ ≤ 1 → ∀ i z, chart v ≠ lower i z ∧ chart v ≠ upper i z
  combing_zero : ∀ y, level y = 0 → IsCombingZero frame level y →
    (∃ i, y = lower i 1) ∨ (∃ j, y = upper j 1) ∨ y ∈ chart '' unitDisc
  frame_chart : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ frame (chart v) (EuclideanSpace.single 0 1) =
    c • mfderiv (𝓡 3) (𝓡 3) chart v (IsPresentedFraming.modelCombing v)
  upper_fan : ∃ Θ, IsPresentedFraming.IsFan frame {y | 0 ≤ level y} {y | level y ≤ 0} upper 1
    (fun q => chart (!₂[0, 1 / 2, 0] + q)) Θ
  lower_fan : ∃ Θ, IsPresentedFraming.IsFan frame {y | level y ≤ 0} {y | 0 ≤ level y} lower
    (-1) (fun q => chart (!₂[0, -(1 / 2), 0] + q)) Θ
  /-- The map of the open book. -/
  book : ℂ × ℝ → space.carrier
  isBookMap : IsBookMap n id book
  book_zero : ∀ p ∈ movedPart n, book (p, 0) = slabChart (spaceCoord.symm (p, 0))
  level_book_neg : ∀ p ∈ pageInterior n, ∀ t ∈ Ioo (0 : ℝ) (1 / 2), level (book (p, t)) < 0
  level_book_pos : ∀ p ∈ pageInterior n, ∀ t ∈ Ioo (1 / 2 : ℝ) 1, 0 < level (book (p, t))
  level_book_eq_zero : ∀ p ∈ page n, ∀ t ∈ Icc (0 : ℝ) 1, (t = 0 ∨ t = 1 / 2 ∨ p ∉ pageInterior n) →
    level (book (p, t)) = 0
  exists_preservesAt_book : ∃ y, (slab y).1 ∈ pageInterior n ∧ (slab y).1 ∉ box n ∧
    (slab y).2 ∈ Ioo (0 : ℝ) (1 / 2) ∧
    ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => book (slab z)) z ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-space.orientation) (fun z => book (slab z)) z

end FurtherProofs.KuperbergHennings
