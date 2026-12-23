/-
The vocabulary of the valuation of balls in space by horizontal cuts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Push

/-!
# Valuing balls by horizontal cuts

The height on `ℂ × ℝ` is the second coordinate. A ball is star-like if, seen from a level which
meets its boundary in one circle, all horizontal tangencies face away; a star-like ball has the
marking carried from a round ball through star-like balls. A ball whose boundary is vertical near
finitely many levels is cut along a circle with an empty disc into two balls closed off by
standard caps, one of which, the pocket, does not hold the neck; its marking is that of the other
ball pushed across the pocket. A ball is valued at levels where every sheet of its boundary
between the levels has tangencies of one sign only, by moving it through such balls to a
vertical one.

## Main definitions

* `HandleCalculus.Gamma4.IsTangency`: horizontal tangencies with their signs.
* `HandleCalculus.Gamma4.IsStar`, `HandleCalculus.Gamma4.IsStarValue`: star-like balls.
* `HandleCalculus.Gamma4.IsValid`, `HandleCalculus.Gamma4.IsAdmissible`,
  `HandleCalculus.Gamma4.IsStraight`: conditions on levels.
* `HandleCalculus.Gamma4.Cut`, `HandleCalculus.Gamma4.IsPush`: cutting and pushing.
* `HandleCalculus.Gamma4.IsValue`, `HandleCalculus.Gamma4.IsValueOn`: the valuation.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm cylinder capAbove capBelow capProfile cutBox)

/-! ## Tangencies -/

/-- The square norm minus one in the coordinates of a marking: negative inside, zero on the
boundary. -/
def ballFun (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) : ℝ :=
  sqNorm (φ.symm p) - 1

/-- The boundary of `B` is horizontal at `x`, with the inside of `B` below for positive `τ` and
above for negative `τ`. -/
def IsTangency (B : Set (ℂ × ℝ)) (x : ℂ × ℝ) (τ : ℝ) : Prop :=
  ∃ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), φ '' unitBall = B ∧ ballFun φ x = 0 ∧
    (∀ a : ℂ, fderiv ℝ (ballFun φ) x (a, 0) = 0) ∧ 0 < τ * fderiv ℝ (ballFun φ) x (0, 1)

/-- No point of the boundary at height `z` is horizontal. -/
def IsRegularLevel (B : Set (ℂ × ℝ)) (z : ℝ) : Prop :=
  ∀ x τ, IsTangency B x τ → x.2 ≠ z

/-! ## Star-like balls -/

/-- The boundary meets some level in one circle and all its tangencies face away from that
level. -/
def IsStar (B : Set (ℂ × ℝ)) : Prop :=
  IsBall B ∧ ∃ z₀ : ℝ, IsConnected (frontier B ∩ Prod.snd ⁻¹' {z₀}) ∧
    ∀ x τ, IsTangency B x τ → 0 < (x.2 - z₀) * τ

/-- The marking of a star-like ball carried from a round ball through star-like balls. -/
def IsStarValue (B : Set (ℂ × ℝ)) (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsStar (Φ t '' unitBall)) ∧
    (∃ (c : ℂ × ℝ) (r : ℝ), 0 < r ∧ ∀ p, Φ 0 p = c + r • p) ∧
    φ '' unitBall = B ∧ MarkingEquiv (Φ 1) φ

/-! ## Levels -/

/-- The sheet through `x` of the boundary cut along the levels. -/
def sheet (A : Finset ℝ) (B : Set (ℂ × ℝ)) (x : ℂ × ℝ) : Set (ℂ × ℝ) :=
  connectedComponentIn (frontier B ∩ {p | p.2 ∉ A}) x

/-- All tangencies on the sheet through `x` have one sign. -/
def IsOneSigned (A : Finset ℝ) (B : Set (ℂ × ℝ)) (x : ℂ × ℝ) : Prop :=
  ∃ σ : ℝ, ∀ y ∈ sheet A B x, ∀ τ, IsTangency B y τ → 0 < σ * τ

/-- The sheet through `x` is closed off on one side of a level which it meets in one circle, and
its tangencies are consistently turned towards or away from that level. -/
def IsLidded (A : Finset ℝ) (B : Set (ℂ × ℝ)) (x : ℂ × ℝ) : Prop :=
  ∃ z₀ ε : ℝ, IsConnected (sheet A B x ∩ Prod.snd ⁻¹' {z₀}) ∧
    (∀ y ∈ sheet A B x, ∀ τ, IsTangency B y τ → 0 < ε * (y.2 - z₀) * τ) ∧
    ((∀ p ∈ closure (sheet A B x), p.2 ∈ A → z₀ < p.2) ∨
      ∀ p ∈ closure (sheet A B x), p.2 ∈ A → p.2 < z₀)

/-- The levels are regular and every sheet between them has tangencies of one sign. -/
def IsValid (A : Finset ℝ) (B : Set (ℂ × ℝ)) : Prop :=
  (∀ a ∈ A, IsRegularLevel B a) ∧ ∀ x ∈ frontier B, x.2 ∉ A → IsOneSigned A B x

/-- The levels are regular and every sheet between them has one sign or is lidded, as happens
after cuts. -/
def IsAdmissible (A : Finset ℝ) (B : Set (ℂ × ℝ)) : Prop :=
  (∀ a ∈ A, IsRegularLevel B a) ∧
    ∀ x ∈ frontier B, x.2 ∉ A → IsOneSigned A B x ∨ IsLidded A B x

/-- The boundary is vertical near every level. -/
def IsStraight (A : Finset ℝ) (B : Set (ℂ × ℝ)) : Prop :=
  ∃ w > 0, ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
    ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B)

/-! ## Cuts and pushes -/

/-- A chart of space which keeps the levels: a chart of the plane and an affine change of the
height, together preserving the orientation. -/
structure Cut where
  /-- The chart of the plane in which the circle is the unit circle. -/
  chart : ℂ ≃ₘ[ℝ] ℂ
  /-- The height of the circle. -/
  height : ℝ
  /-- The unit of height; negative if the pocket is above. -/
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  positive : ∀ x, 0 < LinearMap.det ((fderiv ℝ chart x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * scale

/-- The chart of space of a cut. -/
def Cut.map (c : Cut) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := fun p => (c.chart p.1, c.height + c.scale * p.2)
      invFun := fun p => (c.chart.symm p.1, (p.2 - c.height) / c.scale)
      left_inv := fun p => by simp [c.scale_ne_zero]
      right_inv := fun p => by simp [mul_div_cancel₀ _ c.scale_ne_zero] }
  contMDiff_toFun := ((c.chart.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
  contMDiff_invFun := ((c.chart.symm.contDiff.comp contDiff_fst).prodMk
    ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff

/-- The chart of space of a cut at a point. -/
@[simp] theorem Cut.map_apply (c : Cut) (p : ℂ × ℝ) :
    c.map p = (c.chart p.1, c.height + c.scale * p.2) := rfl

/-- Cutting `B` along the circle gives the pocket `B₁`, which does not hold the neck, and the
other ball `B₂`, both closed off by standard caps. -/
def Cut.Splits (c : Cut) (B B₁ B₂ : Set (ℂ × ℝ)) : Prop :=
  IsBall B ∧ IsBall B₁ ∧ IsBall B₂ ∧ c.map 0 ∉ B₁ ∧
    ∃ κ > 0, ∃ P Q : Set (ℂ × ℝ), IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧
      P ∩ cutBox κ = cylinder (Icc 2 5) ∧ Q ∩ cutBox κ = cylinder (Icc (-5) (-2)) ∧
      c.map ⁻¹' frontier B = P ∪ cylinder (Icc (-2) 2) ∪ Q ∧
      c.map ⁻¹' frontier B₁ = Q ∪ capAbove (-2) ∧
      c.map ⁻¹' frontier B₂ = P ∪ capBelow 2

/-- A cut at one of the levels, so thin that its box misses those of cuts at other levels. -/
def Cut.IsAt (c : Cut) (A : Finset ℝ) : Prop :=
  c.height ∈ A ∧ ∀ a ∈ A, a ≠ c.height → 10 * |c.scale| < |a - c.height|

/-- The ball enclosed by the puck between the two caps at heights `-3` and `-2`. -/
def puckBall : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc (-4) (-1) ∧ ‖p.1‖ ^ 2 ≤ capProfile (-3 - p.2) * capProfile (p.2 + 2)}

/-- A standard map of the unit ball onto the puck: affine in the height, radial in the plane. -/
def IsPuck (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  (∀ p, (G p).2 = -5 / 2 + 3 / 2 * p.2) ∧ (∀ p, ∃ r : ℝ, 0 < r ∧ (G p).1 = r • p.1) ∧
    G '' unitBall = puckBall

/-- The region in which a model push acts. -/
def pushRegion : Set (ℂ × ℝ) := ball 0 (3 / 2) ×ˢ Ioo (-9 / 2) (5 / 2)

/-- A model push: vertical, supported in the region, and lowering the cap below height `2` by
`5`, across the neck and the puck. -/
def IsPushModel (χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  (∀ p, (χ p).1 = p.1) ∧ (∀ x : ℂ, StrictMono fun z : ℝ => (χ (x, z)).2) ∧
    (∀ p ∉ pushRegion, χ p = p) ∧
    ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → p.2 ∈ Icc (1 : ℝ) 2 → χ p = (p.1, p.2 - 5)

/-- `R` is a push of the ball `B₂` across the pocket marked by `φ₁`: a model push read in a
chart which is that of the cut near the neck, carries the puck to the pocket in the class of
`φ₁`, and sees nothing of the boundary of `B₂` but its cap and the wall above it. -/
def IsPush (c : Cut) (B₂ : Set (ℂ × ℝ)) (φ₁ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ Ψ χ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPushModel χ ∧ IsPuck G ∧
    (∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) (5 / 2)), Ψ p = c.map p) ∧
    MarkingEquiv (G.trans Ψ) φ₁ ∧
    Ψ ⁻¹' frontier B₂ ∩ pushRegion = (capBelow 2 ∪ cylinder (Ici 2)) ∩ pushRegion ∧
    R = (Ψ.symm.trans χ).trans Ψ

/-! ## The valuation -/

/-- The marking of a straight ball given by cutting at the levels down to star-like balls, and
pushing. -/
inductive IsValue (A : Finset ℝ) :
    Set (ℂ × ℝ) → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) → Prop
  | star {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsStarValue B φ)
      (hA : ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a})) : IsValue A B φ
  | push {B B₁ B₂ : Set (ℂ × ℝ)} {φ φ₁ φ₂ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (c : Cut) (hc : c.IsAt A)
      (hs : c.Splits B B₁ B₂) (h₁ : IsValue A B₁ φ₁) (h₂ : IsValue A B₂ φ₂)
      (hR : IsPush c B₂ φ₁ R) (hφ : φ '' unitBall = B) (h : MarkingEquiv (φ₂.trans R) φ) :
      IsValue A B φ

/-- The marking of a ball at valid levels: that of a straight ball to which it moves through balls
with the same valid levels, carried back. -/
def IsValueOn (A : Finset ℝ) (B : Set (ℂ × ℝ)) (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsValid A (Φ t '' unitBall)) ∧
    IsStraight A (Φ 1 '' unitBall) ∧ IsValue A (Φ 1 '' unitBall) (Φ 1) ∧
    φ '' unitBall = B ∧ MarkingEquiv (Φ 0) φ

end HandleCalculus.Gamma4

end
