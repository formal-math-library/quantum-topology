/-
A coned surface with another one glued in at a cone point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Surface

/-!
# Gluing at a cone point

A surface that is a product above height `0` is put into the cap of a cone point of another surface
by a similarity below height `1/4`; above height `3/4` the map carries vertical lines to rays from
the cone point, and keeps their slopes, so that the product becomes the cone.

## Main definitions

* `Lasagna.GlTwo.glueMap`: the map.
* `Lasagna.GlTwo.IsGlued`: the relation of the three surfaces.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The spreading of the horizontal coordinate: `1` below `1/4`, `(1 + δ t) / δ` above `3/4`. -/
def glueSpread (δ t : ℝ) : ℝ :=
  1 + Real.smoothTransition (2 * t - 1 / 2) * ((1 + δ * t) / δ - 1)

/-- The point that the point `z` of the inner surface has in the cap at `c` of size `b`. -/
def glueMap (c : R3 × ℝ) (b δ : ℝ) (z : R3 × ℝ) : R3 × ℝ :=
  (c.1 + (b * δ * glueSpread δ z.2) • z.1, c.2 + b * (1 + δ * z.2))

theorem glueSpread_of_le {δ t : ℝ} (ht : t ≤ 1 / 4) : glueSpread δ t = 1 := by
  rw [glueSpread, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 / 2 ≤ 0 by linarith)]
  ring

theorem glueSpread_of_ge {δ t : ℝ} (ht : 3 / 4 ≤ t) : glueSpread δ t = (1 + δ * t) / δ := by
  rw [glueSpread, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 / 2 by linarith)]
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type}

/-- The surface `X` is `Y` with `Z` glued in at the cone point `none`, with sizes `b` and `δ`. -/
structure IsGlued (X : ConedSurface P (ι₁ ⊕ ι₂)) (Y : ConedSurface P (Option ι₂))
    (Z : ConedSurface P ι₁) (b δ : P → ℝ) : Prop where
  /-- The size moves smoothly. -/
  size_contDiff : ContDiff ℝ ∞ b
  /-- So does the ratio. -/
  ratio_contDiff : ContDiff ℝ ∞ δ
  /-- The size is positive. -/
  size_pos : ∀ p, 0 < b p
  /-- The ratio is positive and at most `1`. -/
  ratio_pos : ∀ p, 0 < δ p ∧ δ p ≤ 1
  /-- The inner surface is a product above height `0`. -/
  product : ∀ p x s t, 0 ≤ s → 0 ≤ t →
    (((p, s), x) ∈ Z.carrier ↔ ((p, t), x) ∈ Z.carrier)
  /-- Its cone points are below height `0`. -/
  centre_neg : ∀ p j, (Z.centre j p).2 + Z.eta p < 0
  /-- It lives where the heights in the cap are positive. -/
  above : ∀ q ∈ Z.carrier, 0 < 1 + δ q.1.1 * q.1.2
  /-- The part up to height `1` is in the cap, deep inside the ball. -/
  inner : ∀ q ∈ Z.carrier, q.1.2 ≤ 1 →
    dist (glueMap (Y.centre none q.1.1) (b q.1.1) (δ q.1.1) (q.2, q.1.2)) (Y.centre none q.1.1) <
      Y.eta q.1.1 / 2
  /-- So are the inner cone points. -/
  centre_near : ∀ p j,
    dist (glueMap (Y.centre none p) (b p) (δ p) (Z.centre j p)) (Y.centre none p) < Y.eta p / 2
  /-- The upper part of the glued piece is in the cap. -/
  size_lt : ∀ p, b p * (1 + δ p) < Y.capOf p
  /-- The inner cone points move along. -/
  centre_inl : ∀ j p, X.centre (.inl j) p = glueMap (Y.centre none p) (b p) (δ p) (Z.centre j p)
  /-- The outer cone points stay. -/
  centre_inr : ∀ i p, X.centre (.inr i) p = Y.centre (some i) p
  /-- In the ball the surface is the image of the inner one. -/
  mem_inner : ∀ p z, dist z (Y.centre none p) < Y.eta p →
    (timePoint p z ∈ X.carrier ↔ ∃ w, timePoint p w ∈ Z.carrier ∧
      glueMap (Y.centre none p) (b p) (δ p) w = z)
  /-- Off the half ball it is the outer surface. -/
  mem_outer : ∀ p z, Y.eta p / 2 ≤ dist z (Y.centre none p) →
    (timePoint p z ∈ X.carrier ↔ timePoint p z ∈ Y.carrier)
  /-- The co-orientation in the ball is that of the inner surface. -/
  compatible_inner : ∀ U g V h, X.IsEquation U g → Z.IsEquation V h → ∀ q ∈ Z.carrier, q ∈ V →
    timePoint q.1.1 (glueMap (Y.centre none q.1.1) (b q.1.1) (δ q.1.1) (q.2, q.1.2)) ∈ U →
    dist (glueMap (Y.centre none q.1.1) (b q.1.1) (δ q.1.1) (q.2, q.1.2))
      (Y.centre none q.1.1) < Y.eta q.1.1 →
    ∀ u v : R3 × ℝ, fderiv ℝ h q ((0, u.2), u.1) = (1, 0) →
      fderiv ℝ h q ((0, v.2), v.1) = (0, 1) →
      0 < pairDet
        (fderiv ℝ (fun w : R3 × ℝ => g (timePoint q.1.1
          (glueMap (Y.centre none q.1.1) (b q.1.1) (δ q.1.1) w))) (q.2, q.1.2) u)
        (fderiv ℝ (fun w : R3 × ℝ => g (timePoint q.1.1
          (glueMap (Y.centre none q.1.1) (b q.1.1) (δ q.1.1) w))) (q.2, q.1.2) v)
  /-- Outside it, and in it above height `3/4`, it is that of the outer surface. -/
  compatible_outer : ∀ U g V h, X.IsEquation U g → Y.IsEquation V h → ∀ q ∈ Y.carrier, q ∈ U →
    q ∈ V → (Y.eta q.1.1 / 2 ≤ dist (q.2, q.1.2) (Y.centre none q.1.1) ∨
      (Y.centre none q.1.1).2 + b q.1.1 * (1 + δ q.1.1 * (3 / 4)) < q.1.2) → ∀ u v,
      fderiv ℝ h q u = (1, 0) → fderiv ℝ h q v = (0, 1) →
        0 < pairDet (fderiv ℝ g q u) (fderiv ℝ g q v)

end Lasagna.GlTwo

end
