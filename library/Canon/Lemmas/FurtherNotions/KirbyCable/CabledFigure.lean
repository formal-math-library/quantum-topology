/-
A component of colour two and its parallel.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists
import Canon.Lemmas.FurtherNotions.KirbyCable.Inside
import Canon.Lemmas.FurtherNotions.KirbyCable.LongBoxes
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxedPicture

/-!
# The pictures of a handle slide and a component of the colour of two strands

After a handle slide there is a parallel of the component `K` over which the other one slides.  The
two strands are compared with a picture before the slide in which `K` has the colour of two strands.

## Main definitions

* `FurtherNotions.KirbyCable.slidFigure`: the picture after the slide.
* `FurtherNotions.KirbyCable.cabledFigure`: the picture before the slide with `K` of two strands.
* `FurtherNotions.KirbyCable.couponCube`: the cubes round the coupons of these pictures.
* `FurtherNotions.KirbyCable.IsCabledCoupon`: the contents of a cube have the same value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Skein
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide
open FurtherNotions.KirbySlide (boxed)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)
  (u : AttachingMap → Bool → Arrow (KirbyFeet N)) (w : Arrow (KirbyFeet N))

/-- The picture after the slide, with a coupon in the box. -/
def slidFigure : Figure (KirbyFeet N) :=
  boxed S.box true (KirbyPlug.strands 1) w (V.picture S.radii S.after (KirbyPlug.strands 1) u)

open Classical in
/-- The picture before the slide with a coupon in the box, when the component over which the other
one slides has the colour of two strands. -/
def cabledFigure : Figure (KirbyFeet N) :=
  ({z | ∃ z' ∈ (boxed S.box false (KirbyPlug.strands 1) w
      (V.picture S.radii S.before (KirbyPlug.strands 1) u)).1,
      z = (z'.1, z'.2.1, z'.2.2.1, KirbyPlug.strands
        (if z'.1 ∈ V.coreSet S.before (Fin.natAdd S.count 1) then 2 else 1))},
    (boxed S.box false (KirbyPlug.strands 1) w
      (V.picture S.radii S.before (KirbyPlug.strands 1) u)).2)

/-- The feet of the handles. -/
abbrev FootIndex (V : OneHandlebody s t) : Type :=
  {x : AttachingMap × Bool // x.1 ∈ V.region.feet}

/-- The cubes of the coupons: the cubes of the feet, and the box. -/
def couponCube (r : AttachingMap → Bool → ℝ) (k l : AttachingMap → Bool → ℝ → ℝ) :
    Option (FootIndex V) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | none => S.box
  | some x => footCube V.height (x.1.1 x.1.2 0) (r x.1.1 x.1.2) (k x.1.1 x.1.2) (l x.1.1 x.1.2)

/-- Small shells round the feet, with charts of the feet. -/
structure IsSmallShells (r a b : AttachingMap → Bool → ℝ) (k l : AttachingMap → Bool → ℝ → ℝ)
    (δ : ℝ) : Prop where
  isUprightFoot : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)
  isFootProfile : ∀ φ ∈ V.region.feet, ∀ e,
    IsFootProfile (V.legSide φ) (S.radii φ e) (a φ e) (b φ e) (k φ e) (l φ e)
  lt : ∀ φ ∈ V.region.feet, ∀ e, a φ e < b φ e
  lt_add : ∀ φ ∈ V.region.feet, ∀ e, b φ e < S.radii φ e + δ

variable {κ : Type*}

/-- The contents of the cube `Φ` after the slide has the value of the contents before the slide
with legs of two strands, which are joined in the ends `x ∈ J` of the long boxes. -/
def IsCabledCoupon (Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (up : κ × Bool → Bool) (J : Set (κ × Bool))
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (X Y : Boundary (KirbyFeet N)) (hX : X.IsCentred) (hY : Y.IsCentred) (E F : Diagram X Y),
    MeetsIn (slidFigure S u (Arrow.mk (Enlargement.incl turnBack))) Φ E.figure ∧
    (∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2) ∧
    E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hX hY =
      F.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hX hY ∧
    F.figure.map Φ = outside (⋃ k, Ψ k '' Icc 0 1)
      (inside (Φ '' Icc 0 1) (cabledFigure S u (Arrow.mk (Enlargement.incl turnBack)))) ⊔
      ⨆ x ∈ J, (armEnd N x.2 (up x)).map (Ψ x.1)

end FurtherNotions.KirbyCable

end
