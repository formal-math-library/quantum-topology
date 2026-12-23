/-
Groups of links over curves in the plane, with maps for regions that grow.
-/
import Canon.Lemmas.Jordan.Subdivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Groups of links over curves in the plane

Links that lie over curves in the plane have groups.  If one region grows to another one, the
curves around them are the ends of a surface, which has a map that is unique up to sign.  Marked
points of the curves act on the groups.

## Main definitions

* `FurtherProofs.SingularCube.IsPicture o f`: the zeros of `f` are such curves.
* `FurtherProofs.SingularCube.AreInOrder`: three regions that grow or shrink.
* `FurtherProofs.SingularCube.AreIndependent`: two changes at different places.
* `FurtherProofs.SingularCube.AreMarked`: marked points on all circles of a curve.
* `FurtherProofs.SingularCube.PlaneGroups`: the groups and the maps.
-/

open Set Filter Jordan
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The Jordan curve `C` is a component of `Z`. -/
structure IsCircleOf (Z C : Set ℂ) : Prop where
  isJordanCurve : IsJordanCurve C
  subset : C ⊆ Z
  isClosed : IsClosed (Z \ C)

/-- A smooth function on the plane with simple zeros that is the function `o` far away. -/
structure IsPicture (o f : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  fderiv_ne_zero {z : ℂ} : f z = 0 → fderiv ℝ f z ≠ 0
  eventuallyEq : f =ᶠ[cocompact ℂ] o
  finite : {C | IsCircleOf (f ⁻¹' {0}) C}.Finite

/-- The curves `Z₁`, `Z₂` and `Z₃` are the zeros of functions that increase or decrease. -/
def AreInOrder (o : ℂ → ℝ) (Z₁ Z₂ Z₃ : Set ℂ) : Prop :=
  ∃ f₁ f₂ f₃ : ℂ → ℝ, IsPicture o f₁ ∧ IsPicture o f₂ ∧ IsPicture o f₃ ∧
    f₁ ⁻¹' {0} = Z₁ ∧ f₂ ⁻¹' {0} = Z₂ ∧ f₃ ⁻¹' {0} = Z₃ ∧ (f₁ ≤ f₂ ∧ f₂ ≤ f₃ ∨ f₃ ≤ f₂ ∧ f₂ ≤ f₁)

/-- Two changes of the curve `Z` at different places lead to `Z₁` and `Z₂`, and together they lead
to `Z'`.  In each of them a function increases or decreases. -/
def AreIndependent (o : ℂ → ℝ) (Z Z₁ Z₂ Z' : Set ℂ) : Prop :=
  ∃ f φ ψ : ℂ → ℝ, IsPicture o f ∧ IsPicture o (f + φ) ∧ IsPicture o (f + ψ) ∧
    IsPicture o (f + φ + ψ) ∧ f ⁻¹' {0} = Z ∧ (f + φ) ⁻¹' {0} = Z₁ ∧ (f + ψ) ⁻¹' {0} = Z₂ ∧
      (f + φ + ψ) ⁻¹' {0} = Z' ∧ (0 ≤ φ ∨ φ ≤ 0) ∧ (0 ≤ ψ ∨ ψ ≤ 0) ∧
        Disjoint (tsupport φ) (tsupport ψ)

/-- The curve `Z` has all marked points, they lie on circles, and each circle has one.  The point
`x` is marked if the curve meets the open set `V x` in `S x`. -/
structure AreMarked {X : Type*} (V S : X → Set ℂ) (Z : Set ℂ) : Prop where
  isOpen (x : X) : IsOpen (V x)
  nonempty (x : X) : (S x).Nonempty
  inter_eq (x : X) : Z ∩ V x = S x
  exists_circle (x : X) : ∃ C, IsCircleOf Z C ∧ S x ⊆ C
  exists_point {C : Set ℂ} : IsCircleOf Z C → ∃ x, S x ⊆ C

/-- Groups of the links over curves in the plane, with the maps of the surfaces between them.  The
curves that meet the open set `V x` in `S x` have the marked point `x`, and this point acts.
The link may have other components, which are always there. -/
structure PlaneGroups (o : ℂ → ℝ) {X : Type*} (V S : X → Set ℂ) where
  /-- The group of the link over a curve. -/
  Group : Set ℂ → Type
  [addCommGroup (Z : Set ℂ) : AddCommGroup (Group Z)]
  /-- The maps of the surface between two curves. -/
  IsMap (Z Z' : Set ℂ) : (Group Z →+ Group Z') → Prop
  areInOrder {Z Z' : Set ℂ} {m : Group Z →+ Group Z'} : IsMap Z Z' m → AreInOrder o Z Z Z'
  exists_isMap {Z Z' : Set ℂ} : AreInOrder o Z Z Z' → ∃ m, IsMap Z Z' m
  exists_eq_smul {Z : Set ℂ} {m : Group Z →+ Group Z} : IsMap Z Z m → ∃ s : ℤˣ, ∀ a, m a = s • a
  exists_apply_eq {Z₁ Z₂ Z₃ : Set ℂ} {m : Group Z₁ →+ Group Z₂} {m' : Group Z₂ →+ Group Z₃}
    {m'' : Group Z₁ →+ Group Z₃} : AreInOrder o Z₁ Z₂ Z₃ → IsMap Z₁ Z₂ m → IsMap Z₂ Z₃ m' →
      IsMap Z₁ Z₃ m'' → ∃ s : ℤˣ, ∀ a, m' (m a) = s • m'' a
  exists_comm {Z Z₁ Z₂ Z' : Set ℂ} {m₁ : Group Z →+ Group Z₁} {m₁' : Group Z₁ →+ Group Z'}
    {m₂ : Group Z →+ Group Z₂} {m₂' : Group Z₂ →+ Group Z'} : AreIndependent o Z Z₁ Z₂ Z' →
      IsMap Z Z₁ m₁ → IsMap Z₁ Z' m₁' → IsMap Z Z₂ m₂ → IsMap Z₂ Z' m₂' →
        ∃ s : ℤˣ, ∀ a, m₁' (m₁ a) = s • m₂' (m₂ a)
  /-- The action of a marked point. -/
  point (x : X) (Z : Set ℂ) : Group Z →+ Group Z
  map_point {x : X} {Z Z' : Set ℂ} {m : Group Z →+ Group Z'} : IsMap Z Z' m → Z ∩ V x = S x →
    Z' ∩ V x = S x → ∀ a, m (point x Z a) = point x Z' (m a)
  exists_point_comm (x y : X) (Z : Set ℂ) : ∃ s : ℤˣ, ∀ a,
    point x Z (point y Z a) = s • point y Z (point x Z a)
  /-- A circle is born, a point of it acts, and it dies. -/
  exists_death_point_birth {Z C : Set ℂ} {b : Group Z →+ Group (Z ∪ C)}
    {d : Group (Z ∪ C) →+ Group Z} {x : X} : IsJordanCurve C → Disjoint (cell C) Z →
      IsMap Z (Z ∪ C) b → IsMap (Z ∪ C) Z d → S x ⊆ C → (Z ∪ C) ∩ V x = S x →
        ∃ s : ℤˣ, ∀ a, d (point x _ (b a)) = s • a
  /-- The first circle is born, and it dies, or two points of it act. -/
  death_birth {f : ℂ → ℝ} {C : Set ℂ} {b : Group (f ⁻¹' {0}) →+ Group (f ⁻¹' {0} ∪ C)}
    {d : Group (f ⁻¹' {0} ∪ C) →+ Group (f ⁻¹' {0})} {x y : X} : IsPicture o f →
      (∀ D, ¬IsCircleOf (f ⁻¹' {0}) D) → IsJordanCurve C → Disjoint (cell C) (f ⁻¹' {0}) →
        IsMap _ _ b → IsMap _ _ d → S x ⊆ C → (f ⁻¹' {0} ∪ C) ∩ V x = S x → S y ⊆ C →
          (f ⁻¹' {0} ∪ C) ∩ V y = S y → ∀ a, d (b a) = 0 ∧ point x _ (point y _ (b a)) = 0
  /-- The circle `C'` is born around the circle `C`, but at another height. -/
  exists_around {Z C C' : Set ℂ} {b' : Group Z →+ Group (Z ∪ C')} : IsJordanCurve C →
    IsJordanCurve C' → C ⊆ inside C' → Disjoint (cell C') Z → IsMap Z (Z ∪ C') b' →
      AreInOrder o Z Z (Z ∪ C) → ∃ m : Group (Z ∪ C) →+ Group (Z ∪ C' ∪ C),
        (∀ b b₁, IsMap Z (Z ∪ C) b → IsMap (Z ∪ C') (Z ∪ C' ∪ C) b₁ →
          ∃ s : ℤˣ, ∀ a, m (b a) = s • b₁ (b' a)) ∧
        (∀ d d₁, IsMap (Z ∪ C) Z d → IsMap (Z ∪ C' ∪ C) (Z ∪ C') d₁ →
          ∃ s : ℤˣ, ∀ a, d₁ (m a) = s • b' (d a)) ∧
        ∀ x, S x ⊆ C → (Z ∪ C' ∪ C) ∩ V x = S x → ∀ a, m (point x _ a) = point x _ (m a)
  /-- Without circles the group is that of a Hopf link. -/
  nonempty_equiv {f : ℂ → ℝ} : IsPicture o f → (∀ C, ¬IsCircleOf (f ⁻¹' {0}) C) →
    Nonempty (Group (f ⁻¹' {0}) ≃+ ℤ)
  exists_closure_eq_top {f : ℂ → ℝ} : IsPicture o f → ∃ s : Finset (Group (f ⁻¹' {0})),
    s.card ≤ 2 ^ {C | IsCircleOf (f ⁻¹' {0}) C}.ncard ∧
      AddSubgroup.closure (s : Set (Group (f ⁻¹' {0}))) = ⊤

namespace PlaneGroups

variable {o : ℂ → ℝ} {X : Type*} {V S : X → Set ℂ} (T : PlaneGroups o V S)

instance (Z : Set ℂ) : AddCommGroup (T.Group Z) := T.addCommGroup Z

end PlaneGroups

end FurtherProofs.SingularCube
