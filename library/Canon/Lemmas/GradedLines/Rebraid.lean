import Canon.Lemmas.GradedLines.Basic
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Graded lines: change of the bicharacter, and functors to the centre

The categories of graded lines of two bicharacters `χ`, `χ'` on the same monoid of degrees have
the same objects, morphisms and tensor product, and differ in the braiding only.

* `GradedLines.rebraid χ χ'` is the functor from the lines of `χ` to the lines of `χ'` that
  keeps degrees and scalars; it is monoidal, with identities as structure morphisms.
* `GradedLines.toCenter χ χ'` is its composite with Mathlib's `Center.ofBraided`, a monoidal
  functor from the lines of `χ` to the Drinfeld centre of the lines of `χ'`.  It sends the
  braiding of `a` and `b`, the scalar `χ a b`, to that scalar, while the braiding of the images
  in the centre is the scalar `χ' a b` (`scalar_toCenter_map_braiding`,
  `scalar_braiding_toCenter`).
* `toCenter_map_braiding_ne`: no isomorphism conjugates the image of the self-braiding of a line
  into the self-braiding of its image when the two bicharacters differ on its degree.
* `toCenterBraided`, `toCenterBraidedReverse`: `toCenter χ χ'` is braided when `χ' = χ` on all
  degrees, and braided for the reverse braiding of the source when `χ' a b = (χ b a)⁻¹`.
-/

namespace GradedLines

open CategoryTheory MonoidalCategory

universe u w

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k]

/-- The functor from the graded lines of `χ` to the graded lines of `χ'` that keeps the degree
of a line and the scalar of a morphism. -/
def rebraid (χ χ' : A →+ A →+ Additive kˣ) : Lines χ ⥤ Lines χ' where
  obj X := ⟨X.deg⟩
  map f := ⟨f.1, f.2⟩

variable {χ χ' : A →+ A →+ Additive kˣ}

/-- The functor `rebraid χ χ'` keeps the degree of a line. -/
@[simp]
theorem rebraid_obj_deg (X : Lines χ) : ((rebraid χ χ').obj X).deg = X.deg := rfl

/-- The functor `rebraid χ χ'` keeps the scalar of a morphism. -/
@[simp]
theorem scalar_rebraid_map {X Y : Lines χ} (f : X ⟶ Y) :
    Lines.scalar ((rebraid χ χ').map f) = Lines.scalar f := rfl

/-- The unit comparison of `rebraid`: the scalar `1`. -/
def rebraidUnitIso (χ χ' : A →+ A →+ Additive kˣ) :
    𝟙_ (Lines χ') ≅ (rebraid χ χ').obj (𝟙_ (Lines χ)) :=
  Lines.isoOfUnit rfl 1

/-- The tensor comparison of `rebraid`: the scalar `1`. -/
def rebraidTensorIso (X Y : Lines χ) :
    (rebraid χ χ').obj X ⊗ (rebraid χ χ').obj Y ≅ (rebraid χ χ').obj (X ⊗ Y) :=
  Lines.isoOfUnit rfl 1

/-- The unit comparison of `rebraid χ χ'` has scalar `1`. -/
@[simp]
theorem scalar_rebraidUnitIso_hom : Lines.scalar (rebraidUnitIso χ χ').hom = 1 := rfl

/-- The tensor comparison of `rebraid χ χ'` has scalar `1`. -/
@[simp]
theorem scalar_rebraidTensorIso_hom (X Y : Lines χ) :
    Lines.scalar (rebraidTensorIso (χ' := χ') X Y).hom = 1 := rfl

/-- The functor `rebraid χ χ'` is monoidal, with the comparisons `rebraidUnitIso` and
`rebraidTensorIso`. -/
instance : (rebraid χ χ').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := rebraidUnitIso χ χ'
      μIso := rebraidTensorIso
      μIso_hom_natural_left := fun _ _ => Lines.hom_ext (by simp)
      μIso_hom_natural_right := fun _ _ => Lines.hom_ext (by simp)
      associativity := fun _ _ _ => Lines.hom_ext (by simp)
      left_unitality := fun _ => Lines.hom_ext (by simp)
      right_unitality := fun _ => Lines.hom_ext (by simp) }

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- The tensorator `μ` of the monoidal functor `rebraid χ χ'` has scalar `1`. -/
@[simp]
theorem scalar_rebraid_μ (X Y : Lines χ) : Lines.scalar (μ (rebraid χ χ') X Y) = 1 := rfl

/-- The cotensorator `δ` of the monoidal functor `rebraid χ χ'` has scalar `1`. -/
@[simp]
theorem scalar_rebraid_δ (X Y : Lines χ) : Lines.scalar (δ (rebraid χ χ') X Y) = 1 := by
  have h := congrArg Lines.scalar (μ_δ (rebraid χ χ') X Y)
  rw [Lines.scalar_comp, scalar_rebraid_μ, one_mul, Lines.scalar_id] at h
  exact h

/-- The monoidal functor from the graded lines of `χ` to the Drinfeld centre of the graded
lines of `χ'`: a line of degree `a` goes to the line of degree `a` with the half-braidings
`χ' a b`. -/
def toCenter (χ χ' : A →+ A →+ Additive kˣ) : Lines χ ⥤ Center (Lines χ') :=
  rebraid χ χ' ⋙ Center.ofBraided (Lines χ')

/-- The functor `toCenter χ χ'` to the Drinfeld centre is monoidal, as a composite of monoidal
functors. -/
noncomputable instance : (toCenter χ χ').Monoidal :=
  inferInstanceAs (rebraid χ χ' ⋙ Center.ofBraided (Lines χ')).Monoidal

/-- The line beneath the image of a line under `toCenter χ χ'` has the degree of the line. -/
@[simp]
theorem toCenter_obj_deg (X : Lines χ) : ((toCenter χ χ').obj X).1.deg = X.deg := rfl

/-- The morphism beneath the image of a morphism under `toCenter χ χ'` has the scalar of the
morphism. -/
@[simp]
theorem scalar_toCenter_map {X Y : Lines χ} (f : X ⟶ Y) :
    Lines.scalar ((toCenter χ χ').map f).f = Lines.scalar f := rfl

/-- The half-braiding of the image of a line of degree `a` at a line of degree `b` is the
scalar `χ' a b`. -/
@[simp]
theorem scalar_toCenter_obj_β (X : Lines χ) (U : Lines χ') :
    Lines.scalar (((toCenter χ χ').obj X).2.β U).hom = braidUnit χ' X.deg U.deg := rfl

/-- The image of the braiding of two lines is the scalar `χ a b`. -/
theorem scalar_toCenter_map_braiding (X Y : Lines χ) :
    Lines.scalar ((toCenter χ χ').map (β_ X Y).hom).f = braidUnit χ X.deg Y.deg := rfl

/-- The braiding in the centre of the images of two lines is the scalar `χ' a b`. -/
theorem scalar_braiding_toCenter (X Y : Lines χ) :
    Lines.scalar (β_ ((toCenter χ χ').obj X) ((toCenter χ χ').obj Y)).hom.f =
      braidUnit χ' X.deg Y.deg := rfl

/-- If the two bicharacters differ on the degree of `X`, no isomorphism conjugates the image
of the self-braiding of `X` into the self-braiding of the image of `X`. -/
theorem toCenter_map_braiding_ne (X : Lines χ)
    (h : braidUnit χ X.deg X.deg ≠ braidUnit χ' X.deg X.deg)
    (e : (toCenter χ χ').obj (X ⊗ X) ≅ (toCenter χ χ').obj X ⊗ (toCenter χ χ').obj X) :
    (toCenter χ χ').map (β_ X X).hom ≠
      e.hom ≫ (β_ ((toCenter χ χ').obj X) ((toCenter χ χ').obj X)).hom ≫ e.inv := by
  intro heq
  have h1 := congrArg (fun f => Lines.scalar (Center.Hom.f f)) heq
  have h2 : Lines.scalar e.hom.f * Lines.scalar e.inv.f = 1 := by
    have h3 := congrArg (fun f => Lines.scalar (Center.Hom.f f)) e.hom_inv_id
    simp only [Center.comp_f, Center.id_f, Lines.scalar_comp, Lines.scalar_id] at h3
    exact h3
  simp only [Center.comp_f, Lines.scalar_comp, scalar_toCenter_map_braiding,
    scalar_braiding_toCenter] at h1
  apply h
  apply Units.ext
  rw [h1]
  calc Lines.scalar e.hom.f * ((braidUnit χ' X.deg X.deg : kˣ) * Lines.scalar e.inv.f)
      = (Lines.scalar e.hom.f * Lines.scalar e.inv.f) * (braidUnit χ' X.deg X.deg : kˣ) := by
        ring
    _ = (braidUnit χ' X.deg X.deg : kˣ) := by rw [h2, one_mul]

/-- The tensor comparison of `toCenter` is the scalar `1`. -/
@[simp]
theorem scalar_toCenter_μ (X Y : Lines χ) :
    Lines.scalar (μ (toCenter χ χ') X Y).f = 1 := by
  change Lines.scalar ((μ (Center.ofBraided (Lines χ')) _ _ ≫
    (Center.ofBraided (Lines χ')).map (μ (rebraid χ χ') X Y)).f) = 1
  rw [Center.comp_f, Lines.scalar_comp]
  exact mul_one (1 : k)

/-- If the two bicharacters agree, `toCenter χ χ'` is a braided functor. -/
@[instance_reducible]
noncomputable def toCenterBraided (h : ∀ a b, braidUnit χ' a b = braidUnit χ a b) :
    (toCenter χ χ').Braided where
  braided X Y := Center.ext _ _ (Lines.hom_ext (by
    rw [Center.comp_f, Center.comp_f, Lines.scalar_comp, Lines.scalar_comp, scalar_toCenter_μ,
      scalar_toCenter_μ, scalar_toCenter_map_braiding, scalar_braiding_toCenter, h]
    ring))

/-- If `χ' a b = (χ b a)⁻¹` for all degrees, `toCenter χ χ'` is a braided functor for the
reverse braiding of the graded lines of `χ`. -/
@[instance_reducible]
noncomputable def toCenterBraidedReverse (h : ∀ a b, braidUnit χ' a b = (braidUnit χ b a)⁻¹) :
    @Functor.Braided (Lines χ) _ _ (reverseBraiding (Lines χ)) (Center (Lines χ')) _ _ _
      (toCenter χ χ') :=
  letI : BraidedCategory (Lines χ) := reverseBraiding (Lines χ)
  { braided := fun X Y => Center.ext _ _ (Lines.hom_ext (by
      rw [Center.comp_f, Center.comp_f, Lines.scalar_comp, Lines.scalar_comp, scalar_toCenter_μ,
        scalar_toCenter_μ, scalar_braiding_toCenter, h, scalar_toCenter_map]
      change 1 * (((braidUnit χ Y.deg X.deg)⁻¹ : kˣ) : k) = _
      ring)) }

end GradedLines
