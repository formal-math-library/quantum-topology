import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Generators and compact objects along adjunctions

The categorical steps by which perfect stacks are closed under affine maps and products.

* If right adjoints jointly detect zero objects, the images of generators under the left adjoints
  generate, in the sense that their right orthogonal consists of zero objects.
* A left adjoint whose right adjoint preserves colimits of a shape preserves the objects whose
  morphism functor preserves colimits of that shape.
* If the morphism functor of the unit of a monoidal category and the tensor products preserve
  colimits of a shape, so does the morphism functor of every object with a left dual.
-/

universe v v' u u' w w' t

open CategoryTheory Limits MonoidalCategory Opposite

namespace IntegralTransform

variable {D : Type u} [Category.{v} D]

section Generation

variable [HasZeroMorphisms D] {ι : Type t} {A : ι → Type u'} [∀ i, Category.{v'} (A i)]
  [∀ i, HasZeroMorphisms (A i)]

/-- If right adjoints jointly detect zero objects, the images of generators under the left
adjoints generate: an object without maps from any of them is zero. -/
theorem isZero_of_forall_image {L : ∀ i, A i ⥤ D} {R : ∀ i, D ⥤ A i}
    (adj : ∀ i, L i ⊣ R i) (G : ∀ i, ObjectProperty (A i))
    (hG : ∀ i (a : A i), (G i).rightOrthogonal a → IsZero a)
    (hR : ∀ M : D, (∀ i, IsZero ((R i).obj M)) → IsZero M) (M : D)
    (hM : ∀ i (a : A i), G i a → ∀ f : (L i).obj a ⟶ M, f = 0) : IsZero M := by
  refine hR M fun i => hG i _ fun a f ha => ?_
  exact ((adj i).homEquiv a M).symm.injective ((hM i a ha _).trans (hM i a ha _).symm)

/-- Products of generators generate when, for every generator `b` of one factor, the functor
`a ↦ T b a` has a right adjoint and these right adjoints jointly detect zero objects. -/
theorem isZero_of_forall_product {A₁ : Type u'} [Category.{v'} A₁] [HasZeroMorphisms A₁]
    {T : ι → A₁ ⥤ D} {R : ι → D ⥤ A₁} (adj : ∀ b, T b ⊣ R b) (G : ObjectProperty A₁)
    (hG : ∀ a, G.rightOrthogonal a → IsZero a)
    (hR : ∀ M : D, (∀ b, IsZero ((R b).obj M)) → IsZero M) (M : D)
    (hM : ∀ b a, G a → ∀ f : (T b).obj a ⟶ M, f = 0) : IsZero M :=
  isZero_of_forall_image (A := fun _ => A₁) adj (fun _ => G) (fun _ => hG) hR M hM

end Generation

section Compact

variable {J : Type w} [Category.{w'} J]

/-- A left adjoint whose right adjoint preserves colimits of shape `J` preserves the objects
whose morphism functor preserves them. -/
theorem preservesColimitsOfShape_coyoneda_leftAdjoint {A : Type u'} [Category.{v} A]
    {L : A ⥤ D} {R : D ⥤ A} (adj : L ⊣ R) [PreservesColimitsOfShape J R] (a : A)
    [PreservesColimitsOfShape J (coyoneda.obj (op a))] :
    PreservesColimitsOfShape J (coyoneda.obj (op (L.obj a))) :=
  preservesColimitsOfShape_of_natIso
    (NatIso.ofComponents (fun M => (adj.homEquiv a M).symm.toIso) fun f => by
      ext x
      exact adj.homEquiv_naturality_right_symm x f :
      R ⋙ coyoneda.obj (op a) ≅ coyoneda.obj (op (L.obj a)))

variable [MonoidalCategory D]

/-- The morphism functor of an object with a left dual is the morphism functor of the unit after
tensoring with the dual. -/
def coyonedaDualIso (M' M : D) [ExactPairing M' M] :
    tensorLeft M' ⋙ coyoneda.obj (op (𝟙_ D)) ≅ coyoneda.obj (op M) :=
  NatIso.ofComponents
    (fun Z => ((tensorLeftHomEquiv (𝟙_ D) M' M Z).symm.trans
      ((ρ_ M).homFromEquiv (Z := Z))).toIso) fun {Z Z'} f => by
        ext x
        change (ρ_ M).inv ≫ (tensorLeftHomEquiv _ M' M Z').symm (x ≫ M' ◁ f) =
          ((ρ_ M).inv ≫ (tensorLeftHomEquiv _ M' M Z).symm x) ≫ f
        simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- If the morphism functor of the unit and tensoring with the dual preserve colimits of shape
`J`, so does the morphism functor of an object with a left dual: dualisable objects are compact
when the unit is. -/
theorem preservesColimitsOfShape_coyoneda_dual (M' M : D) [ExactPairing M' M]
    [PreservesColimitsOfShape J (coyoneda.obj (op (𝟙_ D)))]
    [PreservesColimitsOfShape J (tensorLeft M')] :
    PreservesColimitsOfShape J (coyoneda.obj (op M)) :=
  preservesColimitsOfShape_of_natIso (coyonedaDualIso M' M)

end Compact

end IntegralTransform
