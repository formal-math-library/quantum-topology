/-
The data of a symmetric monoidal bicategory and those of the official bundled notion.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure

/-!
# The data of a symmetric monoidal bicategory

`Canon.SymmetricMonoidalBicategoryData` lists the objects, 1-cells and 2-cells of a symmetric
monoidal bicategory without its laws. For an official symmetric monoidal bicategory `M`
(`CategoryTheory.Bicategory.SymMonBicat`) they are the cells of `M`, and the laws hold. The right
unitor is the adjoint inverse `A ⟶ A ⊗ 1` of the official `A ⊗ 1 ⟶ A`, with the 2-cells `μ` and
`ρ` in the form that `SymMonBicat.middleUnitorIso` and `SymMonBicat.rightUnitorIso₂` give them, and
the syllepsis is the inverse of the official full twist.

The operations that are built from the data are then the official ones.
-/

universe w v u

open CategoryTheory Bicategory Canon Canon.Bridge Canon.SymmetricMonoidalBicategoryData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Published3.Links.SymmetricMonoidalData

attribute [local instance] symMonData

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- For all data, the comparison of a composite of tensor products with the tensor product of the
composites is the official tensorator of the tensor product. -/
theorem tensorComp_eq {a₁ a₂ a₃ b₁ b₂ b₃ : B} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) (f' : a₂ ⟶ a₃)
    (g' : b₂ ⟶ b₃) : tensorComp f g f' g' = tensorator tensor f f' g g' := rfl

/-- For all data, the comparison for `- ⊗ c` is the official tensorator with identities in the
second factor, whose composite `𝟙 c ≫ 𝟙 c` is contracted to `𝟙 c`. -/
theorem compTensorRight_eq {a₁ a₂ a₃ : B} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃) (c : B) :
    compTensorRight f f' c = tensorator tensor f f' (𝟙 c) (𝟙 c) ≪≫
      tensor.map₂Iso (Iso.prod (Iso.refl (f ≫ f')) (λ_ (𝟙 c))) := rfl

end Tensor

variable (M : SymMonBicat.{w, v, u})

/-- The tensor product of 1-cells is the official one. -/
theorem tensorHom_eq {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    tensorHom f g = M.monoidal.tensorHom f g := rfl

/-- The tensor product of 2-cells is the value of the official tensor product at the pair. -/
theorem tensorHom₂_eq {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') : tensorHom₂ η θ = M.monoidal.tensor.map₂ (η ×ₘ θ) := rfl

/-- The interchange of 1-cells in different factors is the official one. -/
theorem interchange_eq {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    interchange f g = M.monoidal.tensorInterchange f g := rfl

/-- The unit and the counit of the inverse of `f ⊗ c` are those that the official tensor product
makes of the unit and the counit of the inverse of `f`. -/
theorem tensorRight_eq {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    (c : M.carrier) :
    (i.tensorRight c).unit = M.monoidal.whiskerTensorRight i.unit c ∧
      (i.tensorRight c).counit = (M.monoidal.whiskerTensorRight i.counit.symm c).symm := by
  have key {x y : M.carrier} {p : x ⟶ y} {q : y ⟶ x} (e : 𝟙 x ≅ p ≫ q) :
      (tensorId x c).symm ≪≫ tensorIso e (Iso.refl (𝟙 c)) ≪≫ (compTensorRight p q c).symm =
        M.monoidal.whiskerTensorRight e c := by
    have h : tensorIso e (Iso.refl (𝟙 c)) ≪≫ (tensorIso (Iso.refl (p ≫ q)) (λ_ (𝟙 c))).symm =
        M.monoidal.tensorHomIso e (λ_ (𝟙 c)).symm := by
      ext
      refine (M.monoidal.tensor.map₂_comp _ _).symm.trans (congrArg M.monoidal.tensor.map₂ ?_)
      exact Prod.ext (Category.comp_id _) (Category.id_comp _)
    exact congrArg ((tensorId x c).symm ≪≫ ·) ((Iso.trans_assoc _ _ _).symm.trans
      (congrArg (· ≪≫ (tensorator M.monoidal.tensor p q (𝟙 c) (𝟙 c)).symm) h))
  exact ⟨key i.unit, (Iso.trans_assoc _ _ _).symm.trans (congrArg Iso.symm (key i.counit.symm))⟩

/-- The braidings of `a` and `b` and of `b` and `a` are inverse through the official full
twists. -/
theorem braidingInverse_eq (a b : M.carrier) :
    (braidingInverse a b).unit = (M.symmetric.syllepsis.fullTwistIso a b).symm ∧
      (braidingInverse a b).counit = M.symmetric.syllepsis.fullTwistIso b a := ⟨rfl, rfl⟩

/-- The data of `M` satisfy the laws. -/
theorem exists_laws : ∃ L : Canon.SymmetricMonoidalBicategory M.carrier,
    L.toSymmetricMonoidalBicategoryData = symMonData M := ⟨symMon M, rfl⟩

/-- The objects and the 1-cells of the data of `M` are those of `M`. -/
theorem data_eq :
    unit = M.monoidal.tensorUnit.unit ∧ tensor = M.monoidal.tensor ∧
    (∀ a b c : M.carrier, (associator a b c).hom = M.monoidal.assocApp a b c ∧
      (associator a b c).inv = M.monoidal.assocInvApp a b c) ∧
    (∀ a : M.carrier, (leftUnitor a).hom = M.monoidal.tensorUnit.lApp a) ∧
    (∀ a : M.carrier, (rightUnitor a).hom = M.rightUnitorInvApp a ∧
      (rightUnitor a).inv = M.monoidal.tensorUnit.rApp a) ∧
    ∀ a b : M.carrier, braiding a b = M.symmetric.braiding.bApp a b :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- The naturality 2-cells of the data of `M` are those of `M`. -/
theorem naturality_eq {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    associatorNat f g h = M.monoidal.assocNat f g h ∧
    leftUnitorNat f = M.monoidal.tensorUnit.lNat f ∧
    rightUnitorNat f = M.monoidal.tensorUnit.rightUnitor.inv.naturality f ∧
    braidingNat f g = M.symmetric.braiding.bNat f g :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The coherence 2-cells of the data of `M` are those of `M`. -/
theorem coherence_eq (a b c d : M.carrier) :
    pentagonator a b c d = M.monoidal.pentagonator.app a b c d ∧
    middleUnit a b = M.middleUnitorIso a b ∧
    leftUnit a b = M.monoidal.twoUnitors.lambda a b ∧
    rightUnit a b = M.rightUnitorIso₂ a b ∧
    hexagonatorForward a b c = M.symmetric.hexagonators.hexR a b c ∧
    hexagonatorReverse a b c = M.symmetric.hexagonators.hexS a b c ∧
    syllepsis a b = (M.symmetric.syllepsis.fullTwistIso a b).symm :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Published3.Links.SymmetricMonoidalData
