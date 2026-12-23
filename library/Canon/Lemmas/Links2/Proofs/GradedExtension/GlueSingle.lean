import Canon.Lemmas.Links2.Proofs.GradedExtension.GlueTensor
import Canon.Lemmas.TensorCat.GradedExtension.GlueSingle
import Canon.Lemmas.TensorCat.GradedExtension.GlueUnit
import Canon.Published2.TwoGroupHom.Homogeneous

/-!
# Homogeneous objects of a glued extension

Gluing data `Γ` define a homomorphism from `G` to the Brauer–Picard 2-group of `C`.  The families of
objects of the proofs that are concentrated in one degree are the homogeneous objects of the
category glued from this homomorphism.  The proofs and the official notion identify the tensor
product of two of them with the product of their components in the same way.

## Main definition

* `Published2.Links.GluedSingle.singleNatIso`: the homogeneous objects of a degree.

## Main results

* `Published2.Links.GluedSingle.map_singleTensorIso`: the tensor product of homogeneous objects.
* `Published2.Links.GluedSingle.mulLeftOne_eq`: the multiplication by objects of degree one.
-/

noncomputable section

universe w

open CategoryTheory TensorCat Published2.TwoGroupHom
open Published2.Links.TwoGroupHom Published2.Links.GluedTensor
open scoped CategoryTheory.Prod

namespace Published2.Links.GluedSingle

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C} (Γ : GluingData M)

/-- **Multiplication by an object of degree one.**  The functor by which the proofs multiply the
objects of degree `g` by an object of degree one from the left is given by the official product of
the degrees `1` and `g`. -/
theorem mulLeftOne_eq (x : (M 1).carrier) (g : G) :
    Γ.mulLeftOne x g = (Glued.box (F := ofGluingData Γ) (one_mul g)).obj x :=
  rfl

/-- From the official object of degree `g` to the one of the proofs. -/
private def toSingle (g : G) (x : (M g).carrier) :
    (Glued.single (ofGluingData Γ) g).obj x ⟶
      (totalEquivalence Γ).functor.obj ((Γ.single g).obj x) :=
  Glued.singleDesc (F := ofGluingData Γ)
    (X := (totalEquivalence Γ).functor.obj ((Γ.single g).obj x)) (Γ.singleSelfIso g x).inv

private theorem toSingle_self (g : G) (x : (M g).carrier) : toSingle Γ g x g =
    (Glued.singleIso (F := ofGluingData Γ) (g := g) x).hom ≫ (Γ.singleSelfIso g x).inv :=
  Glued.singleDesc_self _

private theorem isIso_toSingle (g : G) (x : (M g).carrier) : IsIso (toSingle Γ g x) :=
  @Glued.isIso_singleDesc _ _ _ _ _ _ (ofGluingData Γ) g x
    ((totalEquivalence Γ).functor.obj ((Γ.single g).obj x)) (Γ.singleSelfIso g x).inv
    (inferInstanceAs (IsIso (Γ.singleSelfIso g x).inv)) fun h => Γ.isZero_single h x

private theorem toSingle_naturality (g : G) {x y : (M g).carrier} (f : x ⟶ y) :
    (Glued.single (ofGluingData Γ) g).map f ≫ toSingle Γ g y =
      toSingle Γ g x ≫ (totalEquivalence Γ).functor.map ((Γ.single g).map f) := by
  have h : (Γ.singleSelfIso g x).inv ≫ (Γ.single g).map f g = f ≫ (Γ.singleSelfIso g y).inv := by
    rw [Γ.single_map_self, Iso.inv_hom_id_assoc]
  have h1 := (congrArg (· ≫ (Γ.single g).map f g) (toSingle_self Γ g x)).trans
    ((Category.assoc _ _ _).trans (congrArg _ h))
  exact Glued.single_hom_ext ((congrArg (_ ≫ ·) (toSingle_self Γ g y)).trans
    ((Glued.map_singleIso_assoc (F := ofGluingData Γ) f _).trans h1.symm))

/-- **Homogeneous objects.**  The object of degree `g` of the glued category with a given component
is the family that the proofs concentrate in degree `g`, naturally in the component. -/
def singleNatIso (g : G) :
    Glued.single (ofGluingData Γ) g ≅ Γ.single g ⋙ (totalEquivalence Γ).functor :=
  NatIso.ofComponents (fun x => @asIso _ _ _ _ _ (isIso_toSingle Γ g x)) (toSingle_naturality Γ g)

/-- In degree `g` this isomorphism is the identity of the component. -/
theorem singleNatIso_hom_app_self (g : G) (x : (M g).carrier) :
    (singleNatIso Γ g).hom.app x g =
      (Glued.singleIso (F := ofGluingData Γ) (g := g) x).hom ≫ (Γ.singleSelfIso g x).inv :=
  toSingle_self Γ g x

private theorem inv_comp_toSingle (g : G) (x : (M g).carrier) :
    (Glued.singleIso (F := ofGluingData Γ) (g := g) x).inv ≫ toSingle Γ g x g =
      (Γ.singleSelfIso g x).inv :=
  (congrArg _ (toSingle_self Γ g x)).trans (Iso.inv_hom_id_assoc _ _)

/-- **The tensor product of homogeneous objects.**  The isomorphism of the proofs from the object of
degree `g h` with the component `x ⊠ y` to the tensor product of the objects of degree `g` and `h`
with the components `x` and `y` is the official one. -/
theorem map_singleTensorIso [Finite G] {g h m : G} (p : g * h = m) (x : (M g).carrier)
    (y : (M h).carrier) :
    (singleNatIso Γ m).hom.app (Γ.box p x y) ≫
        (totalEquivalence Γ).functor.map (Γ.singleTensorIso p x y).hom =
      (Glued.singleTensorIso (F := ofGluingData Γ) p).inv.app (x, y) ≫
        (Glued.tensor (ofGluingData Γ)).map
          ((singleNatIso Γ g).hom.app x ×ₘ (singleNatIso Γ h).hom.app y) := by
  have h1 : Γ.boxMap p (Glued.singleIso (F := ofGluingData Γ) (g := g) x).inv
      (Glued.singleIso (F := ofGluingData Γ) (g := h) y).inv ≫
        Γ.boxMap p (toSingle Γ g x g) (toSingle Γ h y h) =
      Γ.boxMap p (Γ.singleSelfIso g x).inv (Γ.singleSelfIso h y).inv :=
    (Γ.boxMap_comp p _ _ _ _).trans
      (congrArg₂ (Γ.boxMap p) (inv_comp_toSingle Γ g x) (inv_comp_toSingle Γ h y))
  have h2 := (Glued.ι_map (F := ofGluingData Γ) (toSingle Γ g x) (toSingle Γ h y) p).trans
    (Category.assoc _ _ _).symm
  have h3 : toSingle Γ m (Γ.box p x y) m ≫ (Γ.singleTensorIso p x y).hom m =
      (Glued.singleIso (F := ofGluingData Γ) (g := m) (Γ.box p x y)).hom ≫
        (Γ.singleTensorApp p x y).hom :=
    (congrArg₂ (· ≫ ·) (toSingle_self Γ m _) (GluingData.isoSingle_hom_self _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _)))
  refine Glued.single_hom_ext (h3.trans (((congrArg (· ≫ _) (Glued.singleDesc_self _)).trans
    ((Category.assoc _ _ _).trans (congrArg _ ?_))).symm))
  refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg _ h2).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1))

end Published2.Links.GluedSingle

end
