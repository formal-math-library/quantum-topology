import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroLift
import Canon.Lemmas.FurtherTheory.SignatureBicategory.Unique

/-!
# Cells with bounding manifolds determine the bicategory

A cell of the componentwise-signature bordism bicategory is a manifold together with one that it
bounds.  The composition of such cells glues both, which needs choices
(`BordismB.CSig.BicategoryCells`).  Since every 3-dimensional bordism bounds with signature zero
and signatures determine bounding 4-manifolds up to bordism, there is a bicategory with these cells
and compositions, and it is unique up to equivalence.

## Main statements

* `FurtherNotions.SignatureBicategory.exists_bicategoryCells`: existence and uniqueness;
* `FurtherNotions.SignatureBicategory.exists_pseudofunctor_bijective`: the
  componentwise-signature bordism bicategories.
-/

open CategoryTheory Bicategory Function BordismB.CSig BordismPresentation.Signature

namespace FurtherNotions.SignatureBicategory

/-- **There is exactly one bicategory of manifolds with bounding manifolds, up to equivalence.**
Every other bicategory with these cells and gluings has a pseudofunctor to it that is bijective on
objects, on 1-cells and on 2-cells, and that keeps the manifolds of all cells. -/
theorem exists_bicategoryCells :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D) (obj : D ≃ Obj)
      (hom : ∀ {a b : D}, (a ⟶ b) ≃ Hom (obj a) (obj b))
      (hom₂ : ∀ {a b : D} {f g : a ⟶ b}, (f ⟶ g) ≃ TwoClass (hom f) (hom g))
      (cells : BordismB.BicategoryCells 1 D (fun a => (obj a).manifold) (fun f => (hom f).bordism)
        fun η => (hom₂ η).bordismClass),
      Nonempty (BicategoryCells D obj hom hom₂ cells) ∧
        ∀ {C : Type 1} [Bicategory.{1, 1} C] {obj' : C ≃ Obj}
          {hom' : ∀ {a b : C}, (a ⟶ b) ≃ Hom (obj' a) (obj' b)}
          {hom₂' : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ TwoClass (hom' f) (hom' g)}
          {cells' : BordismB.BicategoryCells 1 C (fun a => (obj' a).manifold)
            (fun f => (hom' f).bordism) fun η => (hom₂' η).bordismClass},
          BicategoryCells C obj' hom' hom₂' cells' → ∃ F : C ⥤ᵖ D, Bijective F.obj ∧
            (∀ a b : C, Bijective fun f : a ⟶ b => F.map f) ∧
              (∀ (a b : C) (f g : a ⟶ b), Bijective fun η : f ⟶ g => F.map₂ η) ∧
                (∀ a, obj (F.obj a) = obj' a) ∧
                  (∀ {a b : C} (f : a ⟶ b), HEq (hom (F.map f)) (hom' f)) ∧
                    ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), HEq (hom₂ (F.map₂ η)) (hom₂' η) := by
  obtain ⟨G⟩ :=
    FurtherTheory.SignatureBicategory.nonempty_gluingData_of_zero exists_hasZeroSignature
  have hL : IsLocal := ⟨weightsDetermine, stackedLocality, horizontalLocality⟩
  have hO := G.operationLaws hL isNeutral isZeroGluing
  exact ⟨_, bicategory hO, _, _, _, _, ⟨bicategoryCells hO⟩, fun {C _ obj' hom' hom₂' _} K =>
    ⟨FurtherTheory.SignatureBicategory.toSigBicat K G hL, obj'.bijective, fun _ _ => hom'.bijective,
      fun _ _ _ _ => hom₂'.bijective, fun _ => rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩⟩

/-- **All componentwise-signature bordism bicategories are the bicategory of the glued manifolds.**
Reading every cell as its manifolds is a pseudofunctor to one bicategory, the same for all of them,
and it is bijective on objects, on 1-cells and on 2-cells. -/
theorem exists_pseudofunctor_bijective :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D),
      ∀ B : Bordism.ComponentwiseSignatureBordismBicategory, ∃ F : B.carrier ⥤ᵖ D,
        Bijective F.obj ∧ (∀ a b : B.carrier, Bijective fun f : a ⟶ b => F.map f) ∧
          ∀ (a b : B.carrier) (f g : a ⟶ b), Bijective fun η : f ⟶ g => F.map₂ η :=
  FurtherTheory.SignatureBicategory.exists_pseudofunctor_bijective exists_hasZeroSignature
    weightsDetermine

end FurtherNotions.SignatureBicategory
