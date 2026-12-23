/-
The crossings of a dual in `C_A`.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.Uniqueness

/-!
# The crossings of a dual

A structure of bubble diagrams on `C_A` names the bimodule of a dual, its evaluation and its
coevaluation. They leave no choice for its crossings, which are those of the object turned around
by the duality.

## Main results

* `FurtherTheory.Orbifold.exists_dual_iso`
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- **The dual of an object carries the crossings induced by the duality**: the isomorphism that
turns its evaluation into the cap and its coevaluation into the cup is one of `C_A`. -/
theorem exists_dual_iso (hL : D.IsCanonicalStructure θ' L) (X : D.CrossingObject) :
    ∃ e : (Xᘁ : D.CrossingObject) ≅ X.dualObject,
      L.μ (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1 =
        e.hom.1 ▷ X.X ≫ X.capLeft ≫ D.unitComparison L ∧
      D.unitComparison L ≫ (η_ X (Xᘁ : D.CrossingObject)).1 =
        X.cupLeft ≫ X.X ◁ e.inv.1 ≫ L.μ X (Xᘁ : D.CrossingObject) := by
  obtain ⟨d, -, -, h₁, h₂, -⟩ := hL.duality X
  obtain ⟨u, hu⟩ := exists_unitObject_iso hL
  let m (Y Z : D.CrossingObject) : Y.X ⊗ Z.X ⟶ (Y ⊗ Z).X := L.μ Y Z
  have ml : ∀ {Y Y' : D.CrossingObject} (f : Y ⟶ Y') (Z : D.CrossingObject),
      f.1 ▷ Z.X ≫ m Y' Z = m Y Z ≫ (f ▷ Z).1 := fun f Z => L.μ_natural_left f Z
  replace h₁ : m (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1 =
    d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L := h₁
  obtain ⟨p, hp, -⟩ := existsUnique_hom (Z' := D.unitObject) (hL.isTensorOver X.dualObject X)
    (hL.tau_tensor X.dualObject X) (m := X.capLeft)
    (contraction_comp D.comul_mul X.dualObject.bimodule.actRight_one
      X.dualObject.bimodule.actRight_mul X.capLeft_isBalanced)
    (X.capLeft_left.trans (Category.assoc _ _ _)) (X.capLeft_right.trans (Category.assoc _ _ _))
    X.capLeft_tau
  replace hp : m X.dualObject X ≫ p.1 = X.capLeft := hp
  let v : X.dualObject ⟶ (Xᘁ : D.CrossingObject) :=
    tensorRightHomEquiv X.dualObject X (Xᘁ : D.CrossingObject) (𝟙_ D.CrossingObject)
      (p ≫ u.hom) ≫ (λ_ _).hom
  have hv : v ▷ X ≫ ε_ X (Xᘁ : D.CrossingObject) = p ≫ u.hom :=
    (tensorRightHomEquiv X.dualObject X (Xᘁ : D.CrossingObject)
      (𝟙_ D.CrossingObject)).injective
      ((tensorRightHomEquiv_whiskerRight_comp_evaluation v).trans (by simp [v]))
  have h₃ : (v.1 ≫ d.hom) ▷ X.X ≫ X.capLeft = X.capLeft := cancel_unitComparison hL (by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, ← h₁, reassoc_of% ml v X, ← comp_fst,
      hv, comp_fst, reassoc_of% hp, hu]
    rfl)
  have e : v.1 ≫ d.hom = 𝟙 (X.Xᘁ : C) :=
    capLeft_hom_ext X (h₃.trans ((Category.id_comp X.capLeft).symm.trans
      (congrArg (· ≫ X.capLeft) (id_whiskerRight (X.Xᘁ : C) X.X).symm)))
  have e' : v.1 = d.inv := (Iso.comp_hom_eq_id d).1 e
  exact ⟨(isoMk v d.hom e ((congrArg (d.hom ≫ ·) e').trans d.hom_inv_id)).symm, h₁,
    h₂.trans (congrArg (fun z => X.cupLeft ≫ X.X ◁ z ≫ L.μ X (Xᘁ : D.CrossingObject)) e'.symm)⟩

end FurtherTheory.Orbifold

end
