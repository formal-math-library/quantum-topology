import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialLocus
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.StartSign

/-!
# Trivial modifications of chains on the curve

A chain on the curve with roots over the projection gives one over the Hecke map with trivial
modification, with the same root at both cuts.  Under the identification of the chains over an
operation with the module as output with those on the curve this is the map of prestacks.

See more: Gaitsgory's outline for GL(2), the unit of the spherical category.

## Main definitions and results

* `LanglandsTheory.modifiedFunctor`: trivial modifications of chains on the curve.
* `LanglandsTheory.curveInclusion_comp_trivialFibreMap`: **the map of prestacks is this functor**.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet

noncomputable section

namespace LanglandsTheory

open Hecke ForgetChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- The projection as an operation on the curve. -/
abbrev projectionOperation : ModuleOperation.{u + 1} :=
  ⟨heckeObject n, moduleObject (n + 1), projectionMap n⟩

omit [Field k] in
/-- It is the operation of the stage that drops the colour. -/
theorem projectionOperation_toOperationObj :
    (projectionOperation.{u} n).toOperationObj = droppedOperation.{u} n :=
  rfl

variable {L n}

omit [Algebra.FiniteType k H] in
/-- The identification of the operation of a chain over it. -/
theorem toForgetOperation_eq (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    a.1.chain.operation.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj
      (unitSingle.{u + 1} n).longAvoiding :=
  congrArg ModuleOperation.toOperationObj a.2

omit [Algebra.FiniteType k H] in
/-- The chain with trivial modification is over the Hecke map. -/
theorem operation_modified (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    (modified (toForgetOperation_eq a)).chain.operation = UnitLocus.actingOperation n :=
  operation_eq_of_toOperationObj (modified_operation (toForgetOperation_eq a))

omit [Algebra.FiniteType k H] in
/-- The map of operations of a map of chains over the projection. -/
theorem toOperation_hom {a b : (rootedCurveFibre L (projectionOperation.{u} n)).obj} (φ : a ⟶ b) :
    (φ.1.chain.operation :
        a.1.chain.operation.toOperationObj ⟶ b.1.chain.operation.toOperationObj) =
      eqToHom ((toForgetOperation_eq a).trans (toForgetOperation_eq b).symm) :=
  (hom_operation ((forgetCurveRoots L _).map φ)).trans
    (eqToHom_map ModuleOperation.toOperation.{u + 1} (a.2.trans b.2.symm))

omit [Algebra.FiniteType k H] in
/-- The map of operations of chains with trivial modification over the identity. -/
theorem modifiedOperation_id (a b : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    modifiedOperation (toForgetOperation_eq a) (toForgetOperation_eq b) (𝟙 _) =
      eqToHom ((operation_modified a).trans (operation_modified b).symm) := by
  have key : ∀ {ρ σ : ModuleOperation.{u + 1}} (e : ρ = σ) (g : ρ ⟶ σ),
      (g : ρ.toOperationObj ⟶ σ.toOperationObj) =
          eqToHom (congrArg ModuleOperation.toOperationObj e) → g = eqToHom e := by
    rintro ρ _ rfl g h
    exact h
  refine key _ _ ?_
  change eqToHom _ ≫ (unitInsertion.{u + 1} n).toBaseOperation.map
    (𝟙 (unitSingle.{u + 1} n).longAvoiding.obj) ≫ eqToHom _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]

variable (L n) in
/-- **Trivial modifications of chains on the curve.** -/
def modifiedFunctor : (rootedCurveFibre L (projectionOperation.{u} n)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (UnitLocus.actingOperation.{u} n)).toBasedCategory where
  obj a := ⟨modified (toForgetOperation_eq a), operation_modified a⟩
  map {a b} φ := ⟨modifiedMap (toForgetOperation_eq a) (toForgetOperation_eq b) (𝟙 _) φ.1
      ((toOperation_hom φ).trans (by simp)),
    IsHomLift.of_fac' _ _ _ (operation_modified a) (operation_modified b) (by
      exact (modifiedOperation_id a b).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩
  map_id a := Subtype.ext (changedMap_id _ (by
    change eqToHom _ ≫ (unitInsertion.{u + 1} n).toBaseOperation.map
      (𝟙 (unitSingle.{u + 1} n).longAvoiding.obj) ≫ eqToHom _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl) _ _)
  map_comp φ ψ := Subtype.ext (changedMap_comp φ.1 ψ.1 _ _ _ (by
    change eqToHom _ ≫ (unitInsertion.{u + 1} n).toBaseOperation.map
      (𝟙 (unitSingle.{u + 1} n).longAvoiding.obj) ≫ eqToHom _ =
      CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1})
        (eqToHom _ ≫ _ ≫ eqToHom _) (eqToHom _ ≫ _ ≫ eqToHom _)
    simp) _ _ _ _ _ _)
  w := rfl

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

variable (n) in
/-- **On chains on the curve the map of prestacks is this functor.** -/
theorem curveInclusion_comp_trivialFibreMap :
    (curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (projectionOperation.{u} n)).comp
          (trivialFibreMap χ hχ n hG) =
      (modifiedFunctor L n).comp (curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (UnitLocus.actingOperation.{u} n)) :=
  rfl

end LanglandsTheory

end
