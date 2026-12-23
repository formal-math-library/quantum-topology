/-
The identity monad is not the algebra of the Fibonacci category.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeComposite
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.IdentityMonad
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.RankOne
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.Nondegenerate
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.RigidBilinear

/-!
# The identity monad is not the algebra of the Fibonacci category

* `FurtherNotions.FusionAlgebraExample.not_isFusionAlgebra_constDiagram`: the identity monad is not the
  algebra of a fusion category with the Fibonacci rules.
* `FurtherNotions.FusionAlgebraExample.exists_isFusionCat_fibonacci`: there is such a fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial HigherCat HigherFusion
  TensorCat FusionFieldTheory.Dualizable FSymbol.Fibonacci

noncomputable section

namespace FurtherNotions.FusionAlgebraExample

variable {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- A regular module is free of rank one. -/
theorem exists_isEquivalence_actionLeft {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ}
    (hM : IsRegularModule M) :
    ∃ m : M.carrier, (MonoidalRightAction.actionLeft Φ.carrier m).IsEquivalence := by
  obtain ⟨e, he, hE, -⟩ := hM
  let m := e.objPreimage (𝟙_ Φ.carrier)
  let i : MonoidalRightAction.actionLeft Φ.carrier m ⋙ e ≅ 𝟭 Φ.carrier :=
    (actionLeftImageIso e m).symm ≪≫ NatIso.ofComponents
      (fun X => whiskerRightIso (e.objObjPreimageIso _) X ≪≫ λ_ X) fun {X Y} f => by
        change _ ◁ f ≫ (e.objObjPreimageIso (𝟙_ Φ.carrier)).hom ▷ Y ≫ (λ_ Y).hom =
          ((e.objObjPreimageIso (𝟙_ Φ.carrier)).hom ▷ X ≫ (λ_ X).hom) ≫ f
        rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  have := Functor.isEquivalence_of_iso i.symm
  exact ⟨m, Functor.isEquivalence_of_comp_right _ e⟩

/-- If a regular module of `Φ` composes with a bimodule category to the identity of the category
of vector spaces, then `Φ` has no object `t` with `t ⊗ t` the direct sum of the unit and `t`. -/
theorem false_of_composite {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ}
    {N : FinBimodCat ℂ Φ (FinTensorCat.vect ℂ)}
    {Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)} (hM : IsRegularModule M)
    (c : FinBimodCat.Composite M N Q)
    (e : Bicategory.Equivalence Q (FinBimodCat.regular (FinTensorCat.vect ℂ)))
    [HasBinaryBiproducts Φ.carrier]
    {t : Φ.carrier} (b : t ⊗ t ≅ 𝟙_ Φ.carrier ⊞ t) : False := by
  obtain ⟨m, hm⟩ := exists_isEquivalence_actionLeft hM
  have h₁ : (c.functor.functor.obj m).IsEquivalence :=
    isEquivalence_obj_of_free c.isRelativeDeligneProduct N.isFiniteAbelian.abelian
      M.rightAction_bilinear N.leftAction_bilinear m
  have h₂ := FinBimodCat.isEquivalence_of_equivalence e
  have h₃ := (c.functor.isRightExactBilinear.1 m).1
  have h₄ := e.hom.isRightExactLinear.1
  have h₅ : (c.functor.functor.obj m ⋙ e.hom.toFunctor).IsEquivalence := inferInstance
  have h₆ : (c.functor.functor.obj m ⋙ e.hom.toFunctor).Additive := inferInstance
  let E : N.carrier ≌ FGModuleCat ℂ := (c.functor.functor.obj m ⋙ e.hom.toFunctor).asEquivalence
  have : E.functor.Additive := h₆
  exact false_of_action E (fun X => (N.leftAction_bilinear.1 X).1)
    (fun n => (N.leftAction_bilinear.2 n).1) b

/-- The square of the object `L 1` of a fusion category with the Fibonacci rules. -/
theorem nonempty_iso_biprod [IsFusion ℂ Φ.carrier] [HasBinaryBiproducts Φ.carrier]
    {L : Fin 2 → Φ.carrier} (hL : RealisesFusionRules ℂ FusionRules.fibonacci L) :
    Nonempty (L 1 ⊗ L 1 ≅ 𝟙_ Φ.carrier ⊞ L 1) := by
  obtain ⟨i₀, p₀, i₁, p₁, h₀, h₁, h⟩ := FurtherProofs.TVRT.exists_summands_of_fibonacci hL
  have h₀₁ : i₀ ≫ p₁ = 0 := by
    have e : i₀ ≫ (p₀ ≫ i₀ + p₁ ≫ i₁) = i₀ := by rw [h, Category.comp_id]
    rw [Preadditive.comp_add, reassoc_of% h₀, add_eq_left] at e
    rw [← Category.comp_id p₁, ← h₁, reassoc_of% e, zero_comp]
  have h₁₀ : i₁ ≫ p₀ = 0 := by
    have e : i₁ ≫ (p₀ ≫ i₀ + p₁ ≫ i₁) = i₁ := by rw [h, Category.comp_id]
    rw [Preadditive.comp_add, reassoc_of% h₁, add_eq_right] at e
    rw [← Category.comp_id p₀, ← h₀, reassoc_of% e, zero_comp]
  exact ⟨⟨biprod.lift p₀ p₁, biprod.desc i₀ i₁, by rw [biprod.lift_desc, h], by
    ext <;> simp [h₀, h₁, h₀₁, h₁₀]⟩⟩

/-- **The identity monad is not the algebra of a Fibonacci category.** -/
theorem not_isFusionAlgebra_constDiagram {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {E : FusEmbedding C} (hC : IsFullyDualizableCategory C) {L : Fin 2 → Φ.carrier}
    (hL : RealisesFusionRules ℂ FusionRules.fibonacci L) (u : (C.obj (1 : ℕ)).Obj) :
    ¬ E.IsFusionAlgebra Φ (constDiagram monadShape (C.obj (1 : ℕ)) u) := fun h => by
  have := h.1.1
  have := FurtherProofs.TVRT.isFusion_of_realisesFusionRules hL
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Φ.carrier
  have := hasBinaryBiproducts_of_finite_biproducts Φ.carrier
  obtain ⟨M, N, Q, hM, ⟨c⟩, ⟨e⟩⟩ := exists_composite_of_isFusionAlgebra hC h
  obtain ⟨b⟩ := nonempty_iso_biprod hL
  exact false_of_composite hM c e b

/-- There is a fusion category with the Fibonacci rules. -/
theorem exists_isFusionCat_fibonacci : ∃ (Φ : FinTensorCat.{0, 0, 1} ℂ) (L : Fin 2 → Φ.carrier),
    IsFusionCat Φ ∧ RealisesFusionRules ℂ FusionRules.fibonacci L := by
  have hF : IsFusion ℂ (Fib complexDatum) := Fib.isFusion complexDatum
  have : MonoidalPreadditive (Fib complexDatum) := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ (Fib complexDatum) := IsMultitensor.monoidalLinear (k := ℂ)
  let Φ : FinTensorCat.{0, 0, 1} ℂ :=
    { carrier := Fib complexDatum
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ _ hF.rigid
      rigid := hF.rigid }
  have := IsFusion.simple_unit ℂ (Fib complexDatum)
  exact ⟨Φ, Fib.obj complexDatum, ⟨hF.toIsMultifusion, Simple.not_isZero (𝟙_ (Fib complexDatum))⟩,
    Fib.hasFusionRules complexDatum⟩

end FurtherNotions.FusionAlgebraExample
