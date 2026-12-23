import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.LanglandsTheory.ChainSections.TranslatedFrame
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial

/-!
# Multiplication of trivial bundles by a rational point

A rational point `g` of the group multiplies trivial bundles on the left, and this is an
automorphism of each chain of such bundles.  Restriction along it takes the adjoint section of
`g v` to that of `v`.

## Main definitions

* `FurtherNotions.CrossChains.rationalPoint`: a rational point of the group over any base.
* `FurtherNotions.CrossChains.translation`: multiplication of a chain of trivial bundles.

## Main results

* `FurtherNotions.CrossChains.pullback_frameSection_act`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsTheory
  LanglandsTheory.DiscSections
open ClassicalLanglands hiding associatedBundle
open LanglandsStatement.DiscSections (totalMap val_pullback pullback)
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FurtherNotions.CrossChains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A rational point of the group with values in an algebra. -/
abbrev constantPoint (g : H →ₐ[k] k) (A : Type u) [CommRing A] [Algebra k A] :
    WithConv (H →ₐ[k] A) :=
  toConv ((Algebra.ofId k A).comp g)

/-- A rational point of the group over any base. -/
def rationalPoint (g : H →ₐ[k] k) (Y : Over (Spec (CommRingCat.of k))) : Y ⟶ hopfGroup k H :=
  globalPointsEquiv Y (constantPoint g _)

theorem comp_rationalPoint (g : H →ₐ[k] k) {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    f ≫ rationalPoint g Y = rationalPoint g Y' :=
  (comp_globalPointsEquiv f _).trans (congrArg (fun φ => globalPointsEquiv Y' (toConv φ))
    (AlgHom.ext fun _ => (globalMap f).commutes _))

/-- A rational point acts on constant vectors. -/
theorem coefficientTwist_constantPoint (g : H →ₐ[k] k) (A : Type u) [CommRing A] [Algebra k A]
    (V : FDComod.{u, u} k H) (v : V) :
    coefficientTwist V (constantPoint g A) (1 ⊗ₜ v) = 1 ⊗ₜ FDComod.act g.toLinearMap V v := by
  rw [coefficientTwist_tmul, one_smul, FDComod.act_apply]
  generalize V.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul w a => simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

/-- **Multiplication by a rational point `g`** restricts the section of `g v` to that of `v`. -/
theorem pullback_frameSection_act (γ : P.tot ⟶ hopfGroup k H)
    (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H)) {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    {γ' : P'.tot ⟶ hopfGroup k H}
    (hγ' : P'.act ≫ γ' = fst P'.tot (hopfGroup k H) ≫ γ' * snd P'.tot (hopfGroup k H))
    (g : H →ₐ[k] k) (he : e.hom ≫ γ = rationalPoint g _ * γ') (v : adjointComodule k H) :
    pullback f e (frameSection γ hγ (FDComod.act g.toLinearMap _ v)) = frameSection γ' hγ' v := by
  have hγ₁ : P'.act ≫ (e.hom ≫ γ) =
      fst P'.tot (hopfGroup k H) ≫ (e.hom ≫ γ) * snd P'.tot (hopfGroup k H) := by
    rw [he, MonObj.comp_mul, MonObj.comp_mul, hγ', comp_rationalPoint, comp_rationalPoint, mul_assoc]
  refine (pullback_frameSection γ hγ e hγ₁ rfl _).trans (LanglandsStatement.DiscSections.ext ?_)
  have hc : toConv (coordinateMap P' (rationalPoint g P'.tot)) = constantPoint g _ := by
    rw [toConv_coordinateMap, rationalPoint, MulEquiv.symm_apply_apply]
    exact congrArg toConv (AlgHom.ext fun _ => (totalOfGlobal P').commutes _)
  have hi : coordinateInv (e.hom ≫ γ) = coordinateInv γ' * pointInverse (constantPoint g _) :=
    (congrArg pointInverse ((congrArg (fun δ => toConv (coordinateMap P' δ)) he).trans
      (toConv_coordinateMap_mul P' _ _))).trans ((pointInverse_mul_rev _ _).trans
        (congrArg (fun φ => coordinateInv γ' * pointInverse φ) hc))
  rw [val_frameSection, val_frameSection, ← coefficientTwist_constantPoint, hi,
    coefficientTwist_mul, mul_assoc, pointInverse_mul, mul_one]

section Chain

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

open ChainPoint.Sanity (trivialPoint trivialMap functionsTestHom_square)

omit [Algebra.FiniteType k H] in
/-- Multiplication by a rational point commutes with maps of trivial bundles. -/
theorem trivialMap_translateMap_rationalPoint (g : H →ₐ[k] k)
    {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))} {p : Y₂ ⟶ Y₁} {q : Y₁ ⟶ Y₀} {p' : Y₂ ⟶ Y₁'}
    {q' : Y₁' ⟶ Y₀} (e : p ≫ q = p' ≫ q') :
    (trivialMap p).hom ≫ (SatakeTheory.translateMap q (rationalPoint g Y₁)).hom =
      (SatakeTheory.translateMap p' (rationalPoint g Y₂)).hom ≫ (trivialMap q').hom := by
  let G := hopfGroup k H
  rw [← comp_rationalPoint g p]
  change lift (fst Y₂ G ≫ p) (snd Y₂ G) ≫ lift (fst Y₁ G ≫ q) ((fst Y₁ G ≫ _) * snd Y₁ G) =
    lift (fst Y₂ G ≫ p') ((fst Y₂ G ≫ p ≫ _) * snd Y₂ G) ≫ lift (fst Y₁' G ≫ q') (snd Y₁' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, e]

omit [Algebra.FiniteType k H] in
/-- It multiplies the coordinate. -/
theorem translateMap_rationalPoint_snd (g : H →ₐ[k] k) {Y Y' : Over (Spec (CommRingCat.of k))}
    (f : Y' ⟶ Y) : (SatakeTheory.translateMap f (rationalPoint g Y')).hom ≫ snd Y (hopfGroup k H) =
      rationalPoint g (Y' ⊗ hopfGroup k H) * snd Y' (hopfGroup k H) :=
  (lift_snd _ _).trans (congrArg (fun a : Y' ⊗ hopfGroup k H ⟶ hopfGroup k H => a * snd _ _)
    (comp_rationalPoint g _))

/-- Multiplication of a chain of trivial bundles by a rational point. -/
def translation (g : H →ₐ[k] k) {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x) :
    ChainPoint.Hom (trivialPoint (G := hopfGroup k H) ρ x hx) (trivialPoint ρ x hx) where
  operation := 𝟙 ρ
  map := 𝟙 R
  points_eq i := (congrArg x (labelMap_id i).symm).trans ((congrArg (· ≫ x _)
    (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)).symm
  torsor _ := SatakeTheory.translateMap _ (rationalPoint g _)
  naturality h := by
    dsimp only [trivialPoint]
    with_reducible refine trivialMap_translateMap_rationalPoint g ?_
    exact functionsTestHom_square _ _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

end Chain

end FurtherNotions.CrossChains
