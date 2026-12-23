import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterPullback

/-!
# Functions on the bundle of a point over an affine open of the curve

Over an affine open `U` of the curve the functions of the base of a point over `R` are `O(U) ⊗ R`.
The bundle has sections over such an open when `F` has, so there are crossed functions on it.

## Main results

* `LanglandsStatement.baseFunctions`: `O(U) ⊗ R` as functions on the bundle.
* `LanglandsStatement.exists_isCrossed_preimageOpen`: crossed functions over affine opens.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent.Cospan
open PositiveGradedBialgebra AlgebraicGeometry.SplitTorus
open scoped TensorProduct MonObj

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F)

/-- `O(U) ⊗ R` as functions on the bundle of a point over `R`. -/
def baseFunctions (U : C.left.Opens) :
    overSections C.hom U ⊗[k] A.borel.algebra →+* borelFunctions A U :=
  (SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U)).comp
    (show overSections C.hom U ⊗[k] A.borel.algebra →+*
        Γ((C ⊗ affineBase A.borel.algebra).left, preimageOpen A U) from
      (chartCoordinates A.borel.algebra U).toRingHom)

/-- The functions of a pure tensor. -/
theorem baseFunctions_tmul (U : C.left.Opens) (o : overSections C.hom U) (s : A.borel.algebra) :
    baseFunctions A U (o ⊗ₜ s) =
      pullFixed A U (SquareRoot.toTotal C.hom F.proj.left U o) * scalarFunctions A U s := by
  refine Eq.trans ?_
    (congrArg₂ (· * ·) (pullFixed_toTotal A U o) (scalarFunctions_eq_toTotal A U s)).symm
  exact (congrArg (SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U))
    (chartCoordinates_tmul A.borel.algebra U o s)).trans (map_mul _ _ _)

/-- Over an affine open they are distinct. -/
theorem baseFunctions_injective {U : C.left.Opens} (hU : IsAffineOpen U) :
    Function.Injective (baseFunctions A U) :=
  (SquareRoot.app_injective _ A.borel.torsor.proj.left A.borel.torsor.schemeAct
    A.borel.torsor.schemeAct_proj
    (isTorsorAction_of_schemeTorsor A.borel.torsor A.borel.torsor.schemeAct rfl
      A.borel.torsor.schemeAct_proj).existsUnique_toTotal _).comp
    (bijective_chartCoordinates A.borel.algebra hU).1

/-- Over an affine open every function of the base is among them. -/
theorem exists_baseFunctions_eq {U : C.left.Opens} (hU : IsAffineOpen U)
    (z : Γ((C ⊗ affineBase A.borel.algebra).left, preimageOpen A U)) :
    ∃ Q, baseFunctions A U Q = SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U) z :=
  let ⟨Q, hQ⟩ := (bijective_chartCoordinates A.borel.algebra hU).2 z
  ⟨Q, congrArg (SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U)) hQ⟩

/-- They restrict. -/
theorem totalRes_baseFunctions {U V : C.left.Opens} (h : V ≤ U)
    (Q : overSections C.hom U ⊗[k] A.borel.algebra) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) (baseFunctions A U Q) =
      baseFunctions A V ((overMap (𝟙 C.left) (Category.id_comp C.hom) h).toLinearMap.rTensor
        A.borel.algebra Q) := by
  induction Q using TensorProduct.induction_on with
  | zero =>
    exact (congrArg _ (map_zero _)).trans
      ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
  | add a b ha hb =>
    exact (congrArg _ (map_add _ a b)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans ((congrArg _ (map_add _ a b)).trans (map_add _ _ _)).symm))
  | tmul o s =>
    rw [baseFunctions_tmul, LinearMap.rTensor_tmul, baseFunctions_tmul, map_mul,
      totalRes_scalarFunctions A h, totalRes_pullFixed A h]
    congr 2
    exact (SquareRoot.totalRes_toTotal C.hom F.proj.left h o).trans
      (congrArg (SquareRoot.toTotal C.hom F.proj.left V) (overMap_res h o).symm)

variable [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hA hinj hr in
/-- **Crossed functions exist over the affine opens on which `F` has sections.** -/
theorem exists_isCrossed_preimageOpen {α : X} {a : H ⧸ P.borel}
    (ha : Coalgebra.comul (R := k) a =
      r (AddMonoidAlgebra.single α 1) ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    {U : C.left.Opens} (hU : IsAffineOpen U) (σ : openOver U ⟶ F.tot)
    (hσ : σ ≫ F.proj = openι U) :
    ∃ f, A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U) f := by
  have : IsAffineHom (fst C (affineBase A.borel.algebra)).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback C.hom (Spec.map (CommRingCat.ofHom
        (algebraMap k A.borel.algebra)))).flip inferInstance
  have hV : IsAffineOpen (preimageOpen A U) := hU.preimage (fst C (affineBase A.borel.algebra)).left
  let Z := C ⊗ affineBase A.borel.algebra
  obtain ⟨q, hq, -⟩ := openOver_lift U (chartι (C := Z) hV ≫ fst C (affineBase A.borel.algebra))
    (by
      rintro _ ⟨x, rfl⟩
      exact (hV.range_fromSpec.le ⟨x, rfl⟩ :))
  obtain ⟨e, he, -⟩ := BorelTorus.exists_radical_lift hA hinj hr A.fixed
    (A := CurveBridge.chartAlg Z.hom (preimageOpen A U)) (chartι (C := Z) hV) (q ≫ σ)
    ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hσ).trans hq))
  exact A.borel.torsor.exists_crossedFunction (openToChart hV ≫ e)
    ((Category.assoc _ _ _).trans ((congrArg (openToChart hV ≫ ·) he).trans
      (openToChart_chartι hV)))
    ((CoalgHomClass.map_comp_comul_apply r _).symm.trans (by simp))
    ((CoalgHomClass.counit_comp_apply r _).trans (by simp)) ha

end LanglandsStatement
