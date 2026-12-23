import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.Fibre.ClassTransfer
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.LanglandsSatake.PullbackComparison

/-!
# The family of pairs and the classes of its fibres

Over the parameters `S` a module `A` on the windows of `h` gives on the graphs times `S` the
module `L_S A`, the lowest cohomology with supports in the locus `E` of the family of `q^!` of the
direct image of `A` into the windows of `h f`, as the lift `L` does over a point. With a module
`B` on the windows of `f` in the coordinate of its root it gives `K_S = L_S A ⊠ B` on the source of
the family, natural in both. A class on a target moves to a space over it along the inverse
image and a family of classes: so `act` and the pairing `ψ` give the classes of the fibre at the
origin, and the map to pairs with the invariance those of the other fibres.

## Main definitions

* `LanglandsSatake.familyLift`: `L_S`.
* `LanglandsSatake.pairFamilyModule`: `K_S`, for an external product.
* `LanglandsSatake.classTransfer`: classes moved along a map with a family of classes.

## Main results

* `LanglandsSatake.isClosedImmersion_rationalSlice`: the fibres are closed.
* `LanglandsSatake.classTransfer_map`, `LanglandsSatake.classTransfer_gradedPost`: naturality.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement Polynomial ClassicalLanglands.ProperComparison
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient

section Slice

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- **The fibre at a rational point is closed.** -/
theorem isClosedImmersion_rationalSlice (φ : R →ₐ[k] k) (X : Over (Spec (CommRingCat.of k))) :
    IsClosedImmersion (rationalSlice φ X).left := by
  have e : (rationalSlice φ X).left ≫ (prod.fst : X ⨯ baseOver k R ⟶ X).left = 𝟙 X.left := by
    rw [← Over.comp_left, rationalSlice, prod.lift_fst, Over.id_left]
  have : IsSeparated (baseOver k R).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsSeparated (prod.fst : X ⨯ baseOver k R ⟶ X).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  have : IsClosedImmersion ((rationalSlice φ X).left ≫
      (prod.fst : X ⨯ baseOver k R ⟶ X).left) := by
    rw [e]
    infer_instance
  exact IsClosedImmersion.of_comp (f := (rationalSlice φ X).left)
    (g := (prod.fst : X ⨯ baseOver k R ⟶ X).left)

end Slice

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

omit [CharZero k] in
/-- Graphs times the parameters are smooth. -/
theorem smooth_graphAmbient_baseOver (a B : ℕ) :
    Smooth (graphAmbient ρ a B ⨯ baseOver k R).hom :=
  (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.1

omit [CharZero k] in
/-- Windows times the parameters are smooth. -/
theorem smooth_latticeAmbient_baseOver (B : ℕ) :
    Smooth (ρ.latticeAmbient B k ⨯ baseOver k R).hom :=
  (prodVariety (ambientVariety ρ B) (parameterVariety k R)).property.1

omit [CharZero k] in
/-- Graphs times the parameters are quasi-compact. -/
theorem quasiCompact_graphAmbient_baseOver (a B : ℕ) :
    QuasiCompact (graphAmbient ρ a B ⨯ baseOver k R).hom :=
  (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.2.2

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver

variable {N a B : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N) (hf : f.Monic)
  (hfa : f.natDegree = a) (hB : N + a = B)
  (E : TopologicalSpace.Closeds (graphAmbient ρ a B ⨯ baseOver k R).left)

/-- **The lift in a family** `L_S`: the cohomology in degree `-d(a)` of `RΓ_E q^!` of the direct
image into the windows of `h f` of the pullback to the windows of `h` over the parameters. -/
def familyLift : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a B ⨯ baseOver k R)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient B k ⨯ baseOver k R)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a B ⨯ baseOver k R)))
  modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _) ⋙
    pushforwardDModule (familyInclusion ρ hB h f hh hhN hf hfa) ⋙
      DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback (familyLattice ρ B f hf hfa) ⋙
        derivedSupportedSections E (differentialOperatorSheaf (graphAmbient ρ a B ⨯ baseOver k R)) ⋙
          DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))

omit [CharZero k] [Algebra.Smooth k R] in
/-- The parameter moved to the last place. -/
def familySwap {X Z : Over (Spec (CommRingCat.of k))} :
    (X ⨯ Z) ⨯ baseOver k R ⟶ (X ⨯ baseOver k R) ⨯ Z :=
  prod.lift (prod.map prod.fst (𝟙 _)) (prod.fst ≫ prod.snd)

variable (ext : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a B ⨯ baseOver k R)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
      SheafOfModules.{u}
        (differentialOperatorSheaf ((graphAmbient ρ a B ⨯ baseOver k R) ⨯ ρ.latticeAmbient a k)))

/-- **The module of the family of pairs** `K_S (A, B) = L_S A ⊠ B`, natural in both. -/
def pairFamilyModule : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf
        ((graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R)) :=
  familyLift ρ h f hh hhN hf hfa hB E ⋙ ext ⋙
    (Functor.whiskeringRight _ _ _).obj (modulePullback familySwap)

section Transfer

variable {P X : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth X.hom]
  [QuasiCompact P.hom] [QuasiCompact X.hom] (g : P ⟶ X)
  [(modulePullback g).Additive] [(modulePullback g).Linear k]
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {K K' : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (ψ : ∀ n, Ext ((modulePullback g).obj M) K n) (d : ℕ)

/-- **Classes moved along a map with a family of classes**: the inverse image, then the classes of
degree at most `d`. -/
def classTransfer :
    (totalPointPushforward X).obj M →ₗ[k] (totalPointPushforward P).obj K :=
  (classesEquiv P K).symm.toLinearMap ∘ₗ
    totalTransfer k (modulePullback g) (transferPullbackEvalIso g).inv ψ d ∘ₗ
      (classesEquiv X M).toLinearMap

/-- Moving the image of classes under a map is moving them along the preceded family. -/
theorem classTransfer_map (φ : M' ⟶ M) (x : (totalPointPushforward X).obj M') :
    classTransfer g ψ d (((totalPointPushforward X).map φ).hom x) =
      classTransfer g (gradedPre ((modulePullback g).map φ) ψ) d x := by
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, classesEquiv_map,
    totalTransfer_map]

/-- Moving along a family followed by a map is moving followed by the map. -/
theorem classTransfer_gradedPost (η : K ⟶ K') (x : (totalPointPushforward X).obj M) :
    classTransfer g (gradedPost ψ η) d x =
      ((totalPointPushforward P).map η).hom (classTransfer g ψ d x) := by
  refine (classesEquiv P K').injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, classesEquiv_map,
    LinearEquiv.apply_symm_apply, totalTransfer_gradedPost]

end Transfer

end LanglandsSatake

end
