/-
The cotangent complex of a polynomial algebra.
-/
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Discrete
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.FurtherNotions.DerivationExamples.ElementPoints
import Canon.Lemmas.FurtherNotions.DerivationExamples.MiddleVertex
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The cotangent complex of a polynomial algebra

A derivation of `k[x₁, …, xₙ]` over `k` whose values at the variables are a basis is the cotangent
complex of `k ⟶ k[x₁, …, xₙ]`: an arrow out of the triangle `k ⟶ R ⟶ R` is a point at `n`
variables of the middle value, and so is a map out of the pair of `R` and the free module.

## Main results

* `DerivedGeometry.isCotangentComplex_of_basis`: derivations with a basis of values.
* `DerivedGeometry.isCotangentComplex_kaehlerDifferential`: the Kähler differentials.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve FurtherTheory.AnimatedEquivalence

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section general

variable {k B M : Type u} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup M] [Module B M]
  [Module k M] (D : Derivation k B M)

/-- The map of a derivation over the ground ring starts at the ground ring. -/
theorem evalAt_zero_discreteDerivationMap :
    (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (discreteDerivationMap k D) = animatedAlgebras.ofAlgebra k := by
  refine Subtype.ext ?_
  rw [discreteDerivationMap, SSet.evalAt_app_diagramVertex]
  exact (congrArg ((shapeDiagram (k := k) D).app (op ⦋0⦌)) (baseTargetEdge_vertex 0)).trans
    (shapeDiagram_vertex D _)

/-- The vertical edge of the middle column. -/
theorem yonedaEquiv_middleColumn :
    SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Prism.collapse.{u + 1}) =
      (ComposableArrows.mk₁ (derivations.arrow (x := .overBase true) (y := .extension)
        (Or.inr Nat.one_lt_two)) :
        (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋1⦌) :=
  Prism.shape_ext fun j => by fin_cases j <;> rfl

/-- The middle column of the diagram of a derivation is the derivation on points. -/
theorem discreteDerivationVertex_middleColumn :
    (SSet.homOfVertex ((derivationData.diagram k).app _
      (discreteDerivationVertex k D).1.1)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Prism.collapse.{u + 1})) =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivationMap (k := k) D)) := by
  rw [yonedaEquiv_middleColumn, show SSet.homOfVertex ((derivationData.diagram k).app _
    (discreteDerivationVertex k D).1.1) = shapeDiagram D from
      SSet.homOfVertex_diagramVertex_eq _, shapeDiagram]
  exact congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The values of a square-zero triangle are animated algebras. -/
theorem exists_ι_eq_evalAt_squareZeroTriangle (Y : (animatedModules k) _⦋0⦌)
    (v : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
    ∃ s, (animatedAlgebras.ι k).app _ s =
      (SSet.evalAt (algebraPresheaves k) v).app _ ((squareZeroTriangle k).app _ Y) := by
  obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 2)).symm.surjective v
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (squareZeroTriangle_vertex k j)
    (op ⦋0⦌)) Y
  fin_cases j
  · exact ⟨(animatedModules.toAlgebra k).app _ Y, h.symm⟩
  · exact ⟨(animatedModules.trivialSquareZero k).app _ Y, h.symm⟩
  · exact ⟨(animatedModules.toAlgebra k).app _ Y, h.symm⟩

/-- Maps out of the triangle of an algebra over the ground ring are maps out of the algebra. -/
theorem isHomotopyEquivalence_mapSpaceMap_topTriangle (Y : (animatedModules k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))
        (SSet.diagramVertex (Cotangent.topTriangle (discreteDerivationMap k D)))
        ((squareZeroTriangle k).app _ Y)) := by
  have hc : ((ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _
      (((pre (SSet.stdSimplex.σ (1 : Fin 2))).app (animatedAlgebras k)).app _
        (discreteDerivationMap k D)) =
        SSet.diagramVertex (Cotangent.topTriangle (discreteDerivationMap k D)) := by
    rw [← Cotangent.mapTriangle_app, Cotangent.mapTriangle, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, ← (pre (SSet.stdSimplex.σ (1 : Fin 2))).naturality]
    rfl
  exact isHomotopyEquivalence_mapSpaceMap_middle (X := algebraPresheaves k)
    {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} (f := discreteDerivationMap k D)
    (evalAt_zero_discreteDerivationMap D ▸ animatedAlgebras.isStronglyInitial_ofAlgebra) hc
    (exists_ι_eq_evalAt_squareZeroTriangle Y)

end general

section polynomial

variable {k : Type u} [CommRing k] {n : ℕ} {M : Type u} [AddCommGroup M]
  [Module (MvPolynomial (Fin n) k) M]

variable (k n M) in
/-- The variables, as a point of the algebra of the pair at `n` variables. -/
def variablesPair : ((PolynomialModuleCat.zeroModule k).op ⋙
    PolynomialModuleCat.points (MvPolynomial (Fin n) k) M).obj
      (op (⟨n⟩ : PolynomialAlgebraCat k)) :=
  ((AlgHom.id k (MvPolynomial (Fin n) k), Fin.elim0) :
    (MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) × (Fin 0 → M))

/-- The variables represent the algebra of the pair. -/
theorem bijective_variablesPair (y : (PolynomialAlgebraCat k)ᵒᵖ) :
    Function.Bijective fun g : op (⟨n⟩ : PolynomialAlgebraCat k) ⟶ y =>
      ((PolynomialModuleCat.zeroModule k).op ⋙
        PolynomialModuleCat.points (MvPolynomial (Fin n) k) M).map g (variablesPair k n M) := by
  refine ⟨fun g g' h => Quiver.Hom.unop_inj ?_, fun x => ?_⟩
  · have h' : (AlgHom.id k (MvPolynomial (Fin n) k)).comp g.unop =
        (AlgHom.id k (MvPolynomial (Fin n) k)).comp g'.unop := congrArg Prod.fst h
    exact h'
  · refine ⟨Quiver.Hom.op (show y.unop ⟶ (⟨n⟩ : PolynomialAlgebraCat k) from x.1), ?_⟩
    exact Prod.ext (AlgHom.id_comp _) (funext fun i : Fin 0 => i.elim0)

variable [Module k M] (D : Derivation k (MvPolynomial (Fin n) k) M)

/-- The values of the derivation at the variables represent the pair, when they are a basis. -/
theorem bijective_derivationMap_variablesPair (b : Module.Basis (Fin n) (MvPolynomial (Fin n) k) M)
    (hb : ∀ i, D (MvPolynomial.X i) = b i) (y : (PolynomialModuleCat k)ᵒᵖ) :
    Function.Bijective fun g : op ((PolynomialModuleCat.differentials k).obj ⟨n⟩) ⟶ y =>
      (PolynomialModuleCat.points (MvPolynomial (Fin n) k) M).map g
        ((derivationMap (k := k) D).app (op (⟨n⟩ : PolynomialAlgebraCat k))
          (variablesPair k n M)) := by
  let R := MvPolynomial (Fin n) k
  have hval : ∀ (g : y.unop ⟶ (PolynomialModuleCat.differentials k).obj ⟨n⟩) i,
      (∑ j : Fin n, (AlgHom.id k R) (g.matrix i j) • D ((AlgHom.id k R) (MvPolynomial.X j))) =
        b.equivFun.symm (g.matrix i) := by
    intro g i
    exact (Finset.sum_congr rfl fun j _ => congrArg ((show R from g.matrix i j) • ·) (hb j)).trans
      (b.equivFun_symm_apply (g.matrix i)).symm
  refine ⟨fun g g' h => Quiver.Hom.unop_inj ?_, fun x => ?_⟩
  · refine PolynomialModuleCat.hom_ext ?_ (funext fun i => b.equivFun.symm.injective ?_)
    · have h' : (AlgHom.id k R).comp g.unop.algebraMap = (AlgHom.id k R).comp g'.unop.algebraMap :=
        congrArg Prod.fst h
      exact h'
    · exact (hval g.unop i).symm.trans ((congrFun (congrArg Prod.snd h) i).trans (hval g'.unop i))
  · let g : y.unop ⟶ (PolynomialModuleCat.differentials k).obj ⟨n⟩ :=
      ⟨x.1, fun i => b.equivFun (x.2 i)⟩
    exact ⟨g.op, Prod.ext (AlgHom.id_comp _) (funext fun i =>
      (hval g i).trans (b.equivFun.symm_apply_apply _))⟩

/-- **The arrow of the derivation is universal** when its values at the variables are a basis. -/
theorem isUniversalArrow_squareZeroTriangle
    (b : Module.Basis (Fin n) (MvPolynomial (Fin n) k) M)
    (hb : ∀ i, D (MvPolynomial.X i) = b i)
    (e : SSet.Edge (SSet.diagramVertex (Cotangent.topTriangle (discreteDerivationMap k D)))
      ((squareZeroTriangle k).app _ (animatedModules.ofModule (MvPolynomial (Fin n) k) M)))
    (he : (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ e.edge =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivationMap (k := k) D))) :
    IsUniversalArrow (squareZeroTriangle k) e := by
  let R := MvPolynomial (Fin n) k
  let a : PolynomialAlgebraCat k := ⟨n⟩
  let P := (PolynomialModuleCat.differentials k).obj a
  let ev₁ := SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))
  let evn := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)
  refine IsUniversalArrow.of_map_of_isHomotopyEquivalence (H := ev₁)
    (isHomotopyEquivalence_mapSpaceMap_topTriangle D) ?_
  have hx : ev₁.app _ (SSet.diagramVertex (Cotangent.topTriangle (discreteDerivationMap k D))) =
      SSet.diagramVertex (spacesOfFunctor (((PolynomialModuleCat.zeroModule k).op ⋙
        PolynomialModuleCat.points R M) ⋙ discreteKanComplex)) :=
    eq_of_edge_eq_discretePresheaves _ (e.map ev₁) he
  obtain ⟨ξ, hξ⟩ := exists_edge_elementSimplex _ a (variablesPair k n M) hx
  have hΦ : (squareZeroTriangle k ≫ ev₁) ≫ evn =
      animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex P) := by
    rw [Category.assoc, reassoc_of% squareZeroTriangle_vertex k 1]
    refine congrArg (animatedModules.ι k ≫ ·) ((SSet.pre_app_comp_evalAt _ _ _).trans
      (congrArg (SSet.evalAt _) ?_))
    exact ComposableArrows.ext₀ rfl
  -- the point of the pair
  let t := (derivationMap (k := k) D).app (op a) (variablesPair k n M)
  obtain ⟨η, hη⟩ := exists_edge_elementSimplex (PolynomialModuleCat.points R M) P t
    (x := (animatedModules.ι k).app _ (animatedModules.ofModule R M)) rfl
  have hηu := isUniversalArrow_elementSimplex (PolynomialModuleCat.points R M) P
    (fun _ => ⟨⟨MvPolynomial.aeval 0, 0⟩⟩) t (bijective_derivationMap_variablesPair D b hb) rfl η hη
  have key : ∀ Φ : animatedModules k ⟶ SSet.infinityCategoryOfSpaces.{u},
      Φ = animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex P) →
      ∃ η' : SSet.Edge oneElement.{u} (Φ.app _ (animatedModules.ofModule R M)),
        η'.edge = elementSimplex t ∧ IsUniversalArrow Φ η' := by
    rintro _ rfl
    exact ⟨η, hη, hηu.precomp_of_isHomotopyEquivalence
      (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) _)⟩
  obtain ⟨η', hη', hu⟩ := key _ hΦ
  obtain ⟨s⟩ := nonempty_compStruct_elementSimplex ((derivationMap (k := k) D).app (op a))
    (variablesPair k n M) (e₂ := (e.map ev₁).map evn) hξ
    ((congrArg (evn.app _) he).trans (evalAt_app_discretePresheaves_edge _ a)) hη'
  exact (isUniversalArrow_elementSimplex _ a
    (fun b => ⟨show b.Ring →ₐ[k] a.Ring from MvPolynomial.aeval 0⟩) (variablesPair k n M)
    bijective_variablesPair hx ξ hξ).of_comp_of_compStruct hu s

/-- **The cotangent complex of a polynomial algebra.**  A derivation of `k[x₁, …, xₙ]` over `k`
whose values at the variables are a basis of its module is the cotangent complex of
`k ⟶ k[x₁, …, xₙ]`. -/
theorem isCotangentComplex_of_basis (b : Module.Basis (Fin n) (MvPolynomial (Fin n) k) M)
    (hb : ∀ i, D (MvPolynomial.X i) = b i) :
    IsCotangentComplex (k := k) (discreteDerivationMap k D) (discreteDerivationVertex k D) := by
  let f := discreteDerivationMap k D
  let d := discreteDerivationVertex k D
  obtain ⟨R, -, hR⟩ := Cotangent.exists_toTrianglesUnder f
  obtain ⟨e, he, hev, -⟩ := Cotangent.exists_derivationArrow hR d
  have hu : IsUniversalArrow (squareZeroTriangle k) e :=
    isUniversalArrow_squareZeroTriangle D b hb e
      ((hev 1).trans (discreteDerivationVertex_middleColumn D))
  -- the derivation is initial and rigid
  let g : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm d
  obtain ⟨r, hr, hrp, hrd⟩ := Cotangent.exists_rigid_of_derivation g
  have hgR : g ≫ R = r := Cotangent.trianglesUnder_ext ((hR g).1.trans hrp.symm)
    ((hR g).2.trans hrd.symm)
  have hd : SSet.yonedaEquiv r = R.app _ d := by
    rw [← hgR, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have key := Cotangent.isCotangentComplex_of_rigid hr
    (hd.symm ▸ he ▸ underObjects.isStronglyInitial_of_isUniversalArrow hu) (g := g) hrp.symm (by
      rw [hrd, ← comp_whiskerRight_assoc, Prism.expand_collapse, id_whiskerRight,
        Category.id_comp])
  rwa [Equiv.apply_symm_apply] at key

variable (k n) in
/-- The Kähler differentials are the cotangent complex of a polynomial algebra. -/
theorem isCotangentComplex_kaehlerDifferential :
    IsCotangentComplex (k := k)
      (discreteDerivationMap k (KaehlerDifferential.D k (MvPolynomial (Fin n) k)))
      (discreteDerivationVertex k (KaehlerDifferential.D k (MvPolynomial (Fin n) k))) :=
  isCotangentComplex_of_basis _ (KaehlerDifferential.mvPolynomialBasis k (Fin n)) fun i =>
    (KaehlerDifferential.mvPolynomialBasis_apply k (Fin n) i).symm

end polynomial

end DerivedGeometry
