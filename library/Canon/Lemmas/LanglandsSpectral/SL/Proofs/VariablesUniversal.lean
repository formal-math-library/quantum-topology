import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.VariablesEdge
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.GroundMapsAffineLine
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.UnitUniversal
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.LanglandsSpectral.SL.PolynomialPowers
import Canon.Lemmas.LanglandsSpectral.SL.SingleModuleNerve

/-!
# The variables of a polynomial algebra are a universal arrow to the unit modules

The inclusion of the module on the variables in a polynomial algebra, read in the algebra as a
module over itself, is universal among the maps from that module over the ground ring to the
algebras as modules over themselves: a simplex of such maps to `S` is a tuple of cycles of
degree zero of `S` with forms, that is, a simplex of maps out of the polynomial algebra (Lurie,
*Higher algebra*, Proposition 3.1.3.13).

## Main results

* `LanglandsSpectral.isUniversalHom_variables`: on strict mapping objects.
* `LanglandsSpectral.exists_isUniversalArrow_variables`: in the coherent nerve.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialCategory SSet DerivedGeometry InfinityCat
open CoherentNerve (sComp constSimplex)
open DerivedGeometry.Koszul (fibre crossing_id_eq_zero)

noncomputable section

namespace LanglandsSpectral

open CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The precomposed edge of a morphism is the image of the morphism. -/
theorem precomposedEdge_eq_ofNerve {W m : C} (ξ : W ⟶ m) :
    precomposedEdge ξ = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ ξ) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  have hij : i ≤ j := SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)
  refine (BottomAction.functor_sigma _ _ i j ((thr.{v, max u v}
    (𝟙 (Δ[1] : SSet.{max u v})) (SSet.yonedaEquiv (𝟙 _))).monotone hij) w).trans ?_
  let θ : ULift.{v} (Fin 2) →o ULift.{v} (Fin 1) :=
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap
  have hw := fun (a b : ULift.{v} (Fin 2)) (v' : (Chains a b).obj d') =>
    vertexOf_sigma m (θ a) (θ b) (Chains.push θ v')
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j
  · refine ((BottomTransfer.self W).sigma_bottomApp_zero rfl rfl _ _ _).trans ?_
    exact congrArg (fun z => (⟨W, W, z⟩ : Σ A B : C, (sHom A B).obj d'))
      (constSimplex_id W d').symm
  · refine ((BottomTransfer.self W).sigma_bottomApp_zero_one rfl rfl _ _ _).trans ?_
    refine congrArg (fun z => (⟨W, m, z⟩ : Σ A B : C, (sHom A B).obj d'))
      ((congrArg (sComp (constSimplex ξ d')) ?_).trans (sComp_id _))
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (hw _ _ w)).2)).2
  · exact absurd hij (by simp [ULift.up_le])
  · refine ((BottomTransfer.self W).sigma_bottomApp_one rfl rfl _ _ _).trans ((hw _ _ w).trans ?_)
    exact congrArg (fun z => (⟨m, m, z⟩ : Σ A B : C, (sHom A B).obj d'))
      (constSimplex_id m d').symm

end LanglandsSpectral

namespace LanglandsSpectral

variable {k : Type u} [Field k]

/-- The variables, followed by the comparison, as a map of tuples with forms. -/
def variablesHom (R : PolynomialAlgebraCat k) :
    (show (moduleTuples k).Obj from
        oneTuple (groundSemifree k) (moduleComplex (variablesModule R))) ⟶
      (show (moduleTuples k).Obj from UnitPower.tuple (polynomialDGAlgebra k R.arity) 1) :=
  (constantFormsFunctor (groundSemifree k)).map (moduleHomTuple (variablesMap R)) ≫
    (polynomialComparison k).app (R, FinPtd.of.{u + 1} 1)

/-- The value of the variables on a generator. -/
theorem variablesHom_genTuple (R : PolynomialAlgebraCat k) (n : SimplexCategoryᵒᵖ) (j : Fin 1)
    {S : Finset (Fin 1)} (hS : j ∈ S)
    (i : Gens ((oneTuple (groundSemifree k) (moduleComplex (variablesModule R))).levelModule n) S) :
    (((variablesHom R).1.app n).maps j).toFun (genTuple i) =
      Finsupp.single PUnit.unit (((constIncl (polynomialDGAlgebra k R.arity).1).app n).hom.toAlgHom
        ((variablesMap R).hom (Module.Free.chooseBasis k (variablesModule R) (i ⟨j, hS⟩)))) := by
  let V : SemifreeTuple k := oneTuple (groundSemifree k) (moduleComplex (variablesModule R))
  let Y : SemifreeTuple k := UnitPower.tuple (polynomialDGAlgebra k R.arity) 1
  let W : SemifreeTuple k := SemifreeOperators.toTuple (R := groundSemifree k)
    (algebraTuple ((polynomialToCommAlg k).obj R) (FinPtd.of.{u + 1} 1))
  let F₁ : V.toModuleTuple ⟶ W.toModuleTuple := (moduleHomTuple (variablesMap R)).1
  let τ : W.toModuleTuple ⟶ Y.toModuleTuple := comparisonBase R (FinPtd.of.{u + 1} 1)
  let E : V.level n ⟶ W.level n :=
    levelExtension (R := groundSemifree k) (moduleHomTuple (variablesMap R)) n
  let T : W.level n ⟶ Y.level n := tupleExtension τ n
  have hcomp : V.constants n ≫ (E ≫ T) = F₁ ≫ (τ ≫ Y.constants n) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T)
      (constants_levelExtension (R := groundSemifree k) (moduleHomTuple (variablesMap R)) n)).trans
        ((Category.assoc _ _ _).trans (congrArg (F₁ ≫ ·) (constants_tupleExtension τ n))))
  show ((E ≫ T).maps j).toFun (genTuple i) = _
  refine (congrArg ((E ≫ T).maps j).toFun
    (baseChangeElements_genTuple V.obj ((constIncl V.alg.1).app n).hom (S := S) i).symm).trans ?_
  refine (SemifreeTuple.constants_comp_maps (E ≫ T) j _).symm.trans
    ((congrArg (fun G : V.toModuleTuple ⟶ Y.level n =>
      (G.maps j).toFun (genTuple (M := V.obj) (S := S) i)) hcomp).trans ?_)
  change ((Koszul.crossing _ _ _).negOnePow : ℤ) •
    ((τ ≫ Y.constants n).maps j).toFun (MultilinearMap.values F₁.maps (genTuple i)) = _
  rw [show Koszul.crossing F₁.indexHom _ _ = 0 from crossing_id_eq_zero _ _]
  refine (congrArg (· • _) (congrArg Units.val Int.negOnePow_zero)).trans ((one_zsmul _).trans ?_)
  refine (comparisonBase_constants_maps R (FinPtd.of.{u + 1} 1) n j _).trans ?_
  refine congrArg (fun v => Finsupp.single PUnit.unit
    (((constIncl (polynomialDGAlgebra k R.arity).1).app n).hom.toAlgHom v)) ?_
  refine (moduleOfCoords_toCoords (ModuleCat.of k R.Ring) _).trans ?_
  refine congrArg (variablesMap R).hom ?_
  refine (congrArg (moduleOfCoords (variablesModule R))
    (congrArg DGModule.Homog.val (genTuple_of_mem (M := V.obj) i hS))).trans ?_
  exact Module.Basis.repr_symm_single_one _ _

/-- The variables keep the position. -/
theorem indexHom_variablesHom (R : PolynomialAlgebraCat k) (n : SimplexCategoryᵒᵖ) :
    ((variablesHom R).1.app n).indexHom = 𝟙 _ :=
  (congrArg₂ (· ≫ ·) (levelExtension_indexHom (R := groundSemifree k) _ n)
    (tupleExtension_indexHom _ n)).trans (Category.id_comp _)

variable [Algebra ℚ k] [CharZero k]

/-- The polynomial algebra, as a semifree algebra of the simplicial category. -/
abbrev polynomialSemifree (R : PolynomialAlgebraCat k) : (semifreeAlgebras k).Obj :=
  (polynomialInclusion k).obj R

/-- The variables, as a map of single modules. -/
def variablesSingleHom (R : PolynomialAlgebraCat k) :
    (show (singleTuples k).Obj from ⟨groundSemifree k, moduleComplex (variablesModule R)⟩) ⟶
      (unitSingleFunctor k).obj (polynomialSemifree R) :=
  ⟨(variablesHom R).1, (variablesHom R).2, fun n _ => indexHom_variablesHom R n⟩

omit [Algebra ℚ k] [CharZero k] in
/-- A cycle of degree zero that a simplex of maps gives at a generator. -/
theorem coefficient_mem_zeroCycles {R : PolynomialAlgebraCat k}
    {S : {A : CommDGAlgCat.{u} k // IsSemifree A}} {d : SimplexCategoryᵒᵖ}
    (G : (oneTuple (groundSemifree k) (moduleComplex (variablesModule R))).level d ⟶
      (oneTuple S (SemifreeModule.unit S.1.obj)).level d)
    (b : Module.Free.ChooseBasisIndex k (variablesModule R)) :
    (show PUnit.{u + 1} →₀ ((tensorForms S.1).obj d).obj.carrier from
      (G.maps (0 : Fin 1)).toFun fun a =>
        ((oneTuple (groundSemifree k) (moduleComplex (variablesModule R))).levelModule d a).gen b)
          PUnit.unit ∈
      CommDGAlgCat.zeroCycles ((tensorForms S.1).obj d) := by
  let V := (oneTuple (groundSemifree k) (moduleComplex (variablesModule R)))
  let x : ∀ a, ((V.level d).obj a).Homog := fun a => (V.levelModule d a).gen b
  have hdeg : ∑ a ∈ fibre G.indexHom (0 : Fin 1), (x a).degree = 0 :=
    Finset.sum_eq_zero fun a _ => rfl
  have hm := (G.maps (0 : Fin 1)).mem' x
  rw [hdeg] at hm
  refine ⟨?_, ?_⟩
  · have h := hm PUnit.unit
    exact (congrArg (fun m => _ ∈ ((tensorForms S.1).obj d).obj.deg m) (sub_self (0 : ℤ))).mp h
  · have hd : (((oneTuple S (SemifreeModule.unit S.1.obj)).level d).obj (0 : Fin 1)).d
        ((G.maps (0 : Fin 1)).toFun x) = 0 := by
      refine ((G.maps (0 : Fin 1)).d_apply' x).trans (Finset.sum_eq_zero fun a ha => ?_)
      refine (congrArg (_ • ·) ((G.maps (0 : Fin 1)).toFun_eq_zero ha _ ?_)).trans (smul_zero _)
      refine (congrArg DGModule.Homog.val (Function.update_self a _ _)).trans ?_
      exact (SemifreeModule.d_gen (V.levelModule d a) b).trans
        (Finsupp.ext fun _ => _root_.map_zero ((constIncl (groundSemifree k).1).app d).hom.toAlgHom)
    let A := (tensorForms S.1).obj d
    let v : PUnit.{u + 1} →₀ A.obj.carrier := (G.maps (0 : Fin 1)).toFun x
    let δ : PUnit.{u + 1} → (PUnit.{u + 1} →₀ A.obj.carrier) :=
      ((oneTuple S (SemifreeModule.unit S.1.obj)).levelModule d (0 : Fin 1)).differential
    have hδ : ∀ i, δ i = 0 := fun i => Finsupp.ext fun _ =>
      _root_.map_zero ((constIncl S.1).app d).hom.toAlgHom
    have hv : SemifreeModule.extendD A.obj δ v = 0 := hd
    have hs : v = Finsupp.single PUnit.unit (v PUnit.unit) := Finsupp.unique_single v
    rw [hs, SemifreeModule.extendD_single, hδ, smul_zero, add_zero] at hv
    exact Finsupp.single_eq_zero.1 hv

omit [Algebra ℚ k] in
/-- **The variables are universal on strict mapping objects.** -/
theorem isUniversalHom_variables (R : PolynomialAlgebraCat k) :
    CoherentNerve.IsUniversalHom (unitSingleFunctor k) (variablesSingleHom R) := by
  intro Z d
  let S : {A : CommDGAlgCat.{u} k // IsSemifree A} := Z
  let V := oneTuple (groundSemifree k) (moduleComplex (variablesModule R))
  let point := fun g : (sHom (polynomialSemifree R) Z).obj d =>
    (CommDGAlgCat.degreeZeroCycles.map (g.1.app d (𝟙 d))).hom.comp (tautologicalPoint R d)
  let coeff := fun (F : (sHom (show (singleTuples k).Obj from
      ⟨groundSemifree k, moduleComplex (variablesModule R)⟩) ((unitSingleFunctor k).obj Z)).obj d)
      (b : Module.Free.ChooseBasisIndex k (variablesModule R)) =>
    (show ((cycleAlgebra S.1).obj d : Type u) from
      ⟨_, coefficient_mem_zeroCycles (R := R) (S := S) (F.1.app d (𝟙 d)) b⟩)
  let comp := fun g : (sHom (polynomialSemifree R) Z).obj d =>
    sComp (constSimplex (variablesSingleHom R) d) (((unitSingleFunctor k).map _ Z).app d g)
  have hcomp : ∀ g b, coeff (comp g) b =
      point g ((variablesMap R).hom (Module.Free.chooseBasis k (variablesModule R) b)) := by
    intro g b
    refine Subtype.ext ?_
    let Y := UnitPower.tuple (polynomialDGAlgebra k R.arity) 1
    let ξ : V.level d ⟶ Y.level d := (variablesHom R).1.app d
    let σ : (tensorForms (polynomialDGAlgebra k R.arity).1).obj d ⟶ (tensorForms S.1).obj d :=
      g.1.app d (𝟙 d)
    let L : Y.level d ⟶ (unitTuple S).level d := unitLevelHom (R := polynomialDGAlgebra k R.arity) σ
    let x : ∀ a, ((V.level d).obj a).Homog := fun a => (V.levelModule d a).gen b
    show (show PUnit.{u + 1} →₀ ((tensorForms S.1).obj d).obj.carrier from
      ((ξ ≫ L).maps (0 : Fin 1)).toFun x) PUnit.unit = _
    have h0 : (0 : Fin 1) ∈ fibre ξ.indexHom (0 : Fin 1) :=
      Koszul.mem_fibre.2 (congrFun (indexHom_variablesHom R d) (0 : Fin 1))
    have hξ : (ξ.maps (0 : Fin 1)).toFun x = Finsupp.single PUnit.unit
        (((constIncl (polynomialDGAlgebra k R.arity).1).app d).hom.toAlgHom
          ((variablesMap R).hom (Module.Free.chooseBasis k (variablesModule R) b))) := by
      refine Eq.trans ?_ (variablesHom_genTuple R d (0 : Fin 1) h0 fun _ => b)
      exact (ξ.maps (0 : Fin 1)).congr' fun a ha =>
        (genTuple_of_mem (M := V.levelModule d) (fun _ : fibre ξ.indexHom (0 : Fin 1) => b) ha).symm
    have hc : Koszul.crossing ξ.indexHom (fibre (ξ ≫ L).indexHom (0 : Fin 1))
        (fun a => (x a).degree) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => by
        simp [show (x a).degree = 0 from rfl]
    have hv : ((ξ ≫ L).maps (0 : Fin 1)).toFun x =
        sectionUnitMap ((constIncl (polynomialDGAlgebra k R.arity).1).app d).hom
          ((constIncl S.1).app d).hom σ.hom ((ξ.maps (0 : Fin 1)).toFun x) := by
      change ((Koszul.crossing _ _ _).negOnePow : ℤ) • _ = _
      exact ((congrArg (fun c : ℤ => (c.negOnePow : ℤ) • _) hc).trans
        (congrArg (· • _) (congrArg Units.val Int.negOnePow_zero))).trans (one_zsmul _)
    rw [hv, hξ]
    refine (congrArg (fun v : PUnit.{u + 1} →₀ _ => v PUnit.unit)
      (Finsupp.mapRange_single (hf := _root_.map_zero _))).trans Finsupp.single_eq_same
  have hext : ∀ F F', (∀ b, coeff F b = coeff F' b) → F = F' := by
    intro F F' h
    have hA : ∀ (ψ ψ' : (mapsUnderForms (groundSemifree k).1 S.1 : SSet.{u}).obj d), ψ = ψ' :=
      fun ψ ψ' => (mapsUnderFormsEquiv (groundSemifree k).1 S.1 d).injective
        (groundAlgebra_hom_ext _ _)
    have hA' : (algebraPart V (oneTuple S (SemifreeModule.unit S.1.obj))).app d F.1 =
        (algebraPart V (oneTuple S (SemifreeModule.unit S.1.obj))).app d F'.1 :=
      congrArg Subtype.val (hA ⟨_, F.2.1⟩ ⟨_, F'.2.1⟩)
    refine Subtype.ext (tupleSimplex_ext (X := V) (Y := oneTuple S (SemifreeModule.unit S.1.obj))
      hA' ?_)
    refine V.hom_ext_gen (congrArg (fun H => H.app d (𝟙 d)) hA')
      ((F.2.2 d _).trans (F'.2.2 d _).symm)
      fun j i => ?_
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h0 : (0 : Fin 1) ∈ fibre (F.1.app d (𝟙 d)).indexHom (0 : Fin 1) :=
      Koszul.mem_fibre.2 (congrFun (F.2.2 d _) (0 : Fin 1))
    have hx : ∀ a ∈ fibre (F.1.app d (𝟙 d)).indexHom (0 : Fin 1),
        genTuple (M := V.levelModule d) i a =
        (V.levelModule d a).gen (i ⟨0, h0⟩) := fun a ha => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact genTuple_of_mem i ha
    refine ((((F.1.app d (𝟙 d)).maps (0 : Fin 1)).congr' hx).trans ?_).trans
      (((F'.1.app d (𝟙 d)).maps (0 : Fin 1)).congr' fun a ha => hx a (Koszul.mem_fibre.2
        ((congrFun ((F.2.2 d (𝟙 d)).trans (F'.2.2 d (𝟙 d)).symm) a).trans
          (Koszul.mem_fibre.1 ha)))).symm
    refine Finsupp.ext fun l => ?_
    exact congrArg Subtype.val (h (i ⟨0, h0⟩))
  refine ⟨fun g g' e => ?_, fun F => ?_⟩
  · rw [← simplexOfPoint_postcomp (a := R) g, ← simplexOfPoint_postcomp (a := R) g']
    refine congrArg simplexOfPoint (MvPolynomial.algHom_ext fun i => ?_)
    have h : (point g).toLinearMap.comp (variablesMap R).hom =
        (point g').toLinearMap.comp (variablesMap R).hom :=
      (Module.Free.chooseBasis k (variablesModule R)).ext fun b =>
        (hcomp g b).symm.trans ((congrArg (fun F => coeff F b) e).trans (hcomp g' b))
    have hi : point g ((variablesMap R).hom (Pi.basisFun k (Fin R.arity) i)) =
        point g' ((variablesMap R).hom (Pi.basisFun k (Fin R.arity) i)) :=
      LinearMap.congr_fun h (Pi.basisFun k (Fin R.arity) i)
    exact (congrArg (point g) (variablesMap_basisFun R i)).symm.trans
      (hi.trans (congrArg (point g') (variablesMap_basisFun R i)))
  · let L := (Module.Free.chooseBasis k (variablesModule R)).constr k (coeff F)
    let x : R.Ring →ₐ[k] (cycleAlgebra S.1).obj d :=
      MvPolynomial.aeval fun i => L (Pi.basisFun k (Fin R.arity) i)
    have hx : point (simplexOfPoint x) = x :=
      (bijective_simplexOfPoint (S := Z) R d).1 (simplexOfPoint_postcomp (simplexOfPoint x))
    refine ⟨simplexOfPoint x, hext _ _ fun b => (hcomp _ b).trans ?_⟩
    rw [hx]
    let B : Module.Basis (Fin R.arity) k (variablesModule R) := Pi.basisFun k (Fin R.arity)
    have h : x.toLinearMap.comp (variablesMap R).hom = L :=
      B.ext fun i => (congrArg x (variablesMap_basisFun R i)).trans (MvPolynomial.aeval_X _ i)
    exact (LinearMap.congr_fun h (Module.Free.chooseBasis k (variablesModule R) b)).trans
      (Module.Basis.constr_basis _ _ _ _)

/-- **The variables give a universal arrow to the algebras as modules over themselves.** -/
theorem exists_isUniversalArrow_variables (R : PolynomialAlgebraCat k)
    (V₀ : (singleModules k : SSet.{u + 1}) _⦋0⦌)
    (hV₀ : V₀.1 = CoherentNerve.vertexOf
      (show (moduleTuples k).Obj from
        oneTuple (groundSemifree k) (moduleComplex (variablesModule R)))) :
    ∃ g : Edge V₀ ((unitObjectsSection k).app _ (CoherentNerve.vertexOf (polynomialSemifree R))),
      IsUniversalArrow (unitObjectsSection k) g ∧
        g.edge.1 = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (variablesHom R)) := by
  have : ∀ P Q : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom P Q) :=
    fun P Q => kanComplex_mapsUnderForms Q.1 P.2
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (singleTuples k).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (singleModules k : SSet.{u + 1}) := quasicategory_moduleObjects
  let ξ := variablesSingleHom R
  let η : SSet.Edge (CoherentNerve.vertexOf
      (show (singleTuples k).Obj from ⟨groundSemifree k, moduleComplex (variablesModule R)⟩))
      ((CoherentNerve.mapOfEnriched (unitSingleFunctor k)).app _
        (CoherentNerve.vertexOf (polynomialSemifree R))) :=
    SSet.Edge.mk (CoherentNerve.precomposedEdge ξ) (CoherentNerve.precomposedEdge_ends ξ).1
      ((CoherentNerve.precomposedEdge_ends ξ).2.trans (CoherentNerve.eq_vertexOf_obj
        ((CoherentNerve.mapOfEnriched (unitSingleFunctor k)).app _
          (CoherentNerve.vertexOf (polynomialSemifree R)))).symm)
  have hu : IsUniversalArrow (CoherentNerve.mapOfEnriched (unitSingleFunctor k)) η := by
    refine isUniversalArrow_mapOfEnriched (unitSingleFunctor k) ξ η rfl fun S => ?_
    have : IsIso (CoherentNerve.liftedMap (unitSingleFunctor k) (polynomialSemifree R) S ≫
        CoherentNerve.liftedPrecomp ξ ((unitSingleFunctor k).obj S)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      refine ⟨fun g g' e => ULift.ext _ _
        ((isUniversalHom_variables R S d).1 (congrArg ULift.down e)), fun b => ?_⟩
      obtain ⟨g, hg⟩ := (isUniversalHom_variables R S d).2 b.down
      exact ⟨ULift.up g, ULift.ext _ _ hg⟩
    exact Canon.IsWeakEquivalence.of_isIso _
  have hX : (toModuleObjects k).app _ (CoherentNerve.vertexOf
      (show (singleTuples k).Obj from
        ⟨groundSemifree k, moduleComplex (variablesModule R)⟩)) = V₀ :=
    Subtype.ext ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans hV₀.symm)
  let g : Edge V₀ ((unitObjectsSection k).app _ (CoherentNerve.vertexOf (polynomialSemifree R))) :=
    Edge.mk ((toModuleObjects k).app _ η.edge)
      ((η.map (toModuleObjects k)).src_eq.trans hX) (η.map (toModuleObjects k)).tgt_eq
  refine ⟨g, ?_, ?_⟩
  · have h := hu.of_isos (Iso.refl _) (singleNerveIso k)
      (show (Iso.refl _).hom ≫ unitObjectsSection k = _ from (Category.id_comp _).trans
        (unitSingleFunctor_comp k).symm)
      (Edge.mk ((toModuleObjects k).app _ η.edge) (η.map (toModuleObjects k)).src_eq
        (η.map (toModuleObjects k)).tgt_eq) rfl
    exact h.of_endpoints_eq hX rfl g rfl
  · show (CoherentNerve.mapOfEnriched (singleTuplesIncl k)).app _
      (CoherentNerve.precomposedEdge ξ) = _
    rw [precomposedEdge_eq_ofNerve]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched (G := singleTuplesIncl k)) (op ⦋1⦌))
      (ComposableArrows.mk₁ ξ)).trans (congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

end LanglandsSpectral
