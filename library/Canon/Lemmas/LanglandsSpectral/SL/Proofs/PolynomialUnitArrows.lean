import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PolynomialUnitComparison
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.VariablesUniversal
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebrasForget

/-!
# Polynomial algebras among the modules and their unit modules

The algebra objects of polynomial algebras over the ground ring map to the polynomial algebras
as algebras over themselves by arrows whose underlying maps of complexes are
quasi-isomorphisms, and the variables, followed by them, are universal arrows to the algebras as
modules over themselves (Lurie, *Spectral algebraic geometry*, proof of Proposition 25.1.2.2).

## Main definitions and results

* `LanglandsSpectral.variablesObject`: the variables.
* `LanglandsSpectral.unitAlgebras_forget_eq_unitObjects`: forgetting the algebra structure.
* `LanglandsSpectral.exists_polynomialUnitArrows`: the arrows.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [Field k]

/-- The module on the variables of a polynomial algebra, among the single modules. -/
def variablesObject [CharZero k] (R : PolynomialAlgebraCat k) :
    (singleModules k : SSet.{u + 1}) _⦋0⦌ :=
  (toModuleObjects k).app _ (CoherentNerve.vertexOf (show (singleTuples k).Obj from
    ⟨groundSemifree k, moduleComplex (variablesModule R)⟩))

/-- The underlying module of an algebra in the family. -/
theorem algebraFamilyForget_eq :
    algebraFamilyForget k = lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ algebraTuples k := by
  ext d x
  rfl

/-- The algebras over themselves, forgetting the algebra structure, are the unit modules. -/
theorem unitAlgebras_forget_eq_unitObjects [Algebra ℚ k] :
    unitAlgebras k ≫ algebraFamilyForget k = unitObjectsSection k ≫
      (InfinityCat.underlying (moduleFamilyToNFin k)).ι := by
  rw [unitAlgebras_comp_forget, unitObjectsSection, Subcomplex.lift_ι]
  ext d T
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  symm
  refine UnitPower.eq_levelHom _ _ ?_ ?_ fun j i => ?_
  · rfl
  · rfl
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (unitLevelHom_toFun _ _ _).trans ?_
    refine (congrArg (fun v => sectionUnitMap _ _ _ v) (congrArg DGModule.Homog.val
      (genTuple_of_mem i (Koszul.mem_fibre.2 rfl)))).trans ?_
    exact unitMap_gen _ _ _ _

variable {k}

/-- The complex of a polynomial algebra to the algebra as a module over itself. -/
def comparisonPair (a : PolynomialAlgebraCat k) :
    (⟨groundSemifree k, algebraComplex ((polynomialToCommAlg k).obj a)⟩ : SemifreePair k) ⟶
      ⟨polynomialDGAlgebra k a.arity, SemifreeModule.unit _⟩ :=
  DGModuleOver.homMk
    (X := ⟨_, (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule⟩)
    (Y := ⟨_, (SemifreeModule.unit (polynomialDGAlgebra k a.arity).1.obj).toDGModule⟩)
    (fromGround (polynomialDGAlgebra k a.arity).1).hom (coordsToMultiples a)
    (coordsToMultiples_smul a) coordsToMultiples_mem (coordsToMultiples_d a)

/-- The comparison at the set with one element is the map of that map of pairs. -/
theorem comparison_app_eq_pair (a : PolynomialAlgebraCat k) :
    (polynomialComparison k).app (a, FinPtd.of.{u + 1} 1) =
      (SemifreePair.toTuples k ⋙ tupleConstantForms k).map (comparisonPair a) :=
  rfl

/-- The complex of a polynomial algebra is the algebra, placed in degree zero. -/
theorem quasiIsomorphisms_comparisonPair (a : PolynomialAlgebraCat k) :
    DGModule.quasiIsomorphisms (groundSemifree k).1.obj
      (DGModuleOver.Hom.map (comparisonPair a)) := by
  let A := (polynomialToCommAlg k).obj a
  refine DGModule.quasiIsomorphisms_of_bijective ⟨fun x y h => ?_, fun y => ?_⟩ fun n y hy => ?_
  · exact (toCoords_ofCoords A x).symm.trans ((congrArg (toCoords A)
      (Finsupp.single_injective PUnit.unit h)).trans (toCoords_ofCoords A y))
  · let v : PUnit.{u + 1} →₀ a.Ring := y
    exact ⟨toCoords A (v PUnit.unit), (congrArg (Finsupp.single PUnit.unit)
      (ofCoords_toCoords A _)).trans (Finsupp.unique_single v).symm⟩
  · let v : PUnit.{u + 1} →₀ a.Ring := y
    refine ⟨toCoords A (v PUnit.unit), ?_, (congrArg (Finsupp.single PUnit.unit)
      (ofCoords_toCoords A _)).trans (Finsupp.unique_single v).symm⟩
    by_cases hn : n = 0
    · subst hn
      exact toCoords_mem A _
    · have h0 : v PUnit.unit = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k)
        (show n - 0 ≠ 0 by simpa using hn) (hy PUnit.unit)
      rw [h0]
      exact (_root_.map_zero (toCoords A)).symm ▸ zero_mem _

variable [CharZero k] [Algebra ℚ k]

omit [CharZero k] [Algebra ℚ k] in
/-- The arrows at one polynomial algebra are the comparison. -/
theorem forget_homotopyTrace
    {θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hθ : NFin.{u + 1} ◁ θ ≫ algebraTuples k = comparisonTuples k)
    (a : PolynomialAlgebraCat k) :
    (algebraFamilyForget k).app _ (homotopyTrace θ (nerveEquiv.symm (AsSmall.up.obj a))) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((polynomialComparison k).app (a, FinPtd.of.{u + 1} 1))) := by
  let x : (NFin.{u + 1} ⊗ (smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1]) : SSet.{u + 1}) _⦋1⦌ :=
    ((NFin.{u + 1}).σ 0 (NFin.pt 1),
      ((smallNerve.{u} (PolynomialAlgebraCat k)).σ 0 (nerveEquiv.symm (AsSmall.up.obj a)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  have h : (algebraFamilyForget k).app _ (homotopyTrace θ (nerveEquiv.symm (AsSmall.up.obj a))) =
      (comparisonTuples k).app _ x := by
    rw [← hθ, algebraFamilyForget_eq]
    rfl
  refine h.trans (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (comparisonFunctor_map_zero_one (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    (𝟙 (a, FinPtd.of.{u + 1} 1))).trans ?_
  exact (congrArg (_ ≫ ·) ((polynomialTarget k).map_id _)).trans (Category.comp_id _)

/-- **Polynomial algebras map to their unit modules by quasi-isomorphisms, and their variables
are universal arrows.** -/
theorem exists_polynomialUnitArrows (k : Type u) [Field k] [CharZero k] [Algebra ℚ k] :
    ∃ θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1}),
      NFin.{u + 1} ◁ (ι₀ ≫ θ) ≫ algebraTuples k =
        NFin.{u + 1} ◁ polynomialIncl k ≫ algebraDiagramLift k ≫ (connectiveVect k).ι ≫
          (Mod (algebraVertex (groundSemifree k))).ι ∧
      ι₀ ≫ θ ≫ algebraFamilyProj k = SSet.const (algebraVertex (groundSemifree k)) ∧
      ι₁ ≫ θ = polynomialYoneda k ≫ unitAlgebras k ∧
      (∀ a, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace θ a))) ∧
      ∀ R : PolynomialAlgebraCat k, ∃ (g : Edge (variablesObject k R)
          ((unitObjectsSection k).app _
            ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))
        (σ : (moduleFamily k : SSet.{u + 1}) _⦋2⦌),
        IsUniversalArrow (unitObjectsSection k) g ∧
        (moduleFamily k : SSet.{u + 1}).δ 2 σ =
          ((InfinityCat.underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι ≫
            (Mod (algebraVertex (groundSemifree k))).ι).app _ (variablesEdge R).edge ∧
        (moduleFamily k : SSet.{u + 1}).δ 0 σ =
          (algebraFamilyForget k).app _
            (homotopyTrace θ (nerveEquiv.symm (AsSmall.up.obj R))) ∧
        (moduleFamily k : SSet.{u + 1}).δ 1 σ = g.edge.1 := by
  obtain ⟨θ, hθ, hp, h₁⟩ := exists_polynomialUnitComparison k
  refine ⟨θ, ?_, hp, h₁, fun x => ?_, fun R => ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hθ, comparisonTuples_zero]
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨a, rfl⟩ : ∃ a : PolynomialAlgebraCat k, AsSmall.up.obj a = x :=
      ⟨AsSmall.down.obj x, rfl⟩
    rw [forget_homotopyTrace hθ, comparison_app_eq_pair]
    exact (SemifreePair.isQuasiIsoEdge_edge_iff (comparisonPair a)).2
      (quasiIsomorphisms_comparisonPair a)
  let v : (show (moduleTuples k).Obj from
      oneTuple (groundSemifree k) (moduleComplex (variablesModule R))) ⟶
        (polynomialSource k).obj (R, FinPtd.of.{u + 1} 1) :=
    (constantFormsFunctor (groundSemifree k)).map (moduleHomTuple (variablesMap R))
  let τ := (polynomialComparison k).app (R, FinPtd.of.{u + 1} 1)
  let σ := (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ v τ)
  obtain ⟨g, hg, hge⟩ := exists_isUniversalArrow_variables R (variablesObject k R)
    (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _)
  have hd : ∀ i : Fin 3, (moduleFamily k : SSet.{u + 1}).δ i σ =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        ((nerve (moduleTuples k).Obj).δ i (ComposableArrows.mk₂ v τ)) :=
    fun i => (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) i _).symm
  have hP : (polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)) =
      CoherentNerve.vertexOf (polynomialSemifree R) :=
    CoherentNerve.eq_vertexOf_obj _
  rw [hP]
  refine ⟨g, σ, hg, ?_, ?_, ?_⟩
  · rw [hd, nerve.δ₂_mk₂_eq]
    refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) (?_ : _ =
      (nerveMap (moduleOperators k ⋙ constantFormsFunctor (groundSemifree k))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (variablesMap R)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [hd, nerve.δ₀_mk₂_eq, forget_homotopyTrace hθ]
  · rw [hd, nerve.δ₁_mk₂_eq, hge]
    rfl

end LanglandsSpectral
