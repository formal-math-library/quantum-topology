import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.InfinitesimalTransport
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.ModuleClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.FunctionClasses
import Canon.Lemmas.MainEquivalence.Exponential.ResolvedClasses

/-!
# The module of a sheaf on the line along a function

When a sheaf on the de Rham prestack of the line, pulled back along a function, is the crystal of a
module over the differential operators, its classes of degree zero are those of the module.

## Main results

* `DerivedGeometry.toReduction_cycleClass_eq_functionClass`: the cycles of the class of a function.
* `DerivedGeometry.exists_moduleClasses_comparison`: the comparison of classes.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap pointFunctor pointSpec)
open DerivedGeometry.SmoothCrystals

namespace DerivedGeometry

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]

variable {t : R}

/-- The class of a cycle over a function, up to nilpotents, is the class of the function. -/
theorem toReduction_cycleClass_eq_functionClass
    {z : (finiteTypePoints k R).FullSubcategory}
    (a : CommDGAlgCat.zeroCycles ((finiteTypeModels k R).obj z).1)
    (ha : IsNilpotent (((PointModels.standard k R).aug z.obj).toAlgHom a.1 - z.obj.pt t)) :
    ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.cycleClass ((finiteTypeModels k R).obj z) a) = functionClass t z := by
  have h₂ : RanContractible.cycleClass (resolvedObj k z.obj.alg) a =
      ((resolvedPiZeroIso k).inv.app z.obj.alg).hom
        (((PointModels.standard k R).aug z.obj).toAlgHom a.1) :=
    (ConcreteCategory.congr_hom ((resolvedPiZeroIso k).hom_inv_id_app z.obj.alg)
      (RanContractible.cycleClass (resolvedObj k z.obj.alg) a)).symm.trans
        (congrArg ((resolvedPiZeroIso k).inv.app z.obj.alg).hom
          (resolvedPiZeroIso_cycleClass z.obj.alg a))
  have h₃ : (resolvedReductionIso k).inv.app z.obj.alg =
      (CommAlgCat.nilradicalReduction k).map ((resolvedPiZeroIso k).inv.app z.obj.alg) :=
    Category.id_comp _
  have h₄ : Ideal.Quotient.mk (nilradical z.obj.alg)
      (((PointModels.standard k R).aug z.obj).toAlgHom a.1) =
        Ideal.Quotient.mk (nilradical z.obj.alg) (z.obj.pt t) :=
    Ideal.Quotient.eq.2 (mem_nilradical.2 ha)
  refine (congrArg ((CommAlgCat.toReduction k).app _).hom h₂).trans ?_
  exact (congrArg ((CommAlgCat.nilradicalReduction k).map
    ((resolvedPiZeroIso k).inv.app z.obj.alg)).hom h₄).trans
    (congrArg (fun f => f.hom (Ideal.Quotient.mk (nilradical z.obj.alg) (z.obj.pt t))) h₃.symm)

variable [Algebra.Smooth k R] (t)
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {N : ModuleCat.{u} (differentialOperators k R)}

variable (N) in
/-- The classes of a function, at the algebras of the modules. -/
theorem map_functionClass (hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w),
    (semifreeClasses k).map ((finiteTypeModels k R).map f) (functionClass t z) = functionClass t w)
    {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w) :
    (semifreeClasses k).map (((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).modulePairs N ⋙
      SemifreePair.toAlgebraForms k).map f) (functionClass t z) = functionClass t w :=
  hx f

variable (N) in
/-- The algebra of a module at a point, with the class of a function. -/
abbrev functionPoint (z : (finiteTypePoints k R).FullSubcategory) : (semifreeClasses k).Elements :=
  ⟨(((PointModels.standard k R).modulePairs N).obj ((finiteTypePoints k R).ι.obj z)).alg,
    functionClass t z⟩

/-- The models of the points are the algebras of the pairs with a module. -/
theorem pointAlgebras_eq (Q : PointModels k R) (N : ModuleCat.{u} (differentialOperators k R)) :
    Q.pointAlgebras = nerveMap (Q.modulePairs N ⋙ SemifreePair.toAlgebraForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  rfl

/-- **A sheaf on the line along a function that is the crystal of a module** has the classes of
degree zero of the module. -/
theorem exists_moduleClasses_comparison
    (θ : LeftClass.hoObj ((restrictSchemeDeRham (R := R)
          (𝟙 (pointSpec (affineLine.point k (.of k R) t)))).app _
        ((Prestack.underlyingPullback (deRhamMap (pointFunctor (affineLine k)
          (𝟙 (pointSpec _))))).app _ e)) ≅
      LeftClass.hoObj ((restrictFiniteType k R).app _
        ((PointModels.crystalSections (PointModels.isResolved_standard k R)).app _
          (ComposableArrows.mk₀ (PointModels.singleComplex N))))) :
    ∃ (hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w),
        (semifreeClasses k).map ((finiteTypeModels k R).map f) (functionClass t z) =
          functionClass t w)
      (T : ∀ z : (finiteTypePoints k R).FullSubcategory,
        (classesPair e (functionPoint t N z)).module.toDGModule.homology 0 →ₗ[
            (((PointModels.standard k R).modulePairs N).obj
              ((finiteTypePoints k R).ι.obj z)).alg.1.zeroHomology]
          (((PointModels.standard k R).modulePairs N).obj
            ((finiteTypePoints k R).ι.obj z)).module.toDGModule.homology 0),
      (∀ z, Function.Bijective (T z)) ∧
        ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w) (c),
          T w (classesPush e ((elementsFunctor
              (B := (finiteTypePoints k R).ι ⋙ (PointModels.standard k R).modulePairs N ⋙
                SemifreePair.toAlgebraForms k) (functionClass t)
                  (map_functionClass t N hx)).map f) c) =
            SemifreePair.pushClass (((PointModels.standard k R).modulePairs N).map
              ((finiteTypePoints k R).ι.map f)) (T z c) := by
  let Q := PointModels.standard k R
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ei := isEquivalence_underlyingMap_restrictTo hq (nerveMap (finiteTypePoints k R).ι)
    (comp_whiskerRight _ Q.pointAlgebras NFin.{u + 1}).symm
      (isEquivalence_restrict_finiteTypePoints Q)
  have := Ei.2.1
  obtain ⟨hx, h₀⟩ := exists_restrictSchemeDeRham_pullback_eq (k := k) t e
  obtain ⟨H, hH₀, hH₁, hH, hI⟩ := exists_transformation_of_iso θ
  have hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := congrArg (· ≫ snd _ _) hH
    simp only [Category.assoc, moduleFamilyProj, lift_snd, whiskerRight_snd, SSet.comp_const] at h
    exact h
  have hA : H ≫ moduleFamilyToAlgebra k =
      fst _ _ ≫ nerveMap ((finiteTypePoints k R).ι ⋙ Q.modulePairs N ⋙
        SemifreePair.toAlgebraForms k) ≫ CoherentNerve.ofNerve _ := by
    have h := congrArg (· ≫ fst _ _) hH
    simp only [Category.assoc, moduleFamilyProj, lift_fst, whiskerRight_fst, lift_fst_assoc,
      Category.id_comp] at h
    rw [pointAlgebras_eq _ N] at h
    exact h.trans (congrArg (fst _ _ ≫ ·) (nerveMap_comp_assoc _ _ _).symm)
  have hH₁' : ι₁ ≫ H = nerveMap (finiteTypePoints k R).ι ≫ nerveMap (Q.modulePairs N) ≫
      SemifreePair.toFamily k :=
    hH₁.trans ((homVertexEquiv_underlyingMap_restrictTo _ _ _).trans
      (congrArg (nerveMap (finiteTypePoints k R).ι ≫ ·)
        (PointModels.homVertexEquiv_crystalSections N (PointModels.isResolved_standard k R))))
  have h₀' : ι₀ ≫ H = nerveMap (elementsFunctor
      (B := (finiteTypePoints k R).ι ⋙ Q.modulePairs N ⋙ SemifreePair.toAlgebraForms k)
        (functionClass t) (map_functionClass t N hx)) ≫ classesFamily e :=
    hH₀.trans h₀
  have key := exists_classes_comparison (i := (finiteTypePoints k R).ι) (P := Q.modulePairs N)
    (x := functionClass t) (hx := map_functionClass t N hx) h₀' hH₁' hN hA hI
  exact ⟨hx, key⟩

end DerivedGeometry

end
