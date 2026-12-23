import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.LanglandsSpectral.LS.BetaNaturality
import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Closed.CurveResidueLift
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause

/-!
# The global nilpotent cone is closed, from classes of deformations

Let the points of the stack of local systems for the bundles with connection over all algebras be
given, with classes of their deformations over fields in the forms on an overlap modulo relations.
The cone is closed when each form over a reduced algebra is the class of a deformation at all
points with values in fields and, with the residue dualities, the cone is read by nilpotency.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.isClosed_nilpotentSupport_of_classes`
* `LanglandsSpectral.isClosed_nilpotentSupport_of_bundleClasses`: at the points of bundles.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement MonoidalCategory
  CartesianMonoidalCategory TensorProduct
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule)
open SSet (hoObj edgeClass)
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {C : ClassicalLanglands.Picard.TwoChartCover X.hom}

variable {X} (C) in
/-- The residue duality of the coadjoint bundle of a local system over a field. -/
abbrev coadjointDuality (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra) :
    A.horizontalSections (coadjointComodule k H) ≃ₗ[A.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A) :=
  localSystemDuality C (adjointComodule k H).dualEvalPairing
    (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing A hA

-- Unifying the maps into split extensions over a general ring is slow.
set_option maxHeartbeats 3200000 in
/-- **The global nilpotent cone is closed**, given classes of deformations at the bundles with
connection. -/
theorem isClosed_nilpotentSupport_of_classes (hG : HopfAlgebra.IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (σ : BundlePoint H X → (localSystems X BG).points _⦋0⦌)
    (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
    (hμ : ∀ {A B : BundlePoint H X} (m : A ⟶ B)
      {v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
      {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ v)).1 →ₐ[k]
        A.toBunPoint.algebra},
      dgPoints.IsEvaluationAlong h θ →
        dgPoints.IsEvaluationAlong (h ≫ μ m) (m.toBunHom.map.hom.comp θ))
    (hpoints : ∀ (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (T : CommAlgCat.{u} k) [IsReduced T]
      (π : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →ₐ[k] T),
      ∃ (A : BundlePoint H X) (e : A.toBunPoint.algebra ≃ₐ[k] T)
        (h : hoObj y.1.1.1 ⟶ hoObj (σ A)),
        dgPoints.IsEvaluationAlong h (e.symm.toAlgHom.comp π))
    (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (σ A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra))
    (hcls : ∀ A hA, IsShiftClass (cls A hA))
    (hforms : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (x : overlapForms C (adjointComodule k H) A),
      ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A),
        ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
          (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A')),
          d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
            (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
              (coordinatewiseMap m.toBunHom.map.hom)
              (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
          ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
            classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x')
    (hiff :
      ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
        {w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
        (_ : Nonempty (SmoothChartAt (localSystems X BG) w)) {a : hoObj w.1.1 ⟶ hoObj (σ A)}
        {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k]
          A.toBunPoint.algebra}
        (_ : dgPoints.IsEvaluationAlong a θ) (_ : Function.Bijective θ)
        (s : A.horizontalSections (coadjointComodule k H))
        (T : chartFunctionals (localSystems X BG) w
          (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
            A.toBunPoint.algebra)),
        (∀ (c : SmoothChartAt (localSystems X BG) w)
          (G : FreeGenerators
            (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ c.chart.1)).1) f
          (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A)),
          d.IsPushforward (chartClass c a)
            (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
              fun _ => (1 : Fin 1 → A.toBunPoint.algebra)) →
            (T.1 c).1 (homClass f) =
              deformationPairing (coadjointDuality C A hA) (cls A hA) 1 d s 0) →
        haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
        (LiesInOnCharts (localSystems X BG) w
          (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
            A.toBunPoint.algebra) (nilpotentSupport X H η) T ↔ A.IsNilpotentSection s))
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (nilpotentSupport X H η y) := by
  have hY := (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
  have hβ : ∀ A hA, IsDeformationPairing (deformationPairing (coadjointDuality C A hA)
      (cls A hA)) := fun A hA =>
    have := finite_horizontalSections A hA (coadjointComodule k H)
    (hcls A hA).isDeformationPairing hA (coadjointDuality C A hA)
  refine isClosed_of_deformations (Y := localSystems X BG) (C := C)
    (N := nilpotentSupport X H η) (isEquivalence_toAnimated k) hY σ μ hμ hpoints
    (fun A hA => deformationPairing (coadjointDuality C A hA) (cls A hA)) hβ ?_
    (coadjointDuality C) ?_ ?_ y
  · exact hiff
  · exact fun A _ g => exists_localSystemDuality_lift C _ _ _ A g
  · exact fun A _ x =>
      exists_deformation_pairing_eq σ μ cls (coadjointDuality C) hforms hμ A x

/-- **The global nilpotent cone is closed**, given classes of deformations at the points of the
bundles with connection over all algebras for every comparison of torsors with the classifying
stack. -/
theorem isClosed_nilpotentSupport_of_bundleClasses (hG : HopfAlgebra.IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hclasses : ∀ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points),
      AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left →
      (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
          ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _) →
      IsComparedBundlePoints ψ ρ hρ f g →
      ∃ cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
        ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (bundlePoint g A) →
          (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
            ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra),
        (∀ A hA, IsShiftClass (cls A hA)) ∧
        (∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
          (x : overlapForms C (adjointComodule k H) A),
          ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra)
              (bundlePoint g A),
            ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
              (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)
                (bundlePoint g A')),
              d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ bundleMorphismClass g m)
                (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
                  (coordinatewiseMap m.toBunHom.map.hom)
                  (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
              ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
                classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x') ∧
        ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
          {w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
          (_ : Nonempty (SmoothChartAt (localSystems X BG) w))
          {a : hoObj w.1.1 ⟶ hoObj (bundlePoint g A)}
          {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k]
            A.toBunPoint.algebra}
          (_ : dgPoints.IsEvaluationAlong a θ) (_ : Function.Bijective θ)
          (s : A.horizontalSections (coadjointComodule k H))
          (T : chartFunctionals (localSystems X BG) w
            (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
              A.toBunPoint.algebra)),
          (∀ (c : SmoothChartAt (localSystems X BG) w)
            (G : FreeGenerators
              (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ c.chart.1)).1) v
            (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra)
              (bundlePoint g A)),
            d.IsPushforward (chartClass c a)
              (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => v)
                fun _ => (1 : Fin 1 → A.toBunPoint.algebra)) →
              (T.1 c).1 (homClass v) =
                deformationPairing (coadjointDuality C A hA) (cls A hA) 1 d s 0) →
          haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
          (LiesInOnCharts (localSystems X BG) w
            (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
              A.toBunPoint.algebra) (nilpotentSupport X H η) T ↔ A.IsNilpotentSection s))
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (nilpotentSupport X H η y) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hG
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, g, hg⟩ := exists_comparedBundlePoints (X := X) ψ hψ ρ hρ hρc
  obtain ⟨cls, hcls, hforms, hiff⟩ := hclasses ψ ρ hρ f g hψη hψ hρc hg
  exact isClosed_nilpotentSupport_of_classes X hG hη (bundlePoint g)
    (fun m => bundleMorphismClass g m) (fun m => hg.isEvaluationAlong_comp m)
    (fun y _ _ π => hg.exists_bundle_of_eval y.1 π) cls hcls hforms hiff y

end LanglandsSpectral

end
