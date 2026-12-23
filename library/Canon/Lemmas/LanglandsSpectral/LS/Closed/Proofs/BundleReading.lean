import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ClosedCone
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeReading
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDualityNatural

/-!
# The global nilpotent cone is closed, from classes and their restrictions to reductions

Let classes of deformations at the points of the bundles with connection have prescribed values on
the deformations given by forms over reduced algebras and restrict to classes at the reductions to
parabolic subgroups.  Then their residue pairings follow changes of field and read the cone by
nilpotency, so the cone is closed.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.bundleMorphismClass_id`: the edge of an identity is the identity.
* `LanglandsSpectral.coadjointDuality_map`: the coadjoint dualities commute with inverse images.
* `LanglandsSpectral.liesInCondition_nilpotentSupport_iff_of_bundleReadings`: the reading.
* `LanglandsSpectral.isClosed_nilpotentSupport_of_readings`: closedness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement MonoidalCategory
  CartesianMonoidalCategory TensorProduct
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule IsParabolic)
open SSet (hoObj edgeClass)
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {BG : Prestack k}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The edge of the identity of a bundle is the identity. -/
theorem bundleMorphismClass_id (A : BundlePoint H X) :
    bundleMorphismClass g (𝟙 A) = 𝟙 (hoObj (bundlePoint g A)) := by
  have h : (nerve.edgeMk (ObjectProperty.homMk (𝟙 A) : allBundlesObj A ⟶ allBundlesObj A)).map g =
      SSet.Edge.id (bundlePoint g A) := SSet.Edge.ext (by
    exact (congrArg (g.app (op ⦋1⦌)) (show ComposableArrows.mk₁
        (ObjectProperty.homMk (𝟙 A) : allBundlesObj A ⟶ allBundlesObj A) =
          (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}).σ 0
            (ComposableArrows.mk₀ (allBundlesObj A)) from
        ComposableArrows.ext₁ rfl rfl (by simp; rfl))).trans
      (SSet.σ_naturality_apply g 0 (ComposableArrows.mk₀ (allBundlesObj A))))
  exact (congrArg SSet.edgeClass h).trans (SSet.Truncated.HomotopyCategory.homMk_id _)

variable [ConnectedSpace (PrimeSpectrum H)] {C : ClassicalLanglands.Picard.TwoChartCover X.hom}
  {η : classifyingPoints k H ⟶ BG.obj}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The residue dualities of the coadjoint bundles commute with inverse images. -/
theorem coadjointDuality_map {A A' : BundlePoint H X} (m : A ⟶ A')
    (hA : IsField A.toBunPoint.algebra) (hA' : IsField A'.toBunPoint.algebra)
    (s : A.horizontalSections (coadjointComodule k H))
    (s' : A'.horizontalSections (coadjointComodule k H))
    (hs : LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1)
    (x : overlapForms C (adjointComodule k H) A) (x' : overlapForms C (adjointComodule k H) A')
    (hx : IsInverseImageForm C (adjointComodule k H) m x x') :
    coadjointDuality C A' hA' s' (Submodule.Quotient.mk x') =
      m.toBunHom.map.hom (coadjointDuality C A hA s (Submodule.Quotient.mk x)) := by
  dsimp only [coadjointDuality]
  exact localSystemDuality_map C (adjointComodule k H).dualEvalPairing
    (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing hA m hA'
    s s' hs x x' hx

-- Unifying the maps into split extensions over a field of a bundle is slow.
set_option maxHeartbeats 1600000 in
/-- **The cone is read by nilpotency of sections** through classes with prescribed values on forms
that restrict to classes at the reductions to parabolic subgroups. -/
theorem liesInCondition_nilpotentSupport_iff_of_bundleReadings (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hg : IsComparedBundlePoints ψ ρ hρ f g)
    (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra))
    (hcls : ∀ A hA, IsShiftClass (cls A hA))
    (hforms : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (x : overlapForms C (adjointComodule k H) A),
      ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (bundlePoint g A),
        ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
          (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)
            (bundlePoint g A')),
          d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ bundleMorphismClass g m)
            (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
              (coordinatewiseMap m.toBunHom.map.hom)
              (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
          ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
            classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x')
    (hreadings : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
        (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ BG),
        IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
        ∀ B : (fieldBundles X H).FullSubcategory,
        ∃ (σ' : ∀ Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
            (MonoidalCategoryStruct.tensorObj X
              ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))),
            Q.ConnectionAlongFst → (localSystems X Z').points _⦋0⦌)
          (n : ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor),
            w.IsCompatible c' B.1.connection →
            (hoObj ((Hom.points (localSystemsMap X f)).app _ (σ' Q c')) ⟶
              hoObj (bundlePoint g B.1))),
          (∀ Q c', (localSystems X Z').proj.app _ (σ' Q c') =
            constantVertex B.1.toBunPoint.algebra) ∧
          (∀ Q c' w hc (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
          (∀ (τ : (localSystems X Z').points _⦋0⦌)
            (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (bundlePoint g B.1)),
            (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
            (∀ (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) a θ₀,
              dgPoints.IsEvaluationAlong (w := v) a θ₀ →
                dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n') θ₀) →
            ∃ Q c' w hc, ∃ a : hoObj τ ⟶ hoObj (σ' Q c'),
              (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
                dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                  dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
              imageClass (Hom.points (localSystemsMap X f)) a ≫ n Q c' w hc = n') ∧
          ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
            (hc : w.IsCompatible c' B.1.connection),
            ∃ β' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
                (Fin i → B.1.toBunPoint.algebra) (σ' Q c') →
              (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
                B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
              IsDeformationPairing β' ∧ ∀ d' d,
                ShiftDeformation.IsImage (localSystemsMap X f) (n Q c' w hc) d' d →
                  ∀ s, deformationPairing (coadjointDuality C B.1 B.2) (cls B.1 B.2) 1 d s =
                    β' 1 d' (reductionSections B.1 c' w hc s))
    (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
    {w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hw : Nonempty (SmoothChartAt (localSystems X BG) w))
    {a : hoObj w.1.1 ⟶ hoObj (bundlePoint g A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k]
      A.toBunPoint.algebra}
    (ha : dgPoints.IsEvaluationAlong a θ) (s : A.horizontalSections (coadjointComodule k H))
    (T : chartFunctionals (localSystems X BG) w (θ : _ →+* A.toBunPoint.algebra))
    (hTs : ∀ (c : SmoothChartAt (localSystems X BG) w)
      (G : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ c.chart.1)).1) v
      (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (bundlePoint g A)),
      d.IsPushforward (chartClass c a)
        (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => v)
          fun _ => (1 : Fin 1 → A.toBunPoint.algebra)) →
        (T.1 c).1 (homClass v) = deformationPairing (coadjointDuality C A hA) (cls A hA) 1 d s 0) :
    haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
    LiesInOnCharts (localSystems X BG) w _ (nilpotentSupport X H η) T ↔
      A.IsNilpotentSection s := by
  obtain ⟨F, rfl⟩ : ∃ F : (fieldBundles X H).FullSubcategory, F.1 = A := ⟨⟨A, hA⟩, rfl⟩
  refine liesInCondition_nilpotentSupport_iff_of_readings
    (σ := fun B => bundlePoint g B.1) (μ := fun m => bundleMorphismClass g m.hom)
    (β := fun B => deformationPairing (coadjointDuality C B.1 B.2) (cls B.1 B.2)) hG hη
    (fun m => hg.isEvaluationAlong_comp m.hom) ?_ ?_ hreadings (A := F) hw ha s T hTs
  · intro A₁ B₁ m s d d' hd
    exact deformationPairing_natural (bundlePoint g) (fun m => bundleMorphismClass g m) cls
      (coadjointDuality C) hforms bundleMorphismClass_id hcls
      coadjointDuality_map
      m.hom A₁.2 B₁.2 s _ rfl d d' hd
  · intro B
    have := finite_horizontalSections B.1 B.2 (coadjointComodule k H)
    exact (hcls B.1 B.2).isDeformationPairing B.2 _

-- Unifying the maps into split extensions over a field of a bundle is slow.
set_option maxHeartbeats 1600000 in
/-- **The global nilpotent cone is closed**, given classes of deformations at the points of
bundles that have prescribed values on forms and restrict to classes at reductions. -/
theorem isClosed_nilpotentSupport_of_readings (hG : HopfAlgebra.IsReductive k H)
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
        ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
            (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj)
            (f : Z' ⟶ BG),
            IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
            ∀ B : (fieldBundles X H).FullSubcategory,
            ∃ (σ' : ∀ Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
                (MonoidalCategoryStruct.tensorObj X
                  ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))),
                Q.ConnectionAlongFst → (localSystems X Z').points _⦋0⦌)
              (n : ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor),
                w.IsCompatible c' B.1.connection →
                (hoObj ((Hom.points (localSystemsMap X f)).app _ (σ' Q c')) ⟶
                  hoObj (bundlePoint g B.1))),
              (∀ Q c', (localSystems X Z').proj.app _ (σ' Q c') =
                constantVertex B.1.toBunPoint.algebra) ∧
              (∀ Q c' w hc (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) a θ₀,
                dgPoints.IsEvaluationAlong (w := v) a θ₀ →
                  dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
              (∀ (τ : (localSystems X Z').points _⦋0⦌)
                (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶
                  hoObj (bundlePoint g B.1)),
                (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
                (∀ (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) a θ₀,
                  dgPoints.IsEvaluationAlong (w := v) a θ₀ →
                    dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n') θ₀) →
                ∃ Q c' w hc, ∃ a : hoObj τ ⟶ hoObj (σ' Q c'),
                  (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
                    dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                      dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
                  imageClass (Hom.points (localSystemsMap X f)) a ≫ n Q c' w hc = n') ∧
              ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
                (hc : w.IsCompatible c' B.1.connection),
                ∃ β' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
                    (Fin i → B.1.toBunPoint.algebra) (σ' Q c') →
                  (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
                    B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
                  IsDeformationPairing β' ∧ ∀ d' d,
                    ShiftDeformation.IsImage (localSystemsMap X f) (n Q c' w hc) d' d →
                    ∀ s, deformationPairing (coadjointDuality C B.1 B.2) (cls B.1 B.2) 1 d s =
                      β' 1 d' (reductionSections B.1 c' w hc s))
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (nilpotentSupport X H η y) :=
  isClosed_nilpotentSupport_of_bundleClasses X hG hη
    (fun ψ ρ hρ f g hψη hψ hρc hg =>
      (hclasses ψ ρ hρ f g hψη hψ hρc hg).elim fun cls h =>
        ⟨cls, h.1, h.2.1, fun A hA _ hw _ _ ha _ s T hTs =>
          liesInCondition_nilpotentSupport_iff_of_bundleReadings hG hη hg cls h.1 h.2.1 h.2.2
            A hA hw ha s T hTs⟩) y

end LanglandsSpectral

end
