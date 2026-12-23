import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundleReading
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldBundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDualityNatural

/-!
# The pairings at the points over fields

Let classes of deformations at the points of all bundles with connection have prescribed values on
forms and restrict to classes at the reductions to parabolic subgroups.  The residue dualities then
give pairings of horizontal coadjoint sections with deformations at the points over fields which
are natural in the bundle and read the global nilpotent cone by nilpotency of sections.

## Main results

* `LanglandsSpectral.exists_pairingClauses`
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
  [ConnectedSpace (PrimeSpectrum H)] {C : ClassicalLanglands.Picard.TwoChartCover X.hom}
  {η : classifyingPoints k H ⟶ BG.obj}

-- Unifying the maps into split extensions over a field of a bundle is slow.
set_option maxHeartbeats 2000000 in
/-- **Pairings at the points over fields**: natural in the bundle and reading the global
nilpotent cone by nilpotency of sections. -/
theorem exists_pairingClauses (hG : HopfAlgebra.IsReductive k H)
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
    {σ : (fieldBundles X H).FullSubcategory → (localSystems X BG).points _⦋0⦌}
    {μ : ∀ {A B : (fieldBundles X H).FullSubcategory}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
    (hσ : ∀ A, σ A = bundlePoint g A.1)
    (hμ : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B),
      μ m ≫ eqToHom (congrArg hoObj (hσ B)) =
        eqToHom (congrArg hoObj (hσ A)) ≫ bundleMorphismClass g m.hom) :
    ∃ β : ∀ (A : (fieldBundles X H).FullSubcategory) (m : ℕ),
        ShiftDeformation A.1.toBunPoint.algebra (Fin m → A.1.toBunPoint.algebra)
          (σ A) →
          A.1.horizontalSections (coadjointComodule k H) →ₗ[A.1.toBunPoint.algebra]
            (Fin m → A.1.toBunPoint.algebra),
      (∀ A, IsDeformationPairing (β A)) ∧
      (∀ (A A' : (fieldBundles X H).FullSubcategory) (m : A ⟶ A')
        (s : A.1.horizontalSections (coadjointComodule k H))
        (s' : A'.1.horizontalSections (coadjointComodule k H)),
        LocalSystemPoint.pullbackSection m.hom (coadjointComodule k H) s.1 = s'.1 →
          ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d'
            (d.map ≫ μ m)
            (resolutionProj _ ≫ shiftNat m.hom.toBunHom.map.hom
              (coordinatewiseMap m.hom.toBunHom.map.hom)
              (coordinatewiseMap_smul m.hom.toBunHom.map.hom) 1) →
            β A' 1 d' s' 0 = m.hom.toBunHom.map.hom (β A 1 d s 0)) ∧
      ∀ (A : (fieldBundles X H).FullSubcategory)
        (w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
        (a : hoObj w.1.1 ≅ hoObj (σ A))
        (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 ≃ₐ[k]
          A.1.toBunPoint.algebra)
        (s : A.1.horizontalSections (coadjointComodule k H))
        (T : chartFunctionals (localSystems X BG) w (θ : _ →+* A.1.toBunPoint.algebra)),
        dgPoints.IsEvaluationAlong a.hom θ.toAlgHom →
        (∀ (c : SmoothChartAt (localSystems X BG) w)
          (G : FreeGenerators
            (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ c.chart.1)).1) f
          (d : ShiftDeformation A.1.toBunPoint.algebra (Fin 1 → A.1.toBunPoint.algebra) (σ A)),
          d.IsPushforward (chartClass c a.hom)
            (G.shiftMap (θ.toAlgHom.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
              fun _ => (1 : Fin 1 → A.1.toBunPoint.algebra)) →
            (T.1 c).1 (homClass f) = β A 1 d s 0) →
        haveI : IsDomain A.1.toBunPoint.algebra := IsField.isDomain A.2
        LiesInOnCharts (localSystems X BG) w _ (nilpotentSupport X H η) T ↔
          A.1.IsNilpotentSection s := by
  have hσ' : σ = fun A => bundlePoint g A.1 := funext hσ
  subst hσ'
  have hμ' : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B),
      μ m = bundleMorphismClass g m.hom := fun m => by simpa using hμ m
  refine ⟨fun A => deformationPairing (coadjointDuality C A.1 A.2) (cls A.1 A.2), fun A => ?_,
    fun A A' m s s' hs d d' hd => deformationPairing_natural (bundlePoint g)
      (fun m => bundleMorphismClass g m) cls (coadjointDuality C) hforms bundleMorphismClass_id hcls
      coadjointDuality_map m.hom A.2 A'.2 s s' hs d d' (hμ' m ▸ hd),
    fun A w a θ s T ha hTs => ?_⟩
  · have := finite_horizontalSections A.1 A.2 (coadjointComodule k H)
    exact (hcls A.1 A.2).isDeformationPairing A.2 _
  · exact liesInCondition_nilpotentSupport_iff_of_bundleReadings hG hη hg cls hcls hforms hreadings
      A.1 A.2 (nonempty_smoothChartAt_localSystems X hG BG η hη _ _ A.2 ha.1 w ⟨a⟩) ha s T hTs

end LanglandsSpectral

end
