import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedReadings
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause

/-!
# The cone is read by nilpotency of sections

For pairings of horizontal sections with deformations that follow changes of field and restrict to
pairings at reductions to parabolic subgroups, the points of the singularities in the global
nilpotent cone are those of the nilpotent sections.

## Main results

* `LanglandsSpectral.liesInCondition_nilpotentSupport_iff_of_readings`: the reading of the cone.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement MonoidalCategory
  CartesianMonoidalCategory TensorProduct
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (coadjointComodule IsParabolic)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {BG : Prestack k}

variable [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ BG.obj}
  {σ : (fieldBundles X H).FullSubcategory → (localSystems X BG).points _⦋0⦌}
  {μ : ∀ {A B : (fieldBundles X H).FullSubcategory}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
  {β : ∀ (A : (fieldBundles X H).FullSubcategory) (n : ℕ),
    ShiftDeformation A.1.toBunPoint.algebra (Fin n → A.1.toBunPoint.algebra) (σ A) →
      A.1.horizontalSections (coadjointComodule k H) →ₗ[A.1.toBunPoint.algebra]
        (Fin n → A.1.toBunPoint.algebra)}

/-- **The global nilpotent cone is read by nilpotency of sections**, for pairings that follow
changes of field and restrict to pairings at the reductions to parabolic subgroups. -/
theorem liesInCondition_nilpotentSupport_iff_of_readings (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    (hμ : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B)
      {v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ v)).1 →ₐ[k]
        A.1.toBunPoint.algebra},
      dgPoints.IsEvaluationAlong h θ₀ →
        dgPoints.IsEvaluationAlong (h ≫ μ m) (m.hom.toBunHom.map.hom.comp θ₀))
    (hval : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B)
      (s : A.1.horizontalSections (coadjointComodule k H)) d d',
      ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d' (d.map ≫ μ m)
        (resolutionProj _ ≫ shiftNat m.hom.toBunHom.map.hom
          (coordinatewiseMap m.hom.toBunHom.map.hom)
          (coordinatewiseMap_smul m.hom.toBunHom.map.hom) 1) →
        β B 1 d' (fieldSectionPullback m s) 0 = m.hom.toBunHom.map.hom (β A 1 d s 0))
    (hβ : ∀ A, IsDeformationPairing (β A))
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
            (hoObj ((Hom.points (localSystemsMap X f)).app _ (σ' Q c')) ⟶ hoObj (σ B))),
          (∀ Q c', (localSystems X Z').proj.app _ (σ' Q c') =
            constantVertex B.1.toBunPoint.algebra) ∧
          (∀ Q c' w hc (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
          (∀ (τ : (localSystems X Z').points _⦋0⦌)
            (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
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
                  ∀ s, β B 1 d s = β' 1 d' (reductionSections B.1 c' w hc s))
    {A : (fieldBundles X H).FullSubcategory}
    {w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hw : Nonempty (SmoothChartAt (localSystems X BG) w)) {a : hoObj w.1.1 ⟶ hoObj (σ A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k]
      A.1.toBunPoint.algebra}
    (ha : dgPoints.IsEvaluationAlong a θ) (s : A.1.horizontalSections (coadjointComodule k H))
    (T : chartFunctionals (localSystems X BG) w (θ : _ →+* A.1.toBunPoint.algebra))
    (hTs : ∀ (c : SmoothChartAt (localSystems X BG) w)
      (G : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ c.chart.1)).1) g
      (d : ShiftDeformation A.1.toBunPoint.algebra (Fin 1 → A.1.toBunPoint.algebra) (σ A)),
      d.IsPushforward (chartClass c a)
        (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => g)
          fun _ => (1 : Fin 1 → A.1.toBunPoint.algebra)) →
        (T.1 c).1 (homClass g) = β A 1 d s 0) :
    haveI : IsDomain A.1.toBunPoint.algebra := IsField.isDomain A.2
    LiesInOnCharts (localSystems X BG) w _ (nilpotentSupport X H η) T ↔
      A.1.IsNilpotentSection s := by
  exact liesInCondition_nilpotentSupport_iff_isNilpotentSection hG hη hμ hval hβ
    (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
    (fun H' _ _ π Z' η' hπ hη' =>
      isQuasiSmoothStack_localSystems_parabolic X hG H' π Z' η' hπ hη')
    (fun H' _ _ π Z' η' hπ hη' τ L hL hτ v hv =>
      nonempty_smoothChartAt_localSystems_parabolic X hG H' π Z' η' hπ hη' τ L hL hτ v hv)
    (exists_point_of_reductionPairings hreadings) (exists_reduction_of_reductionPairings hreadings)
    hw ha s T hTs

end LanglandsSpectral

end
