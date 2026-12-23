import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.BundleNilpotency

/-!
# Readings of the pairings at the points of parabolic local systems

Along a parabolic, let the reductions of a bundle with connection over a field give points of the
parabolic local systems with maps to the point of the bundle over the identity of the field, let
every such point and map come from a reduction, and let the points of the reductions carry pairings
to which the pairing of the bundle restricts.  Then sections vanishing on a reduction pair to zero
with the images of deformations, and at every parabolic point the pairing is that of a reduction.

## Main results

* `LanglandsSpectral.exists_point_of_reductionPairings`
* `LanglandsSpectral.exists_reduction_of_reductionPairings`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack CommDGAlgCat DerivedGeometry.DGModule HopfAlgebra
open ClassicalLanglands LanglandsStatement
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {σ : (fieldBundles X H).FullSubcategory → (localSystems X Z).points _⦋0⦌}
  {β : ∀ (A : (fieldBundles X H).FullSubcategory) (n : ℕ),
    ShiftDeformation A.1.toBunPoint.algebra (Fin n → A.1.toBunPoint.algebra) (σ A) →
      A.1.horizontalSections (coadjointComodule k H) →ₗ[A.1.toBunPoint.algebra]
        (Fin n → A.1.toBunPoint.algebra)}
  (hreadings : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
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
        (∀ Q c' w hc (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
        (∀ (τ : (localSystems X Z').points _⦋0⦌)
          (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
          (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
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

omit [ConnectedSpace (PrimeSpectrum H)] in
include hreadings in
/-- **A section vanishing on a reduction pairs to zero** with the images of deformations of the
point of the reduction. -/
theorem exists_point_of_reductionPairings :
    ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (B : (fieldBundles X H).FullSubcategory)
        (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (MonoidalCategoryStruct.tensorObj X
            ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))))
        (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
        (hc : w.IsCompatible c' B.1.connection),
      ∃ (τ : (localSystems X Z').points _⦋0⦌)
        (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
        (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra ∧
        (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n) θ₀) ∧
        ∀ s, reductionSections B.1 c' w hc s = 0 →
          ∀ d' d, ShiftDeformation.IsImage (σ' := τ) (localSystemsMap X f) n d' d → β B 1 d s =
              0 := by
  intro H' _ _ _ π Z' η' f hπ hη' hf B Q c' w hc
  obtain ⟨σ', n, hσ', hn, -, hβ⟩ := hreadings H' π Z' η' f hπ hη' hf B
  obtain ⟨β', -, hfun⟩ := hβ Q c' w hc
  exact ⟨σ' Q c', n Q c' w hc, hσ' Q c', hn Q c' w hc, fun s hs d' d hd =>
    (hfun d' d hd s).trans ((congrArg (β' 1 d') hs).trans (map_zero _))⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
include hreadings in
/-- **At every parabolic point the pairing is that of a reduction.** -/
theorem exists_reduction_of_reductionPairings :
    ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (B : (fieldBundles X H).FullSubcategory) (τ : (localSystems X Z').points _⦋0⦌)
        (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
        (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
        (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n) θ₀) →
        ∃ (τ' : (localSystems X Z').points _⦋0⦌) (a : hoObj τ ⟶ hoObj τ')
          (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ') ⟶ hoObj (σ B))
          (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
            (MonoidalCategoryStruct.tensorObj X
              ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))))
          (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection)
          (β' : ∀ i : ℕ,
            ShiftDeformation B.1.toBunPoint.algebra (Fin i → B.1.toBunPoint.algebra) τ' →
              (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
                B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra)),
          (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
            dgPoints.IsEvaluationAlong (w := v) b θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
          imageClass (Hom.points (localSystemsMap X f)) a ≫ n' = n ∧
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
            dgPoints.IsEvaluationAlong (w := v) b θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ n') θ₀) ∧
          IsDeformationPairing β' ∧ ∀ d' d,
            ShiftDeformation.IsImage (localSystemsMap X f) n' d' d →
              ∀ s, β B 1 d s = β' 1 d' (reductionSections B.1 c' w hc s) := by
  intro H' _ _ _ π Z' η' f hπ hη' hf B τ n₀ hτ hn₀
  obtain ⟨σ', n, -, hn, hexh, hβ⟩ := hreadings H' π Z' η' f hπ hη' hf B
  obtain ⟨Q, c', w, hc, a, ha, han⟩ := hexh τ n₀ hτ hn₀
  obtain ⟨β', hpair, hfun⟩ := hβ Q c' w hc
  exact ⟨σ' Q c', a, n Q c' w hc, Q, c', w, hc, β', ha, han, hn Q c' w hc, hpair, hfun⟩

end LanglandsSpectral

end
