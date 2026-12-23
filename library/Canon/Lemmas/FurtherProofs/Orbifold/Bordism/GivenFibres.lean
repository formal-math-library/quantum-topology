/-
Bundles over orbifolds with given identifications of the fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap

/-!
# Given identifications of the fibres

The fibres of a bundle of quaternion algebras over an orbifold are identified with the quaternions.
Measurable automorphisms change these identifications.  An isomorphism of two bundles is given by
measurable ones.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_refl`: other identifications.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_measurable_of_isCovered`: measurable
  isomorphisms.
* `FurtherProofs.Orbifold.MetricBundle.AgreesAlong.of_isCovered`: maps of bundles after a change
  of the identifications.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology MeasureTheory
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

omit [FiniteDimensional ℝ E] [OrbifoldSpace I X] in
/-- The inverses of measurable isometries are measurable. -/
theorem measurable_symm_apply {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ p, @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun x => R x p) (p : ℍ[ℝ]) :
    @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun x => (R x).symm p := by
  borelize X ℍ[ℝ]
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 : (fun x => (R x).symm p) = fun x => ∑ i, ⟪R x (b i), p⟫ • b i := funext fun x => by
    refine (b.sum_repr' _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← (R x).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [h1]
  exact Finset.measurable_sum _ fun i _ => ((hR (b i)).inner measurable_const).smul_const (b i)

/-- **Other identifications of the fibres** of a bundle. -/
theorem QuaternionBundle.exists_isCovered_refl (F : QuaternionBundle T) {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ p, @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun x => R x p)
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) :
    ∃ F₁ : QuaternionBundle T, F₁.IsCovered F.toMetricBundle (.refl X) R := by
  have hs (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hR p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  refine ⟨F.withFibres (fun y => (R y).symm) hs fun y p q => (R y).injective (by simp [hmul]),
    fun x _ => ⟨_, R ∘ proj, isLift_refl x, fun k l y _ hk hl => ?_, fun _ _ => rfl⟩⟩
  refine (F.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
  refine ContinuousLinearMap.ext fun p => ?_
  show F.cover.turn k z (R (proj z) ((R (proj z)).symm ((F.cover.turn l z).symm p))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **An isomorphism of bundles** over the same orbifold is given by measurable isomorphisms of the
fibres, which are the given ones at the regular points. -/
theorem QuaternionBundle.exists_measurable_of_isCovered [I.Boundaryless] {F F' : QuaternionBundle T}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : F'.IsCovered F.toMetricBundle (.refl X) U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) :
    ∃ R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ p, @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun x => R x p) ∧
      (∀ x p q, R x (p * q) = R x p * R x q) ∧ F'.IsCovered F.toMetricBundle (.refl X) R ∧
        ∀ z : Cover I X, z ∈ regular → R (proj z) = U (proj z) := by
  obtain ⟨R, hR, h1, h2, -⟩ := hU.exists_measurable_fibres
  refine ⟨R, hR, fun x p q => ?_, h1, fun z hz => h2 z hz (mem_univ _)⟩
  obtain ⟨e, W, he⟩ := h1 x (mem_univ x)
  have h3 := he.apply_eq he.lift_mem_source (mem_insert _ _)
  rw [proj_lift] at h3
  have h4 : R x = W (lift x) := h3.symm
  rw [h4]
  exact map_mul_of_isCoveredLift he (fun z _ hr p q => by
    have h5 : R (proj z) = U (proj z) := h2 z hr (mem_univ _)
    show R (proj z) (p * q) = R (proj z) p * R (proj z) q
    rw [h5, hmul]) he.lift_mem_source p q

/-- **Maps of bundles** after a change of the identifications of the fibres. -/
theorem MetricBundle.AgreesAlong.of_isCovered {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F F₁ : MetricBundle T V} {F' F₁' : MetricBundle T' V}
    {j : OpenPartialHomeomorph X' X} {R : X → V ≃ₗᵢ[ℝ] V} {R' : X' → V ≃ₗᵢ[ℝ] V}
    (h : F'.AgreesAlong F j) (hR : F₁.IsCovered F (.refl X) R)
    (hR' : F₁'.IsCovered F' (.refl X') R') (h1 : ∀ x ∈ j.source, R (j x) = R' x) :
    F₁'.AgreesAlong F₁ j := by
  refine ⟨h.isPositive, ?_⟩
  have h2 := (hR'.trans h.isCovered).trans hR.symm
  rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h2
  refine h2.congr fun x hx => ?_
  have h3 : R (j x) = R' x := h1 x hx
  ext p
  simp [h3]

end FurtherProofs.Orbifold
