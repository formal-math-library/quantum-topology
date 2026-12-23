/-
Maps between invariant bundles on the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms

/-!
# Maps of invariant bundles

A map of bundles on the manifold over an orbifold which commutes with the moves is a map of the
bundles over the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsInvariant.isBundleMap_of_equivariant`
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.IsInvariant

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F F' : InstantonKnot.QuaternionBundle T}
  {U U' : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : IsInvariant hT F.toMetricBundle U)
  (hU' : IsInvariant hT F'.toMetricBundle U') (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q)
  (hmul' : ∀ m y p q, U' m y (p * q) = U' m y p * U' m y q)

/-- **Maps which commute with the moves** are maps of the bundles over the orbifold. -/
theorem isBundleMap_of_equivariant {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hW : F'.IsBundleMap F (.refl (Cover I X)) W (fun _ => 1) (pullForm hT U' a))
    (he : ∀ m y v, y ∈ (move m).source → W (move m y) (U' m y v) = U m y (W y v)) :
    (hU'.quaternionBundle hmul').IsBundleMap (hU.quaternionBundle hmul) (.refl X)
      (fun x => W (lift x)) (fun _ => 1) a := by
  have hW' (y : Cover I X) (v : ℍ[ℝ]) : (U (base y) (lift (proj y))).symm
      (W y (U' (base y) (lift (proj y)) v)) = W (lift (proj y)) v := by
    have h := he (base y) (lift (proj y)) v (lift_mem_source y)
    rw [move_base] at h
    rw [h, LinearIsometryEquiv.symm_apply_apply]
  have h1 := ((hU'.isBundleMap hmul').trans hW).trans
    ((hU.isBundleMap hmul).symm (isPositive_coverFrame hT))
  refine ⟨fun {x} _ => ⟨.refl _, fun y => W (lift (proj y)), fun _ => 1, fun y => a (proj y),
    { toIsLift := isLift_refl x
      isBundleMap := ?_
      apply_eq := fun _ _ => ⟨rfl, rfl, rfl⟩ }⟩, fun x p q => hW.map_mul _ p q, fun x i => ?_⟩
  · convert h1 using 1
    · simp
    · exact funext fun y => LinearIsometryEquiv.ext fun v => (hW' y v).symm
    · funext y
      have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT (base y) y)).2
      simp [Matrix.mul_nonsing_inv _ (h2 ▸ isUnit_one)]
    · funext y
      have h2 := formMap_pullForm hT U' a y
      simpa using h2.symm
  · have h2 := hW.re_eq_zero (lift x) i
    rwa [hU'.pullForm_lift] at h2

end FurtherProofs.Orbifold.IsInvariant
