/-
The canonical structure of a fibred manifold as the class of its fields across the fibres.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.EulerStructure.SegmentHomologous

/-!
# The canonical structure of a fibred manifold

The canonical `Spin^c` structure of the fibred manifold of a surgery on a binding consists of the
nonzero fields that are homologous to one, equivalently to every, field across the fibres in the
direction of the increasing angle.

## Main result

* `HeegaardFloer.BindingSurgery.eq_canonicalClass_iff`
-/

noncomputable section

open scoped Manifold

namespace HeegaardFloer.BindingSurgery

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {π : X.carrier → ℂ}

/-- The speed of the angle `θ` along the tangent vectors at a point. -/
private def speed {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (θ : M → ℂ) (x : M) : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
  Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (starRingEnd ℂ (θ x)) ∘ₗ
    (show TangentSpace (𝓡 3) x →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x).toLinearMap

/-- **The canonical structure is that of the fields across the fibres**: a `Spin^c` structure of
the fibred manifold is the canonical one if and only if it is the class of a field along which the
angle of the fibration increases. In particular all these fields have one class. -/
theorem eq_canonicalClass_iff (S : BindingSurgery X K π)
    (c : Manifold.VectorFieldClass (𝓡 3) S.result.carrier) :
    c = S.canonicalClass ↔ ∃ (u : ∀ x : S.result.carrier, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      IsPositive (𝓡 3) S.fibration u ∧ c = SmoothEulerStructure.mk u hu := by
  refine ⟨fun h => ⟨S.normal.1, S.normal.2.1, S.normal.2.2, h⟩, ?_⟩
  rintro ⟨u, hu, hpos, rfl⟩
  refine Quotient.sound (FurtherTheory.ChargeChern.homologous_of_segment_ne_zero hu S.normal.2.1
    fun t ht x h => ?_)
  have e : (1 - t) * speed S.fibration x (u x) + t * speed S.fibration x (S.normal.1 x) = 0 := by
    simpa only [map_add, map_smul, map_zero, smul_eq_mul] using congrArg (speed S.fibration x) h
  have hp : 0 < speed S.fibration x (u x) := hpos x
  have hn : 0 < speed S.fibration x (S.normal.1 x) := S.normal.2.2 x
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hp.le)
    (mul_nonneg ht.1 hn.le)).1 e
  rw [mul_eq_zero, or_iff_left hp.ne', sub_eq_zero] at h0
  rw [mul_eq_zero, or_iff_left hn.ne', ← h0] at h1
  exact one_ne_zero h1

end HeegaardFloer.BindingSurgery
