/-
Linear maps of the spaces of a surface with banded points from maps of 3-manifolds with tangles.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# Linear maps from maps of 3-manifolds with tangles

A map of 3-manifolds with tangles which can be put into the tests is linear on their classes.  A
linear map of the classes which kills the turnbacks is one of the vectors.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_rawMap`: linear maps of the classes.
* `FurtherTheorems.GraphLikeBasis.exists_stateMap`: linear maps of the vectors.
-/

noncomputable section

open BordismB FurtherNotions.PointAction Set WRT
open PointFilling (Test testValue testEval)

namespace FurtherTheorems.GraphLikeBasis

variable {p : ℕ} {A : ℂˣ} {S S' : ExtendedSurface} {P : BandedPoints S} {Q : BandedPoints S'}

/-- Tests with the same glued values have the same value. -/
theorem testValue_eq_of_isGluedValue_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {t : Test P} {t' : Test Q} {F : PointFilling P} {G : PointFilling Q}
    (h : ∀ z, F.IsGluedValue p A t.2.1 t.2.2.1 z ↔ G.IsGluedValue p A t'.2.1 t'.2.2.1 z) :
    testValue p A t F = testValue p A t' G := by
  by_cases hz : ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z
  · obtain ⟨z, hz⟩ := hz
    rw [PointFilling.testValue_eq hp hA hz, PointFilling.testValue_eq hp hA ((h z).1 hz)]
  · rw [PointFilling.testValue_eq_zero hz,
      PointFilling.testValue_eq_zero (by simpa only [h] using hz)]

/-- **Linear maps of the classes.**  A map of 3-manifolds with tangles after which every test is a
test before it gives a linear map. -/
theorem exists_rawMap (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (g : PointFilling P → PointFilling Q)
    (hg : ∀ t : Test Q, ∃ t' : Test P, ∀ F, testValue p A t (g F) = testValue p A t' F) :
    ∃ T : RawSpace p A P →ₗ[ℂ] RawSpace p A Q, ∀ F, T (rawMk p A F) = rawMk p A (g F) := by
  have hle : pointKernel p A P ≤ (pointKernel p A Q).comap (Finsupp.lmapDomain ℂ ℂ g) := by
    intro a ha
    refine (Submodule.Quotient.mk_eq_zero (pointKernel p A Q)).1
      ((toRaw_eq_zero_iff hp hA).2 fun t => ?_)
    obtain ⟨t', ht'⟩ := hg t
    have h := (toRaw_eq_zero_iff hp hA).1
      ((Submodule.Quotient.mk_eq_zero (pointKernel p A P)).2 ha) t'
    rw [Finsupp.lmapDomain_apply, testEval, Finsupp.linearCombination_mapDomain]
    rw [testEval] at h
    convert h using 3
    exact funext ht'
  exact ⟨Submodule.mapQ _ _ _ hle, fun F => (Submodule.mapQ_apply _ _ _ _).trans
    (congrArg (toRaw p A Q) Finsupp.mapDomain_single)⟩

/-- **Linear maps of the vectors.**  A linear map of the classes which kills the turnbacks is one of
the vectors. -/
theorem exists_stateMap {V : Type*} [AddCommGroup V] [Module ℂ V] (T : RawSpace p A P →ₗ[ℂ] V)
    (hT : ∀ F : PointFilling P, F.HasTurnback → T (rawMk p A F) = 0) :
    ∃ U : PointStateSpace p A P →ₗ[ℂ] V, U ∘ₗ toState p A P = T := by
  have hle : pointKernel p A P ⊔ turnbackSpan P ≤ LinearMap.ker (T ∘ₗ toRaw p A P) := by
    refine sup_le (fun a ha => ?_) ?_
    · rw [LinearMap.mem_ker, LinearMap.comp_apply,
        show toRaw p A P a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      exact hT F hF
  exact ⟨Submodule.liftQ _ (T ∘ₗ toRaw p A P) hle, raw_hom_ext fun F => rfl⟩

end FurtherTheorems.GraphLikeBasis
