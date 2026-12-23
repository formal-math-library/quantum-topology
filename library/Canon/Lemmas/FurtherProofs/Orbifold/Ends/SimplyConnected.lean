/-
Flat connections over quotients of simply connected three-manifolds are non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SimplyConnected

/-!
# Quotients of simply connected three-manifolds

Flat connections over a three-orbifold are non-degenerate if they have no parallel sections and if
closed one-forms are exact.  Over a quotient of a simply connected three-manifold by finitely many
moves closed one-forms are exact.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isCritical_zero_iff`: the critical connections without a
  perturbation are the flat ones.
* `FurtherProofs.Orbifold.SliceTerm.isRegular_zero`: they are non-degenerate if closed one-forms
  are exact.
* `FurtherProofs.Orbifold.SliceTerm.isRegular_zero_of_simplyConnected`: quotients of simply
  connected manifolds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X]

/-- Exact one-forms without divergence vanish. -/
theorem MetricBundle.gradient_eq_zero_of_divergence {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : X → V} (hf : F.IsSmooth f) (h : ∀ x, F.divergence (F.gradient f) x = 0) :
    F.gradient f = 0 := by
  have h1 := isSmooth_gradient hf
  have h2 := F.integral_inner_divergence hf h1 (.inl (.of_compactSpace _))
  simp only [h, inner_zero_right, integral_zero, zero_eq_neg, real_inner_self_eq_norm_sq] at h2
  have h3 : SmoothSection.mk F.forms _ h1 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), SmoothSection.inner_def, ← h2]
    exact integral_congr_ae (.of_forall fun x => real_inner_self_eq_norm_sq _)
  exact funext fun x => congrArg (fun u : SmoothSection F.forms => u x) h3

variable {T : MetricFrame I X 3} {F : QuaternionBundle T} {s : Finset (Move I X)}

omit [CompactSpace X] [T2Space X] in
/-- Without a perturbation the critical connections are the **flat connections**. -/
theorem SliceTerm.isCritical_zero_iff {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (0 : SliceTerm F).IsCritical A ↔ F.IsConnection A ∧ ∀ i j x, F.curvature A i j x = 0 := by
  refine ⟨fun h => ⟨h.1, fun i j x => ?_⟩, fun h => ⟨h.1, fun i x => ?_⟩⟩
  · have h1 := (0 : SliceTerm F).norm_curvature_le h.1 i j x
    rw [((0 : SliceTerm F).isCritical_iff.1 h).2 x, norm_zero, zero_add] at h1
    exact norm_le_zero_iff.1 (h1.trans_eq (NNReal.coe_eq_zero.2 (add_zero _)))
  · rw [h.2, zero_add]
    rfl

/-- **Flat connections are non-degenerate** if they have no parallel sections and if closed
one-forms are exact. -/
theorem SliceTerm.isRegular_zero
    (h : ∀ A, (0 : SliceTerm F).IsCritical A → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
      F.covForm A f = 0 → f = 0)
    (hd : ∀ A, (0 : SliceTerm F).IsCritical A → ∀ a, F.IsConnection a →
      (∀ i j x, F.covExtDeriv A a i j x = 0) → ∃ f, F.IsSmooth f ∧ F.covForm A f = a) :
    (0 : SliceTerm F).IsRegular := by
  intro A hA u hu
  obtain ⟨h1, h2⟩ := hA.covForm_eq_zero hu
  have h3 := h A hA _ (QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1
    (fun x => (u x).2.1) h1
  have ha := isConnection_snd u
  have h4 (k : Fin 3) (x : X) :
      (F.recentre hA.1.1).extDeriv (fun x => (u x).1.snd) (k + 1) (k + 2) x = 0 := by
    rw [QuaternionBundle.extDeriv_recentre]
    refine (add_zero _).symm.trans
      (((0 : SliceTerm F).hessian_formPair_snd hA.1 ha x k).symm.trans ?_)
    rw [h2]
    rfl
  obtain ⟨f, hf, hfa⟩ := hd A hA _ ha fun i j x => by
    rw [← QuaternionBundle.extDeriv_recentre hA.1.1]
    obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ :
        j = i ∨ (∃ k, i = k + 1 ∧ j = k + 2) ∨ ∃ k, i = k + 2 ∧ j = k + 1 := by decide +revert
    exacts [sub_self _, h4 k x, (neg_sub _ _).symm.trans (neg_eq_zero.2 (h4 k x))]
  have h5 := MetricBundle.gradient_eq_zero_of_divergence (F := (F.recentre hA.1.1).toMetricBundle)
    hf fun x => by
      rw [QuaternionBundle.gradient_recentre, hfa, QuaternionBundle.divergence_recentre,
        ← (0 : SliceTerm F).hessian_formPair_fst hA.1 ha, h2]
      rfl
  rw [QuaternionBundle.gradient_recentre, hfa] at h5
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  exacts [congrFun h3 x, congrFun h5 x]

/-- **Flat connections are non-degenerate** over a quotient of a simply connected manifold, if they
have no parallel sections. -/
theorem SliceTerm.isRegular_zero_of_simplyConnected [SimplyConnectedSpace (Cover I X)]
    (hs : IsUniformized (univ : Set (Cover I X)) s)
    (h : ∀ A, (0 : SliceTerm F).IsCritical A → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
      F.covForm A f = 0 → f = 0) : (0 : SliceTerm F).IsRegular := by
  refine isRegular_zero h fun A hA a ha hd => ?_
  obtain ⟨f, hf, hfa⟩ := MetricBundle.exists_gradient_eq_of_simplyConnected
    (F := (F.recentre hA.1.1).toMetricBundle) hs (fun i j x => ContinuousLinearMap.ext fun p => by
      rw [QuaternionBundle.curvatureMap_recentre, (isCritical_zero_iff.1 hA).2, Ring.lie_def,
        zero_mul, mul_zero, sub_zero]
      rfl) ha.1 fun i j x => (QuaternionBundle.extDeriv_recentre hA.1.1 a i j x).trans (hd i j x)
  exact ⟨f, hf, (QuaternionBundle.gradient_recentre hA.1.1 f).symm.trans hfa⟩

end FurtherProofs.Orbifold
