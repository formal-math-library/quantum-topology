/-
Critical points on the slices of a product end are solutions on the end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath

/-!
# Critical points as solutions on a product end

On a product end let the perturbation be a slice term.  A form on the end which does not depend on
the time, and which is a critical point on the slices, solves the perturbed equation of
anti-self-duality.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsCritical.gaugeTransform`: transforms of critical points.
* `FurtherProofs.PropertyP.IsProductEnd.selfDualCurvature_add_eq_zero`: critical points are
  solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {β : Fin 3 → N → ℍ[ℝ]} {M : Type*} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : ℝ × N → M}
  {X : Fin 4 → M → ℍ[ℝ]}

/-- **The curvature of forms which do not depend on the time.** -/
theorem curvature_productForm_of_isConstantAt (hf : IsLocalFrameOn J E' ∞ f univ)
    (hβ : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (β i)) (hX : ∀ t, 1 ≤ t → IsConstantAt R j X β t) {t : ℝ}
    (ht : 1 < t) (y : N) (i : Fin 3) :
    curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j X) 0 i.succ (t, y) = 0 ∧
      ∀ k : Fin 3, curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j X) i.succ k.succ
        (t, y) = curvature hf β i k y := by
  set B : Fin 4 → ℝ × N → ℍ[ℝ] := Fin.cons 0 fun i p => β i p.2
  have hB : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) := fun i =>
    Fin.cases contMDiff_const (fun i => (hβ i).comp contMDiff_snd) i
  have h1 : ∀ i, productForm R j X i =ᶠ[𝓝 (t, y)] B i := fun i => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (1 : ℝ) < (t, y).1 from ht)] with p hp
    obtain ⟨h2, h3⟩ := hX p.1 (le_of_lt hp) p.2
    exact Fin.cases h2 h3 i
  refine ⟨?_, fun k => ?_⟩
  · rw [curvature_congr _ h1, curvature_cylinderFrame_zero_succ hf hB]
    simp [B, covDeriv, Ring.lie_def, Pi.zero_def, frameDeriv_fun_const]
  · rw [curvature_congr _ h1, curvature_cylinderFrame_succ_succ hf hB]
    rfl

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {S : SliceTerm hf q}

omit [CompactSpace N] [T2Space N] in
/-- **Transforms of critical points** are critical. -/
theorem SliceTerm.IsCritical.gaugeTransform (h : S.IsCritical β) (ht : IsTwist f q) {v : N → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup J q) : S.IsCritical (gaugeTransform f v β) := by
  refine ⟨h.1.gaugeTransform ht hf hv, fun i y => ?_⟩
  rw [curvature_gaugeTransform hf hv.1 (ne_zero_of_mem_gaugeGroup hv) (fun i => (h.1 i).1),
    S.toFun_gaugeTransform ht h.1 hv, ← add_mul, ← mul_add, h.2, mul_zero, zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {P : Perturbation (I := I) e q}

/-- **Critical points are solutions** on the end. -/
theorem IsProductEnd.selfDualCurvature_add_eq_zero {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (hP : P.IsEndTerm S τ R j fun _ => 1) (hX : IsConnection I q X) (hβ : S.IsCritical β)
    (hXβ : ∀ t, 1 ≤ t → IsConstantAt R j X β t) {z : M} (hz : 1 < τ z) (i : Fin 3) :
    selfDualCurvature he X i z + P.toFun X i z = 0 := by
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz)
  refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
    (w := fun i => selfDualCurvature he X i z + P.toFun X i z) fun i => ?_) i
  have h1 := h.selfDualCurvature_productForm hf he (p := (τ z, y)) (one_pos.trans hz)
    (fun i => (hX i).1.mdifferentiable (by simp) _) i
  have h2 := hP.toFun_eq i y hX (one_pos.trans hz)
  have h3 : sliceForm R j X (τ z) = β := funext fun i => funext fun y => (hXβ _ hz.le y).2 i
  have h4 := curvature_productForm_of_isConstantAt hf (fun i => (hβ.1 i).1) hXβ hz y
  rw [selfDualCurvature, selfDual, (h4 _).1, (h4 _).2, zero_add, hy] at h1
  rw [hy, h3, one_smul] at h2
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← h1, h2]
  exact hβ.2 i y

end FurtherProofs.PropertyP
