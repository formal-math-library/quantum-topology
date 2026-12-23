/-
Irreducible connections on the complement of a link have no parallel sections over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge

/-!
# Parallel sections for irreducible connections

Let the three-sphere with an orbifold metric along a link be an orbifold.  A singular connection
whose stabiliser is `±1` has no parallel section over the orbifold: the length of a parallel section
is constant, so one that does not vanish is a multiple of a gauge transformation, which keeps the
connection and has no real part.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_eq_of_covForm_eq_zero`: parallel gauge
  transformations keep the connection.
* `FurtherProofs.Orbifold.QuaternionBundle.norm_eq_of_covForm_eq_zero`: the length of a parallel
  section is constant.
* `FurtherProofs.Orbifold.IsSphere.eq_zero_of_covForm_eq_zero`: irreducible connections have no
  parallel sections.
-/

open scoped Manifold Quaternion
open Set SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : X → ℍ[ℝ]}

/-- Parallel gauge transformations keep the connection. -/
theorem gaugeTransform_eq_of_covForm_eq_zero (hu : u ∈ F.gaugeGroup) (h : F.covForm A u = 0) :
    F.gaugeTransform u A = A := by
  refine funext fun x => PiLp.ext fun i => ?_
  have h1 : F.deriv i u x + ⁅A x i, u x⁆ = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun h x)
  rw [gaugeTransform_apply, eq_neg_of_add_eq_zero_left h1, Ring.lie_def, neg_sub, mul_sub,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul]
  abel

/-- **The length of a parallel section is constant.** -/
theorem norm_eq_of_covForm_eq_zero [I.Boundaryless] [ConnectedSpace X] (hA : F.forms.IsSmooth A)
    (hu : F.IsSmooth u) (h : F.covForm A u = 0) (x y : X) : ‖u x‖ = ‖u y‖ :=
  MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA).toMetricBundle) isOpen_univ
    isPreconnected_univ (fun z _ => hu.isDiffAt z) (fun z _ i => (deriv_recentre hA i u z).trans
      (congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun h z)))
    (mem_univ x) (mem_univ y)

end QuaternionBundle

variable [I.Boundaryless] [CompactSpace (Cover I X)] [MeasurableSpace E] [BorelSpace E]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B : Form}
  {r : X → ℍ[ℝ]} {γ : X → ℍ[ℝ]}

/-- **Irreducible connections have no parallel sections.** -/
theorem IsSphere.eq_zero_of_covForm_eq_zero [ConnectedSpace X] (h : IsSphere V G A₀ R F r)
    (hB : B ∈ configurationSpace V G A₀) (hi : IsIrreducible V B) (hγ : F.IsSmooth γ)
    (h0 : ∀ x, (γ x).re = 0) (e : F.covForm (toForm V R r F (B - A₀)) γ = 0) : γ = 0 := by
  have hb := h.isConnection_toForm hB
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hx : ‖γ x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : ‖γ x‖⁻¹ • γ ∈ F.gaugeGroup := ⟨hγ.const_smul _, fun y => by
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm,
      QuaternionBundle.norm_eq_of_covForm_eq_zero hb.1 hγ e y x, inv_mul_cancel₀ hx]⟩
  have h1 := (QuaternionBundle.covForm_smul _ hγ ‖γ x‖⁻¹).trans
    ((congrArg (‖γ x‖⁻¹ • ·) e).trans (smul_zero _))
  obtain ⟨g, hg, hgu, h2⟩ := h.exists_gaugeTransform_eq hu
  obtain ⟨y, -, hy⟩ := mem_closure_iff.1 (h.dense (lift x)) univ isOpen_univ (mem_univ _)
  have h3 : (g (r (proj y))).re = 0 := by
    rw [hgu _ hy, Pi.smul_apply, Quaternion.re_smul, h0, smul_zero]
  rcases hi g hg fun i q hq => by
    rw [h2 B hB i q hq, QuaternionBundle.gaugeTransform_eq_of_covForm_eq_zero hu h1, Pi.add_apply,
      Pi.add_apply, h.ofForm_toForm _ _ hq, Pi.sub_apply, Pi.sub_apply, add_sub_cancel] with h4 | h4
  · rw [h4 _ hy] at h3
    simp at h3
  · rw [h4 _ hy] at h3
    simp at h3

end FurtherProofs.Orbifold
