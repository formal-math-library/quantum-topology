/-
Frames of adjoint bundles in which a connection extends smoothly over a small set.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.FrameChange

/-!
# Smooth frames

A connection on an open dense part `D` of a manifold extends to a bundle over a point outside of `D`
if it has a frame near the point, on `D`, in which its potential extends smoothly.  Two such frames
belong to one bundle if they differ by a smooth function.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSmoothFrame`: frames in which a connection extends smoothly.
* `FurtherProofs.InstantonKnot.HasSmoothChange`: frames which differ by a smooth function.

## Main result

* `FurtherProofs.InstantonKnot.hasSmoothChange_of_toClm`: it is enough that the frames differ by a
  smooth linear map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]} {D : Set M} {r s : M → automorphisms} {x : M}

/-- Near `x` the function `r` is a frame on `D` in which the potential of the connection `α` is the
pull-back of a smooth one-form `b`, which is also defined outside of `D`. -/
def IsSmoothFrame (α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]) (D : Set M) (r : M → automorphisms)
    (x : M) : Prop :=
  ∃ (e : M → E) (b : E → E →L[ℝ] ℍ[ℝ]), ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) ∞ e z ∧
    ContDiffAt ℝ ∞ b (e z) ∧
      (z ∈ D → IsFrameChange z ((b (e z)).comp (mfderiv I 𝓘(ℝ, E) e z)) (α z) r)

theorem IsSmoothFrame.eventually (h : IsSmoothFrame α D r x) :
    ∀ᶠ z in 𝓝 x, IsSmoothFrame α D r z := by
  obtain ⟨e, b, h⟩ := h
  exact h.eventually_nhds.mono fun z hz => ⟨e, b, hz⟩

variable (I) in
/-- Near `x` the frames `r` and `s` on `D` differ by a smooth function. -/
def HasSmoothChange (D : Set M) (r s : M → automorphisms) (x : M) : Prop :=
  ∃ g : M → automorphisms, ∀ᶠ z in 𝓝 x,
    (∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => (g w).1 q) z) ∧ (z ∈ D → s z = r z * g z)

/-- The connection extends smoothly in parallel frames. -/
theorem IsAdjointFrameNear.isSmoothFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : V → V →L[ℝ] ℍ[ℝ]} {p : M → V} (h : IsAdjointFrameNear β p D r x)
    (hp : ContMDiff I 𝓘(ℝ, V) ∞ p) :
    IsSmoothFrame (fun z => (β (p z)).comp (mfderiv I 𝓘(ℝ, V) p z)) D r x := by
  refine ⟨0, 0, h.mono fun z hz => ⟨contMDiffAt_const, contDiffAt_const, fun hzD =>
    ⟨(hz hzD).contMDiffAt hp.contMDiffAt, fun q X => ?_⟩⟩⟩
  have h1 : (r z).1 ⁅(0 : ℍ[ℝ]), q⁆ = 0 := by
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero, map_zero]
  refine ((hz hzD).mfderiv_apply (hp.mdifferentiable (by simp) z) q X).trans ?_
  exact ((congrArg (· - ⁅β (p z) (mfderiv I 𝓘(ℝ, V) p z X), (r z).1 q⁆) h1).trans (zero_sub _)).symm

theorem hasSmoothChange_of_eventually_eq_mul {g : automorphisms}
    (h : ∀ᶠ z in 𝓝[D] x, s z = r z * g) : HasSmoothChange I D r s x :=
  ⟨fun _ => g, (eventually_nhdsWithin_iff.1 h).mono fun _ hz => ⟨fun _ => contMDiffAt_const, hz⟩⟩

/-- The isometries which respect products are automorphisms. -/
private theorem exists_toClm_eq {T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : ∀ q, ‖T q‖ = ‖q‖)
    (hT : ∀ p q, T (p * q) = T p * T q) : ∃ g : automorphisms, toClm g = T :=
  ⟨⟨LinearIsometry.toLinearIsometryEquiv ⟨T, h⟩ rfl, hT⟩, rfl⟩

/-- Frames differ by a smooth function if they do so as linear maps. -/
theorem hasSmoothChange_of_toClm (hD : Dense D) {G : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ G z ∧
      (z ∈ D → toClm ((r z)⁻¹ * s z) = G z)) : HasSmoothChange I D r s x := by
  have h1 : ∀ᶠ z in 𝓝 x, ∃ g : automorphisms, toClm g = G z := by
    filter_upwards [h.eventually_nhds] with z hz
    have h2 : ∃ᶠ w in 𝓝 z, ∃ g : automorphisms, toClm g = G w :=
      ((mem_closure_iff_frequently.1 (hD z)).and_eventually hz).mono fun w hw => ⟨_, hw.2.2 hw.1⟩
    have hG : ContinuousAt G z := hz.self_of_nhds.1.continuousAt
    have hc (q : ℍ[ℝ]) : ContinuousAt (fun w => G w q) z := hG.clm_apply continuousAt_const
    refine exists_toClm_eq (fun q => ?_) fun p q => ?_
    · refine tendsto_nhds_unique_of_frequently_eq (hc q).norm continuousAt_const (h2.mono ?_)
      rintro w ⟨g, hg⟩
      exact hg ▸ g.1.norm_map q
    · refine tendsto_nhds_unique_of_frequently_eq (g := fun w => G w p * G w q)
        (hc (p * q)) ((hc p).mul (hc q)) (h2.mono ?_)
      rintro w ⟨g, hg⟩
      exact hg ▸ g.2 p q
  classical
  refine ⟨fun z => if h : ∃ g : automorphisms, toClm g = G z then h.choose else 1, ?_⟩
  filter_upwards [h, h1.eventually_nhds] with z hz hz'
  have h2 {w : M} (hw : ∃ g : automorphisms, toClm g = G w) :
      toClm (if h : ∃ g : automorphisms, toClm g = G w then h.choose else 1) = G w := by
    rw [dif_pos hw]
    exact hw.choose_spec
  refine ⟨fun q => ?_, fun hzD => ?_⟩
  · refine (hz.1.clm_apply (contMDiffAt_const (c := q))).congr_of_eventuallyEq ?_
    filter_upwards [hz'] with w hw
    exact congrArg (fun T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => T q) (h2 hw)
  · refine (inv_mul_eq_iff_eq_mul.1 ?_)
    exact Subtype.ext (LinearIsometryEquiv.ext fun q => congrArg (fun T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => T q)
      ((hz.2 hzD).trans (h2 hz'.self_of_nhds).symm))

end FurtherProofs.InstantonKnot
