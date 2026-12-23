/-
Covariant derivatives of curvature with a parallel direction.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.RadialFrame

/-!
# Curvature with a parallel direction

Let a function with values in the quaternions be, in a frame, the product of a smooth real function
and a field of unit quaternions which is parallel where the factor does not vanish.  Then its
covariant derivatives are bounded, also if the frame and the field are only given on a dense part.

## Main results

* `FurtherProofs.InstantonKnot.exists_iteratedCovDeriv_eq`: the covariant derivatives.
* `FurtherProofs.InstantonKnot.exists_norm_iteratedCovDeriv_le`: they are bounded.
-/

open Set Metric Filter Topology Module Manifold
open FurtherProofs.PropertyP.Local (formCurvature)
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : E → automorphisms}

/-- The derivative of a function in a frame is the covariant derivative. -/
theorem IsFrameChange.fderiv_apply_apply {β α : E →L[ℝ] ℍ[ℝ]}
    (h : IsFrameChange (I := 𝓘(ℝ, E)) x β α r) {f : E → ℍ[ℝ]} (hf : DifferentiableAt ℝ f x)
    (v : E) :
    fderiv ℝ (fun z => (r z).1 (f z)) x v =
      (r x).1 (fderiv ℝ f x v + ⁅β v, f x⁆) - ⁅α v, (r x).1 (f x)⁆ := by
  have h1 := mfderiv_apply_apply h.contMDiffAt hf.mdifferentiableAt (h.mfderiv_apply (f x) v)
    (congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L v) mfderiv_eq_fderiv)
  rw [mfderiv_eq_fderiv] at h1
  rw [map_add, add_comm, add_sub_right_comm]
  exact h1

variable {α b : E → E →L[ℝ] ℍ[ℝ]} {D U W : Set E} {n F : E → ℍ[ℝ]} {f : E → ℝ}

/-- **Covariant derivatives of a multiple of a function which is parallel** where the factor does
not vanish. -/
theorem exists_iteratedCovDeriv_eq (hU : IsOpen U) (hD : IsOpen D) (hW : IsOpen W) (hUW : U ⊆ W)
    (hb : ContDiffOn ℝ ∞ b U) (hα : ContDiffOn ℝ ∞ α (U ∩ D))
    (hr : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r)
    (hn : ContDiffOn ℝ ∞ n (U ∩ D)) (hf : ContDiffOn ℝ ∞ f W) (hF : ContDiffOn ℝ ∞ F U)
    (hfF : ∀ z ∈ U, z ∈ D → (r z).1 (F z) = f z • n z)
    (hfn : ∀ z ∈ U, z ∈ D → f z ≠ 0 → ∀ v, fderiv ℝ n z v + ⁅α z v, n z⁆ = 0) (l : List E) :
    ∃ φ : E → ℝ, ContDiffOn ℝ ∞ φ W ∧ (∀ z ∈ U, z ∈ D → φ z ≠ 0 → ∀ v,
      fderiv ℝ n z v + ⁅α z v, n z⁆ = 0) ∧
        ∀ z ∈ U, z ∈ D → (r z).1 (iteratedCovDeriv b F l z) = φ z • n z := by
  induction l with
  | nil => exact ⟨f, hf, hfn, hfF⟩
  | cons v l ih =>
    obtain ⟨φ, hφ, hφn, hφF⟩ := ih
    have hUD := hU.inter hD
    refine ⟨fun z => fderiv ℝ φ z v, (hφ.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const,
      fun z hz hzD h0 w => ?_, fun z hz hzD => ?_⟩
    · -- the point is a limit of points at which the factor does not vanish
      have h1 : ∃ᶠ y in 𝓝 z, φ y ≠ 0 := fun h => h0 (by
        have h2 : φ =ᶠ[𝓝 z] fun _ => 0 := h.mono fun y hy => not_not.1 hy
        exact congrArg (fun L : E →L[ℝ] ℝ => L v) (h2.fderiv_eq.trans (fderiv_const_apply 0)))
      have h2 : ContinuousOn (fun y => fderiv ℝ n y w + ⁅α y w, n y⁆) (U ∩ D) := by
        have h3 : ContinuousOn (fun y => α y w) (U ∩ D) :=
          hα.continuousOn.clm_apply continuousOn_const
        exact ((hn.continuousOn_fderiv_of_isOpen hUD (by simp)).clm_apply continuousOn_const).add
          ((h3.mul hn.continuousOn).sub (hn.continuousOn.mul h3))
      refine tendsto_nhds_unique_of_frequently_eq (h2.continuousAt (hUD.mem_nhds ⟨hz, hzD⟩))
        continuousAt_const ((h1.and_eventually (hUD.mem_nhds ⟨hz, hzD⟩)).mono fun y hy => ?_)
      exact hφn y hy.2.1 hy.2.2 hy.1 w
    · have h1 := (contDiffOn_iteratedCovDeriv hU hb hF l).contDiffAt (hU.mem_nhds hz)
      have h2 := (hr z hz hzD).fderiv_apply_apply (h1.differentiableAt (by simp)) v
      have h3 : (fun y => (r y).1 (iteratedCovDeriv b F l y)) =ᶠ[𝓝 z] fun y => φ y • n y :=
        eventually_of_mem (hUD.mem_nhds ⟨hz, hzD⟩) fun y hy => hφF y hy.1 hy.2
      have h4 := ((hφ.contDiffAt (hW.mem_nhds (hUW hz))).differentiableAt
        (by simp)).hasFDerivAt.fun_smul ((hn.contDiffAt (hUD.mem_nhds ⟨hz, hzD⟩)).differentiableAt
          (by simp)).hasFDerivAt
      have h5 : φ z • (fderiv ℝ n z v + ⁅α z v, n z⁆) = 0 := by
        by_cases h0 : φ z = 0
        · rw [h0, zero_smul]
        · rw [hφn z hz hzD h0 v, smul_zero]
      rw [h3.fderiv_eq, h4.fderiv, hφF z hz hzD] at h2
      refine (eq_add_of_sub_eq h2.symm).trans ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def, add_right_comm,
        ← smul_add, h5, zero_add]

/-- **The covariant derivatives are bounded.** -/
theorem exists_norm_iteratedCovDeriv_le (hU : IsOpen U) (hD : IsOpen D) (hDd : Dense D)
    (hW : IsOpen W) {K : Set E} (hK : IsCompact K) (hUK : U ⊆ K) (hKW : K ⊆ W)
    (hb : ContDiffOn ℝ ∞ b U) (hα : ContDiffOn ℝ ∞ α (U ∩ D))
    (hr : ∀ z ∈ U, z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r)
    (hn : ContDiffOn ℝ ∞ n (U ∩ D)) (hn1 : ∀ z ∈ U, z ∈ D → ‖n z‖ = 1) (hf : ContDiffOn ℝ ∞ f W)
    (hF : ContDiffOn ℝ ∞ F U) (hfF : ∀ z ∈ U, z ∈ D → (r z).1 (F z) = f z • n z)
    (hfn : ∀ z ∈ U, z ∈ D → f z ≠ 0 → ∀ v, fderiv ℝ n z v + ⁅α z v, n z⁆ = 0) (l : List E) :
    ∃ C, ∀ x ∈ U, ‖iteratedCovDeriv b F l x‖ ≤ C := by
  obtain ⟨φ, hφ, -, hφF⟩ := exists_iteratedCovDeriv_eq hU hD hW (hUK.trans hKW) hb hα hr hn hf hF
    hfF hfn l
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.mono hKW)
  refine ⟨C, fun x hx => not_lt.1 fun h => ?_⟩
  have h1 := (contDiffOn_iteratedCovDeriv hU hb hF l).continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨z, hzD, hz, hzU⟩ := ((mem_closure_iff_frequently.1 (hDd x)).and_eventually
    ((h1.norm.eventually (lt_mem_nhds h)).and (hU.mem_nhds hx))).exists
  refine hz.not_ge ?_
  rw [← (r z).1.norm_map, hφF z hzU hzD, norm_smul, hn1 z hzU hzD, mul_one]
  exact hC z (hUK hzU)

end FurtherProofs.InstantonKnot
