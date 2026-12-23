/-
Connections over a cobordism as one-forms on a vector space.
-/
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.FrameCircle

/-!
# Connections over a cobordism in coordinates

A connection over an open part of `ℝ × S³` is extended along the rays of the quaternions.  So it is
a connection on an open part of a vector space, which is flat where the given one is.

## Main definition

* `FurtherProofs.InstantonKnot.cylinderForm`: the one-form.

## Main results

* `FurtherProofs.InstantonKnot.isConnectionOn_cylinderForm`: it is a smooth connection.
* `FurtherProofs.InstantonKnot.formCurvature_cylinderForm`: flat connections.
* `FurtherProofs.InstantonKnot.IsAdjointFrame.apply_mul_two_pi_cylinderForm`: parallel frames
  along closed curves.
-/

open scoped Quaternion ContDiff Real
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.PropertyP (IsConnectionOn IsImaginaryPath transport)
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The one-form `γ dt + b` over `ℝ × S³`, pulled back along `(t, y) ↦ (t, y / |y|)`. -/
def cylinderForm (A : PairPath) (q : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).smulRight ((A q.1).1 (‖q.2‖⁻¹ • q.2)) +
    (radialForm (A q.1).2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])

variable {A : PairPath} {W : ℝ → Set ℍ[ℝ]} {O : Set (ℝ × ℍ[ℝ])} {q : ℝ × ℍ[ℝ]}

theorem cylinderForm_apply (A : PairPath) (q v : ℝ × ℍ[ℝ]) : cylinderForm A q v =
    v.1 • (A q.1).1 (‖q.2‖⁻¹ • q.2) + radialForm (A q.1).2 q.2 v.2 := rfl

/-- The values on combinations of the frame `(∂/∂t, e₁, e₂, e₃)`. -/
theorem cylinderForm_frame (A : PairPath) (hq : ‖q.2‖ = 1) (c : Fin 4 → ℝ) :
    cylinderForm A q (c 0, ∑ a : Fin 3, c a.succ • (q.2 * imUnit a)) =
      ∑ ν, c ν • component A ν q.1 q.2 := by
  rw [cylinderForm_apply, Fin.sum_univ_succ (n := 3), map_sum, hq, inv_one, one_smul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul, radialForm_frame _ a hq]
  rfl

/-- The values along a curve. -/
theorem alongCurveCylinder_eq {c : ℝ → ℝ × ℍ[ℝ]} {τ : ℝ} (hc : DifferentiableAt ℝ c τ)
    (h1 : ‖(c τ).2‖ = 1) : alongCurveCylinder A c τ = cylinderForm A (c τ) (deriv c τ) := by
  have h2 : HasDerivAt (fun s => (c s).1) (deriv c τ).1 τ :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt τ hc.hasDerivAt
  have h3 : HasDerivAt (fun s => (c s).2) (deriv c τ).2 τ :=
    (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt τ hc.hasDerivAt
  rw [cylinderForm_apply, alongCurveCylinder, alongCurve_eq_radialForm _ (fun s => (c s).2) h1,
    h1, inv_one, one_smul, h2.deriv, h3.deriv]

/-- **The holonomy** as the solution of the equation of parallel transport. -/
theorem holonomyCylinder_eq {c : ℝ → ℝ × ℍ[ℝ]} (hc : Differentiable ℝ c) (h1 : ∀ τ, ‖(c τ).2‖ = 1)
    (h : IsImaginaryPath fun τ => cylinderForm A (c τ) (deriv c τ)) : holonomyCylinder A c =
      transport (fun τ => cylinderForm A (c τ) (deriv c τ)) (2 * π) := by
  set b := fun τ => cylinderForm A (c τ) (deriv c τ)
  have hA (τ) : alongCurveCylinder A c τ = b τ := alongCurveCylinder_eq (hc τ) (h1 τ)
  have hu : IsTransportCylinder A c (2 * π) (transport b) :=
    ⟨PropertyP.transport_zero h.continuous, fun τ _ => by
      rw [hA, neg_mul]
      exact (PropertyP.hasDerivAt_transport h.continuous τ).hasDerivWithinAt⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  have h2 : ∃! v, ∃ u', IsTransportCylinder A c (2 * π) u' ∧ u' (2 * π) = v :=
    ⟨_, ⟨_, hu, rfl⟩, fun v ⟨u', hu', e⟩ => e ▸
      eqOn_of_hasDerivWithinAt_neg_mul (α := alongCurveCylinder A c) (K := K)
        (fun τ hτ => (hA τ).symm ▸ hK τ (Ico_subset_Icc_self hτ)) hu'.2 hu.2
          (hu'.1.trans hu.1.symm) ⟨by positivity, le_rfl⟩⟩
  rw [holonomyCylinder, dif_pos h2, h2.unique h2.choose_spec.1 ⟨_, hu, rfl⟩]

/-- **Parallel frames along closed curves** over `ℝ × S³`: after `m` turns a frame is conjugated by
the `m`-th power of the holonomy. -/
theorem IsAdjointFrame.apply_mul_two_pi_cylinderForm {c : ℝ → ℝ × ℍ[ℝ]} {R : ℝ → automorphisms}
    (hc : ContDiff ℝ ∞ c) (h1 : ∀ τ, ‖(c τ).2‖ = 1) (hper : ∀ τ, c (τ + 2 * π) = c τ)
    (hR : ∀ τ, IsAdjointFrame (cylinderForm A) c R τ) (m : ℕ) (p : ℍ[ℝ]) :
    ‖holonomyCylinder A c‖ = 1 ∧ (R (m * (2 * π))).1 p =
      holonomyCylinder A c ^ m * (R 0).1 p * star (holonomyCylinder A c ^ m) := by
  have h2 := isImaginaryPath hc hR
  rw [holonomyCylinder_eq (hc.differentiable (by simp)) h1 h2]
  exact ⟨h2.norm_transport _, apply_mul_two_pi hc hper hR m p⟩

section Smooth

variable (hA : ∀ μ, IsSmoothOver W (component A μ)) (hO : IsOpen O)
  (hOW : ∀ q ∈ O, q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ W q.1)
include hA hO hOW

private theorem contDiffAt_radial (hq : q ∈ O) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℍ[ℝ] => component A μ z.1 (‖z.2‖⁻¹ • z.2)) q :=
  (hA μ q (hOW q hq).2).contDiffAt (mem_of_superset (hO.mem_nhds hq) fun z hz => (hOW z hz).2)

theorem contDiffAt_cylinderForm (hq : q ∈ O) : ContDiffAt ℝ ∞ (cylinderForm A) q := by
  have h1 (a : Fin 3) : ContDiffAt ℝ ∞ (coframe a) q.2 :=
    ContDiffAt.smul (f := fun y : ℍ[ℝ] => (‖y‖ ^ 2)⁻¹) (g := fun y => innerSL ℝ (y * imUnit a))
      ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero _ (norm_ne_zero_iff.2 (hOW q hq).1)))
      ((innerSL ℝ (E := ℍ[ℝ])).contDiff.contDiffAt.comp q.2 (contDiffAt_id.mul contDiffAt_const))
  exact (contDiffAt_const.smulRight (contDiffAt_radial hA hO hOW hq 0)).add
    ((ContDiffAt.sum fun a _ => ((h1 a).comp q contDiffAt_snd).smulRight
      (contDiffAt_radial hA hO hOW hq a.succ)).clm_comp contDiffAt_const)

/-- **The one-form is a smooth connection.** -/
theorem isConnectionOn_cylinderForm (hre : ∀ μ t, ∀ x ∈ W t, (component A μ t x).re = 0) :
    IsConnectionOn (cylinderForm A) O := by
  refine ⟨fun q hq => (contDiffAt_cylinderForm hA hO hOW hq).contDiffWithinAt, fun q v hq => ?_⟩
  have h1 : ((A q.1).1 (‖q.2‖⁻¹ • q.2)).re = 0 := hre 0 _ _ (hOW q hq).2
  have h2 : (radialForm (A q.1).2 q.2 v.2).re = 0 :=
    re_radialForm (V := W q.1) (fun a x hx => hre a.succ _ x hx) (hOW q hq).2 v.2
  simp [cylinderForm_apply, h1, h2]

omit hO in
/-- The components of a slice are smooth. -/
private theorem smoothOn_slice (t : ℝ) (μ : Fin 4) :
    SmoothOn (component A μ t) {x | ∃ y, (t, y) ∈ O ∧ ‖y‖⁻¹ • y = x} := by
  rintro x ⟨y, hy, hx⟩
  refine ((hA μ) (t, x) ((congrArg (· ∈ W t) hx).mp (hOW _ hy).2)).comp x
    (contDiffWithinAt_const.prodMk contDiffWithinAt_id) ?_
  rintro z ⟨y, hy, hz⟩
  exact (congrArg (· ∈ W t) hz).mp (hOW _ hy).2

/-- **Flat connections.** -/
theorem formCurvature_cylinderForm (hflat : ∀ q ∈ O, ∀ k,
      curvatureElectric A q.1 k (‖q.2‖⁻¹ • q.2) = 0 ∧
        curvatureForm (A q.1).2 k (‖q.2‖⁻¹ • q.2) = 0) (hq : q ∈ O) (v w : ℝ × ℍ[ℝ]) :
    formCurvature (cylinderForm A) q v w = 0 := by
  obtain ⟨t, y⟩ := q
  set V : Set ℍ[ℝ] := {x | ∃ y, (t, y) ∈ O ∧ ‖y‖⁻¹ • y = x}
  set O' : Set ℍ[ℝ] := Prod.mk t ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (Continuous.prodMk_right t)
  have hOV : ∀ z ∈ O', z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V := fun z hz => ⟨(hOW _ hz).1, z, hz, rfl⟩
  have hy0 : y ≠ 0 := (hOW _ hq).1
  have hB (a : Fin 3) : SmoothOn ((A t).2 a) V := smoothOn_slice hA hOW t a.succ
  have hc : SmoothOn (A t).1 V := smoothOn_slice hA hOW t 0
  set L := fderiv ℝ (cylinderForm A) (t, y)
  have hL : HasFDerivAt (cylinderForm A) L (t, y) :=
    ((contDiffAt_cylinderForm hA hO hOW hq).differentiableAt (by simp)).hasFDerivAt
  -- the derivative along the slice
  have h1 (u : ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) : L (0, u) w =
      w.1 • fderiv ℝ (fun z => (A t).1 (‖z‖⁻¹ • z)) y u +
        fderiv ℝ (radialForm (A t).2) y u w.2 := by
    have h2 : HasFDerivAt (fun z => cylinderForm A (t, z) w)
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] w).comp (L.comp (.inr ℝ ℝ ℍ[ℝ]))) y :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp y
        (HasFDerivAt.comp y (g := cylinderForm A) hL (hasFDerivAt_prodMk_right t y))
    have h3 := ((contDiffAt_component (B := fun _ => (A t).1) (fun _ => hc) hO' hOV hq
      0).differentiableAt (by simp)).hasFDerivAt
    have h4 := ((contDiffAt_radialForm hB hO' hOV hq).differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L u) (h2.unique ((h3.const_smul w.1).add
      ((ContinuousLinearMap.apply ℝ ℍ[ℝ] w.2).hasFDerivAt.comp y h4)))
  -- the derivative in the direction of the time
  have h2 (w : ℝ × ℍ[ℝ]) : L (1, 0) w = w.1 • deriv (fun s => (A s).1 (‖y‖⁻¹ • y)) t +
      ∑ a, coframe a y w.2 • deriv (fun s => (A s).2 a (‖y‖⁻¹ • y)) t := by
    have h3 : HasDerivAt (fun s : ℝ => (s, y)) ((1, 0) : ℝ × ℍ[ℝ]) t :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h4 : HasDerivAt (fun s => cylinderForm A (s, y) w) (L (1, 0) w) t :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp_hasDerivAt t
        (HasFDerivAt.comp_hasDerivAt t (l := cylinderForm A) hL h3)
    have h5 (μ : Fin 4) : HasDerivAt (fun s => component A μ s (‖y‖⁻¹ • y))
        (deriv (fun s => component A μ s (‖y‖⁻¹ • y)) t) t :=
      (DifferentiableAt.comp t (g := fun z : ℝ × ℍ[ℝ] => component A μ z.1 (‖z.2‖⁻¹ • z.2))
        ((contDiffAt_radial hA hO hOW hq μ).differentiableAt (by simp))
          h3.differentiableAt).hasDerivAt
    refine h4.unique (((h5 0).const_smul w.1).add (HasDerivAt.fun_sum (u := Finset.univ)
      fun a _ => (h5 (Fin.succ a)).const_smul (coframe a y w.2)) |>.congr_of_eventuallyEq
        (.of_forall fun s => (cylinderForm_apply A (s, y) w).trans
          (congrArg (_ + ·) (radialForm_apply _ _ _))))
  -- the mixed part
  have h3 (u : ℍ[ℝ]) : ∑ a, coframe a y u • deriv (fun s => (A s).2 a (‖y‖⁻¹ • y)) t -
      fderiv ℝ (fun z => (A t).1 (‖z‖⁻¹ • z)) y u +
        ⁅(A t).1 (‖y‖⁻¹ • y), radialForm (A t).2 y u⁆ = 0 := by
    obtain ⟨P, rfl⟩ : ∃ P, u = y * P := ⟨y⁻¹ * u, (mul_inv_cancel_left₀ hy0 u).symm⟩
    have h4 (a : Fin 3) : deriv (fun s => (A s).2 a (‖y‖⁻¹ • y)) t =
        SingularInstanton.frameDeriv a (A t).1 (‖y‖⁻¹ • y) +
          ⁅(A t).2 a (‖y‖⁻¹ • y), (A t).1 (‖y‖⁻¹ • y)⁆ := sub_eq_zero.1 (hflat _ hq a).1
    have h5 := fderiv_component (B := fun _ => (A t).1) (fun _ => hc) hO' hOV hq 0 P
    rw [h5]
    simp only [h4, coframe_mul _ hy0, radialForm_apply, Fin.sum_univ_three, Ring.lie_def,
      smul_add, smul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  have h4 := radialForm_flat hB (fun a x ⟨z, hz, hx⟩ => hx ▸ (hflat _ hz a).2) hO' hOV hq v.2 w.2
  have h5 (v : ℝ × ℍ[ℝ]) : L v = v.1 • L (1, 0) + L (0, v.2) := by
    rw [← map_smul, ← map_add]
    simp
  have h6 := h3 v.2
  have h7 := h3 w.2
  rw [formCurvature, h5 v, h5 w]
  simp only [add_apply, smul_apply, h1, h2, cylinderForm_apply]
  simp only [Ring.lie_def] at h6 h7
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) v.1 • h7 - w.1 • h6 + h4

end Smooth

end FurtherProofs.InstantonKnot
