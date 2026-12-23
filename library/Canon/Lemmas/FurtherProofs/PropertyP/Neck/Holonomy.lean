/-
The change in time of the holonomies of a connection on a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Sheet

/-!
# The holonomies of a sheet as functions of the time

The holonomies of the slices of a sheet change with the time by the integral of the curvature along
the loops.

## Main results

* `FurtherProofs.PropertyP.IsFrameAlong.hasDerivAt_gaugeForm`: the components of a connection in a
  frame.
* `FurtherProofs.PropertyP.IsSheetFrame.hasDerivAt_holonomy`: the change of a holonomy.
* `FurtherProofs.PropertyP.loopTransport_mul`: the transport along a loop.
-/

open scoped ContDiff Quaternion Topology
open Set Complex MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {q : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} {U V : ℝ → ℍ[ℝ]}
  {T : ℍ[ℝ]}

/-- In a parallel frame a connection has no components along the slices. -/
theorem IsFrameAlong.gaugeForm_eq_zero {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {j : S →L[ℝ] F} {α : F → F →L[ℝ] ℍ[ℝ]} {g : F → ℍ[ℝ]}
    {W : Set F} (hg : IsFrameAlong j α W g) {x : F} (hx : x ∈ W) (s : S) :
    gaugeForm g α x (j s) = 0 := by
  rw [gaugeForm_apply, hg.fderiv_eq x s hx, mul_neg, mul_assoc, add_neg_cancel]

/-- **The other components** change along the slices by the curvature. -/
theorem IsFrameAlong.hasDerivAt_gaugeForm {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {j : S →L[ℝ] F} {α : F → F →L[ℝ] ℍ[ℝ]} {g : F → ℍ[ℝ]}
    {W : Set F} (hg : IsFrameAlong j α W g) (hα : IsConnectionOn α W) (hW : IsOpen W) {x : F}
    {s : S} {τ : ℝ} (hx : x + τ • j s ∈ W) (v : F) :
    HasDerivAt (fun τ : ℝ => gaugeForm g α (x + τ • j s) v)
      ((g (x + τ • j s))⁻¹ * formCurvature α (x + τ • j s) (j s) v * g (x + τ • j s)) τ := by
  have hg2 : ContDiffAt ℝ 2 g (x + τ • j s) :=
    (hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hα1 : ContDiffAt ℝ 1 α (x + τ • j s) :=
    (hα.contDiffOn.contDiffAt (hW.mem_nhds hx)).of_le (by simp)
  have hg0 : g (x + τ • j s) ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one _ hx])
  have hd : DifferentiableAt ℝ (gaugeForm g α) (x + τ • j s) :=
    (contDiffAt_gaugeForm (n := 1) hg2 hg0 hα1).differentiableAt one_ne_zero
  have h0 : fderiv ℝ (gaugeForm g α) (x + τ • j s) v (j s) = 0 := by
    have h1 : HasFDerivAt (fun y => gaugeForm g α y (j s)) _ (x + τ • j s) :=
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const (j s) _)
    have h2 : (fun y => gaugeForm g α y (j s)) =ᶠ[𝓝 (x + τ • j s)] fun _ => 0 :=
      (hW.eventually_mem hx).mono fun y hy => hg.gaugeForm_eq_zero hy s
    have h3 := h1.unique ((hasFDerivAt_const (0 : ℍ[ℝ]) _).congr_of_eventuallyEq h2)
    simpa using DFunLike.congr_fun h3 v
  rw [← formCurvature_gaugeForm hg2 hg0 hα1, formCurvature, h0, hg.gaugeForm_eq_zero hx, sub_zero,
    Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]
  have h4 : HasDerivAt (fun τ : ℝ => x + τ • j s) (j s) τ := by
    simpa using ((hasDerivAt_id τ).smul_const (j s)).const_add x
  have h5 := hd.hasFDerivAt.comp_hasDerivAt τ h4
  simpa using h5.clm_apply (hasDerivAt_const τ v)

/-- **The change of a holonomy** is the integral of the curvature along the loop. -/
theorem IsSheetFrame.hasDerivAt_holonomy (hα : IsSheetConnection q α)
    (hg : IsSheetFrame q α g U V T) {W : Set (ℝ × ℂ)} {v : ℂ} {p : ℍ[ℝ]} (hp : p ≠ 0)
    (hαp : ∀ x w, x ∈ sheet → α (x + (0, v)) w = p * α x w * p⁻¹) {X : ℝ → ℍ[ℝ]}
    (hX : ∀ x ∈ W, g (x + (0, v)) = p * g x * X x.1) (hc : ∀ t, (t, sheetCenter) ∈ W) {t : ℝ}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (t, sheetCenter) + τ • slice v ∈ cross) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {w : ℍ[ℝ]}
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, (g ((t, sheetCenter) + τ • slice v))⁻¹ *
      formCurvature α ((t, sheetCenter) + τ • slice v) (slice v) (1, 0) *
        g ((t, sheetCenter) + τ • slice v) = κ τ • w) :
    HasDerivAt X (X t * ((∫ τ in (0 : ℝ)..1, κ τ) • w)) t := by
  have hg0 : ∀ {x}, x ∈ cross → g x ≠ 0 := fun hx =>
    norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ hx])
  have hgd : ∀ {x}, x ∈ cross → DifferentiableAt ℝ g x := fun hx =>
    (hg.isFrameAlong.contDiffOn.contDiffAt (isOpen_cross.mem_nhds hx)).differentiableAt (by simp)
  -- the component in the direction of the time at the end of the loop
  have hb : gaugeForm g α ((t, sheetCenter) + slice v) (1, 0) = (∫ τ in (0 : ℝ)..1, κ τ) • w := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun τ : ℝ => gaugeForm g α ((t, sheetCenter) + τ • slice v) (1, 0))
      (f' := fun τ => κ τ • w) (fun τ hτ => by
        rw [uIcc_of_le zero_le_one] at hτ
        rw [← hF τ hτ]
        exact hg.isFrameAlong.hasDerivAt_gaugeForm
          (hα.isConnectionOn.mono cross_subset_sheet) isOpen_cross (hseg τ hτ) (1, 0))
      ((hκ.smul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul_const] at h1
    have h2 : gaugeForm g α (t, sheetCenter) (1, 0) = 0 := by
      rw [gaugeForm_apply, hg.fderiv_center, mul_neg, mul_assoc, add_neg_cancel]
    simp only [one_smul, zero_smul, add_zero, h2, sub_zero] at h1
    exact h1.symm
  have hder : ∀ z, (t, z) ∈ cross →
      HasDerivAt (fun s : ℝ => g (s, z)) (fderiv ℝ g (t, z) (1, 0)) t := fun z hz =>
    (hgd hz).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  have hc1 := center_mem_cross t
  have hc2 : (t, sheetCenter + v) ∈ cross := by simpa using hseg 1 (right_mem_Icc.2 zero_le_one)
  have hstar : ∀ s, star (g (s, sheetCenter)) * g (s, sheetCenter) = 1 := fun s => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hg.isFrameAlong.norm_eq_one _ (center_mem_cross s)]
    simp
  have hXe : X = fun s => star (g (s, sheetCenter)) * (p⁻¹ * g (s, sheetCenter + v)) :=
    funext fun s => by
      have h1 := hX _ (hc s)
      simp only [Prod.mk_add_mk, add_zero] at h1
      rw [h1, mul_assoc p, inv_mul_cancel_left₀ hp, ← mul_assoc, hstar, one_mul]
  have h1 := (conjugation.hasFDerivAt.comp_hasDerivAt t (hder _ hc1)).mul
    ((hder _ hc2).const_mul p⁻¹)
  rw [hXe]
  refine HasDerivAt.congr_deriv h1 ?_
  have h3 : fderiv ℝ g (t, sheetCenter + v) (1, 0) = g (t, sheetCenter + v) *
      ((∫ τ in (0 : ℝ)..1, κ τ) • w) - α (t, sheetCenter + v) (1, 0) * g (t, sheetCenter + v) := by
    rw [← hb, gaugeForm_apply, slice_apply, Prod.mk_add_mk, add_zero, mul_add, mul_assoc (_)⁻¹,
      mul_inv_cancel_left₀ (hg0 hc2), mul_inv_cancel_left₀ (hg0 hc2), add_sub_cancel_left]
  have h4 : α (t, sheetCenter + v) (1, 0) = p * α (t, sheetCenter) (1, 0) * p⁻¹ := by
    have h5 := hαp (t, sheetCenter) (1, 0) (cross_subset_sheet hc1)
    rwa [Prod.mk_add_mk, add_zero] at h5
  have h5 : star (α (t, sheetCenter) (1, 0)) = -α (t, sheetCenter) (1, 0) :=
    Quaternion.star_eq_neg.2 (hα.isConnectionOn.re _ _ (cross_subset_sheet hc1))
  rw [h3, h4, hg.fderiv_center]
  show star (-(_ * _)) * _ + star _ * _ = _
  rw [star_neg, star_mul, h5]
  simp only [mul_sub, mul_neg, neg_neg, mul_assoc, inv_mul_cancel_left₀ hp]
  abel

/-- The transport of the connection `α` along the loop through `x` in the direction `v`. -/
def loopTransport (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) (v x : ℝ × ℂ) : ℍ[ℝ] :=
  transport (fun s => α (x + s • v) v) 1

/-- A function which is parallel along a loop gives the transport along it. -/
theorem loopTransport_mul_of_fderiv {W : Set (ℝ × ℂ)} (hα : IsConnectionOn α W) (hW : IsOpen W)
    {v x : ℝ × ℂ} (hx : ∀ s : ℝ, x + s • v ∈ W) (hg : ∀ s : ℝ, DifferentiableAt ℝ g (x + s • v))
    (h : ∀ s : ℝ, fderiv ℝ g (x + s • v) v = -(α (x + s • v) v * g (x + s • v))) :
    loopTransport α v x * g x = g (x + v) := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hb : IsImaginaryPath fun s => α (x + s • v) v := by
    refine ⟨continuous_iff_continuousAt.2 fun s => ?_, fun s => hα.re _ _ (hx s)⟩
    exact ((hα.contDiffOn.contDiffAt (hW.mem_nhds (hx s))).continuousAt.comp
      (f := fun s : ℝ => x + s • v) (hl s).continuousAt).clm_apply continuousAt_const
  have h1 := hb.eq_transport_mul (u := fun s => g (x + s • v)) (fun s =>
    h s ▸ (hg s).hasFDerivAt.comp_hasDerivAt s (hl s)) 1
  simp only [one_smul, zero_smul, add_zero] at h1
  exact h1.symm

/-- A parallel frame gives the transport along the loops in the slices. -/
theorem loopTransport_mul {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {j : S →L[ℝ] ℝ × ℂ} {W : Set (ℝ × ℂ)} (hα : IsConnectionOn α W) (hW : IsOpen W)
    (hg : IsFrameAlong j α W g) {x : ℝ × ℂ} {v : S} (hx : ∀ s : ℝ, x + s • j v ∈ W) :
    loopTransport α (j v) x * g x = g (x + j v) :=
  loopTransport_mul_of_fderiv hα hW hx (fun s => (hg.contDiffOn.contDiffAt
    (hW.mem_nhds (hx s))).differentiableAt (by simp)) fun s => hg.fderiv_eq _ _ (hx s)

end FurtherProofs.PropertyP
