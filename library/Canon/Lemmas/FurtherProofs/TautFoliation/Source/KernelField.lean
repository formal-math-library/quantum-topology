/-
Curves that stay in closed sets, short flows, and projections to the kernels of one-forms.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzForm
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Curves in the kernel of a Lipschitz form on a normed space

A Lipschitz field has a flow for a short time.  This is applied to the projections of constant
fields to the kernel of a Lipschitz one-form.  A closed set that is left by none of these flows is
left by no curve in the kernel.

## Main definitions

* `FurtherProofs.TautFoliation.projAlong n B`: the projection along `n` to the kernel of `B`.

## Main results

* `mem_of_exists_hasDerivWithinAt`: a curve does not leave a closed set from whose points start
  curves in the set with nearly the same velocity.
* `exists_flow_of_lipschitzOnWith`: the flow of a Lipschitz field.
-/

open Set Filter Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve stays in a closed set from whose points start curves in the set with nearly the same
velocity. -/
theorem mem_of_exists_hasDerivWithinAt [ProperSpace E] {K : Set E} (hK : IsClosed K)
    {z z' : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (hz : ContinuousOn z (Icc a b))
    (hz' : ∀ t ∈ Ico a b, HasDerivWithinAt z (z' t) (Ici t) t) (ha : z a ∈ K)
    (h : ∀ t ∈ Ico a b, ∀ p ∈ K, dist (z t) p ≤ dist (z t) (z a) → ∃ q : ℝ → E, ∃ w, q 0 = p ∧
      HasDerivWithinAt q w (Ici 0) 0 ∧ (∀ᶠ s in 𝓝[>] 0, q s ∈ K) ∧
      ‖z' t - w‖ ≤ L * dist (z t) p) : z b ∈ K := by
  refine (hK.mem_iff_infDist_zero ⟨_, ha⟩).2 (le_antisymm ?_ infDist_nonneg)
  have h1 := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => infDist (z t) K)
    (f' := fun t => L * infDist (z t) K) (δ := 0) (K := L) (ε := 0)
    ((continuous_infDist_pt K).comp_continuousOn hz) (fun t ht r hr => ?_)
    (infDist_zero_of_mem ha).le (fun t _ => (add_zero _).ge) b (right_mem_Icc.2 hab)
  · rwa [gronwallBound_ε0_δ0] at h1
  obtain ⟨p, hp, hd⟩ := hK.exists_infDist_eq_dist ⟨_, ha⟩ (z t)
  obtain ⟨q, w, hq, hqw, hqK, hw⟩ := h t ht p hp (hd ▸ infDist_le_dist_of_mem ha)
  have h2 : HasDerivWithinAt (fun s => z s - q (s - t)) (z' t - w) (Ici t) t := by
    refine (hz' t ht).sub ?_
    have h3 : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Ici t) t :=
      ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
    exact one_smul ℝ w ▸ hqw.scomp_of_eq t h3 (fun s hs => mem_Ici.2 (sub_nonneg.2 hs))
      (sub_self t).symm
  have h4 : ∀ᶠ s in 𝓝[>] t, q (s - t) ∈ K := by
    have : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => mem_Ioi.2 (sub_pos.2 hs)⟩
      simpa using (continuous_sub_right t).tendsto t
    exact this.eventually hqK
  refine ((h2.liminf_right_slope_norm_le (hw.trans_lt (hd ▸ hr))).and_eventually
    (h4.and self_mem_nhdsWithin)).mono fun s ⟨h5, h6, h7⟩ => lt_of_le_of_lt ?_ h5
  have h8 : (0 : ℝ) < s - t := sub_pos.2 h7
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (inv_nonneg.2 h8.le)
  · exact (infDist_le_dist_of_mem h6).trans (dist_eq_norm _ _).le
  · rw [hd, sub_self, hq, dist_eq_norm]

/-- A field that is Lipschitz near a point has a flow near this point, for a short time. -/
theorem exists_flow_of_lipschitzOnWith [CompleteSpace E] {f : E → E} {z : E}
    (hf : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) {V : Set E} (hV : V ∈ 𝓝 z) :
    ∃ φ : E × ℝ → E, ∃ r > 0, ∃ τ > 0, (∀ x ∈ closedBall z r, φ (x, 0) = x ∧
      ∀ t ∈ Icc 0 τ, φ (x, t) ∈ V ∧
        HasDerivWithinAt (fun t => φ (x, t)) (f (φ (x, t))) (Icc 0 τ) t) ∧
      ContinuousOn φ (closedBall z r ×ˢ Icc 0 τ) := by
  obtain ⟨K, U, hU, hf⟩ := hf
  obtain ⟨a, ha, haU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU
    ((hf.continuousOn.continuousAt hU).norm.eventually (ge_mem_nhds (lt_add_one _))))
  set C : ℝ≥0 := .mk (‖f z‖ + 1) (by positivity)
  have hC : 0 < C := by
    rw [← NNReal.coe_pos]
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  set ε : ℝ := a / 2 / C
  have hε : 0 < ε := by positivity
  have h1 : IsPicardLindelof (fun _ => f) (tmin := 0) (tmax := ε) ⟨0, left_mem_Icc.2 hε.le⟩ z
      (.mk a ha.le) (.mk (a / 2) (by positivity)) C K := by
    refine .of_time_independent (fun x hx => (haU hx).2) (hf.mono fun x hx => (haU hx).1) ?_
    have h2 : (C : ℝ) * ε = a / 2 := mul_div_cancel₀ _ (NNReal.coe_pos.2 hC).ne'
    show (C : ℝ) * max (ε - 0) (0 - 0) ≤ a - a / 2
    rw [sub_zero, sub_zero, max_eq_left hε.le]
    linarith
  obtain ⟨φ, hφ, hc⟩ := h1.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hz : z ∈ closedBall z (a / 2) := mem_closedBall_self (by positivity)
  obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hc (z, 0) ⟨hz, left_mem_Icc.2 hε.le⟩).preimage_mem_nhdsWithin (t := V) (by rwa [(hφ z hz).1]))
  obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  have h2 : closedBall z (min (a / 2) δ) ⊆ closedBall z (a / 2) :=
    closedBall_subset_closedBall (min_le_left _ _)
  have h3 : Icc 0 (min ε δ) ⊆ Icc 0 ε := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨φ, _, lt_min (half_pos ha) hδ, _, lt_min hε hδ, fun x hx => ⟨(hφ x (h2 hx)).1,
    fun t ht => ⟨hWV ⟨hδW ?_, h2 hx, h3 ht⟩, ((hφ x (h2 hx)).2 t (h3 ht)).mono h3⟩⟩,
    hc.mono (prod_mono h2 h3)⟩
  rw [← closedBall_prod_same]
  refine ⟨closedBall_subset_closedBall (min_le_right _ _) hx, ?_⟩
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg ht.1]
  exact ht.2.trans (min_le_right _ _)

/-- The projection to the kernel of a one-form along the direction `n`. -/
def projAlong (n : E) (B : E [⋀^Fin 1]→L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (B fun _ => n)⁻¹ •
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
      B).smulRight n

theorem projAlong_apply (n : E) (B : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    projAlong n B v = v - (B (fun _ => v) / B (fun _ => n)) • n := by
  rw [div_eq_inv_mul, mul_smul]
  rfl

theorem contDiffAt_projAlong {n : E} {B : E [⋀^Fin 1]→L[ℝ] ℝ} (hB : B (fun _ => n) ≠ 0) :
    ContDiffAt ℝ ∞ (projAlong n) B := by
  have h1 : ContDiffAt ℝ ∞ (fun B : E [⋀^Fin 1]→L[ℝ] ℝ => B fun _ => n) B :=
    (ContinuousAlternatingMap.apply ℝ E ℝ fun _ : Fin 1 => n).contDiff.contDiffAt
  exact contDiffAt_const.sub ((h1.fun_inv hB).smul
    (((ContinuousLinearMap.smulRightL ℝ E E).flip n ∘L (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        ).contDiff.contDiffAt)

/-- The projections to the kernels of the forms of a Lipschitz family are Lipschitz. -/
theorem exists_norm_projAlong_sub_le {A : E → E [⋀^Fin 1]→L[ℝ] ℝ} {z n : E}
    (hA : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K A U) (hn : A z (fun _ => n) ≠ 0) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 z, ∀ x ∈ U, A x (fun _ => n) ≠ 0 ∧ ∀ y ∈ U, ∀ v,
      ‖projAlong n (A x) v - projAlong n (A y) v‖ ≤ L * ‖x - y‖ * ‖v‖ := by
  have hc : ContinuousAt A z := by
    obtain ⟨K, U, hU, hA⟩ := hA
    exact hA.continuousOn.continuousAt hU
  obtain ⟨L, U, hU, hL⟩ := exists_lipschitzOnWith_comp hc hA
    ((contDiffAt_projAlong hn).of_le (by simp)).exists_lipschitzOnWith
  refine ⟨L, _, inter_mem hU ((((ContinuousAlternatingMap.apply ℝ E ℝ
    fun _ : Fin 1 => n).continuous.continuousAt.comp hc).eventually_ne hn)), fun x hx =>
      ⟨hx.2, fun y hy v => ?_⟩⟩
  exact ((projAlong n (A x) - projAlong n (A y)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hL.norm_sub_le hx.1 hy.1) (norm_nonneg v))

/-- The projection is to the kernel. -/
theorem apply_projAlong {n : E} {B : E [⋀^Fin 1]→L[ℝ] ℝ} (hB : B (fun _ => n) ≠ 0) (v : E) :
    B (fun _ => projAlong n B v) = 0 := by
  have h : ∀ w, B (fun _ => w) = (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := ℝ) (0 : Fin 1)).symm B w := fun _ => rfl
  rw [projAlong_apply, h, map_sub, map_smul, ← h, ← h, smul_eq_mul, div_mul_cancel₀ _ hB, sub_self]

/-- The projection does not move the kernel. -/
theorem projAlong_eq_self {n v : E} {B : E [⋀^Fin 1]→L[ℝ] ℝ} (hv : B (fun _ => v) = 0) :
    projAlong n B v = v := by
  rw [projAlong_apply, hv, zero_div, zero_smul, sub_zero]

/-- A curve whose velocity is the projection of a fixed vector is straight up to a motion in the
direction of the projection. -/
theorem exists_eq_add_smul {n e : E} {B : ℝ → E [⋀^Fin 1]→L[ℝ] ℝ} {g : ℝ → E}
    (hn : B 0 (fun _ => n) ≠ 0)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (projAlong n (B t) e) (Icc 0 1) t) :
    ∃ ζ ζ' : ℝ → ℝ, ζ 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ζ (ζ' t) (Icc 0 1) t ∧
      g t = g 0 + t • e + ζ t • n ∧ projAlong n (B t) e = e + ζ' t • n := by
  let l : E →L[ℝ] ℝ := (B 0 fun _ => n)⁻¹ • (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := E) (F := ℝ) (0 : Fin 1)).symm (B 0)
  have hl : l n = 1 := inv_mul_cancel₀ hn
  let ζ' : ℝ → ℝ := fun t => -(B t (fun _ => e) / B t (fun _ => n))
  have he : ∀ t, projAlong n (B t) e = e + ζ' t • n := fun t => by
    rw [projAlong_apply, neg_smul, sub_eq_add_neg]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => g t - g 0 - t • e) (ζ' t • n)
      (Icc 0 1) t := fun t ht => by
    have := ((hg t ht).sub_const (g 0)).sub ((hasDerivWithinAt_id t (Icc 0 1)).smul_const e)
    rwa [he, one_smul, add_sub_cancel_left] at this
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => l (g t - g 0 - t • e)) (ζ' t)
      (Icc 0 1) t := fun t ht => by
    have := l.hasFDerivAt.comp_hasDerivWithinAt t (h1 t ht)
    rwa [map_smul, hl, smul_eq_mul, mul_one] at this
  refine ⟨_, ζ', by simp, fun t ht => ⟨h2 t ht, ?_, he t⟩⟩
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => g t - g 0 - t • e - l (g t - g 0 - t • e) • n) 0 (Icc 0 1) t := fun t ht => by
    have := (h1 t ht).sub ((h2 t ht).smul_const n)
    rwa [sub_self] at this
  have h4 := constant_of_has_deriv_right_zero (fun t ht => (h3 t ht).continuousWithinAt)
    (fun t ht => (h3 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) t ht
  simp only [sub_self, zero_smul, map_zero] at h4
  rw [sub_eq_zero] at h4
  rw [← h4]
  abel

end FurtherProofs.TautFoliation
