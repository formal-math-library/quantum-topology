/-
Gauges of connection forms by parallel transport along the rays from an affine subspace.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Holonomy

/-!
# Frames along rays

A frame of a connection form over an affine subspace is moved by parallel transport along the
segments from the points of the subspace.  The components of the form in the new frame are bounded
by those over the subspace and by the curvature along the segments.

## Main definitions

* `FurtherProofs.InstantonKnot.ThinCircle.rayPoint π b`: the point on a segment.
* `FurtherProofs.InstantonKnot.ThinCircle.rayDomain π b W`: the points whose segments are in `W`.

## Main result

* `FurtherProofs.InstantonKnot.ThinCircle.exists_rayFrame`: the frame.
-/

open scoped ContDiff Quaternion Topology
open Set Filter FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.ThinCircle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {π : F →L[ℝ] F} {b : F} {W : Set F}

variable (π b) in
/-- The point at the time `q.1` on the segment from the subspace to the point `q.2`. -/
def rayPoint (q : ℝ × F) : F :=
  (1 - q.1) • (π q.2 + b) + q.1 • q.2

variable (π b W) in
/-- The points which are joined to the subspace within `W`. -/
def rayDomain : Set F :=
  {x | ∀ τ ∈ Icc (0 : ℝ) 1, rayPoint π b (τ, x) ∈ W}

theorem rayPoint_zero (x : F) : rayPoint π b (0, x) = π x + b := by simp [rayPoint]

theorem rayPoint_one (x : F) : rayPoint π b (1, x) = x := by simp [rayPoint]

theorem rayPoint_add {a : F} (ha : π a = a) (τ : ℝ) (x : F) :
    rayPoint π b (τ, x + a) = rayPoint π b (τ, x) + a := by
  simp only [rayPoint, map_add, ha]
  module

theorem contDiff_rayPoint : ContDiff ℝ ∞ (rayPoint π b) :=
  ((contDiff_const.sub contDiff_fst).smul ((π.contDiff.comp contDiff_snd).add contDiff_const)).add
    (contDiff_fst.smul contDiff_snd)

theorem fderiv_rayPoint (q : ℝ × F) (σ : ℝ) (w : F) : fderiv ℝ (rayPoint π b) q (σ, w) =
    σ • (q.2 - (π q.2 + b)) + ((1 - q.1) • π w + q.1 • w) := by
  have h1 : HasFDerivAt (fun q : ℝ × F => 1 - q.1) (-ContinuousLinearMap.fst ℝ ℝ F) q :=
    hasFDerivAt_fst.const_sub 1
  have h2 : HasFDerivAt (fun q : ℝ × F => π q.2 + b) (π.comp (ContinuousLinearMap.snd ℝ ℝ F)) q :=
    (π.hasFDerivAt.comp q hasFDerivAt_snd).add_const b
  have h3 : HasFDerivAt (rayPoint π b) _ q :=
    (h1.smul h2).add (hasFDerivAt_fst.smul hasFDerivAt_snd)
  rw [h3.fderiv]
  simp
  module

omit [NormedSpace ℝ F] in
/-- The points whose segments are in an open set form an open set. -/
theorem isOpen_setOf_forall_mem {X : Type*} [TopologicalSpace X] {f : ℝ × X → F}
    (hf : Continuous f) (hW : IsOpen W) : IsOpen {x | ∀ τ ∈ Icc (0 : ℝ) 1, f (τ, x) ∈ W} :=
  isOpen_iff_mem_nhds.2 fun _ hx => isCompact_Icc.eventually_forall_of_forall_eventually
    fun τ hτ => (hf.comp continuous_swap).continuousAt.preimage_mem_nhds (hW.mem_nhds (hx τ hτ))

theorem isOpen_rayDomain (hW : IsOpen W) : IsOpen (rayDomain π b W) :=
  isOpen_setOf_forall_mem contDiff_rayPoint.continuous hW

/-- **Frames along rays.**  The frame over the subspace is given as a function `h` on the points
whose segments are in the domain of the connection. -/
theorem exists_rayFrame [FiniteDimensional ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {h : F → ℍ[ℝ]}
    (hα : IsConnectionOn α W) (hW : IsOpen W) (hh : ContDiffOn ℝ ∞ h (rayDomain π b W))
    (h1 : ∀ x ∈ rayDomain π b W, ‖h x‖ = 1) :
    ∃ v : F → ℍ[ℝ], ContDiffOn ℝ ∞ v (rayDomain π b W) ∧ (∀ x ∈ rayDomain π b W, ‖v x‖ = 1) ∧
      (∀ x ∈ rayDomain π b W, π x + b = x → v x = h x) ∧
      (∀ x ∈ rayDomain π b W, ∀ (w : F) (K : ℝ), (∀ τ ∈ Icc (0 : ℝ) 1,
        ‖formCurvature α (rayPoint π b (τ, x)) (x - (π x + b)) ((1 - τ) • π w + τ • w)‖ ≤ K) →
          ‖gaugeForm v α x w‖ ≤ ‖gaugeForm h (fun x => (α (π x + b)).comp π) x w‖ + K) ∧
      ∀ (a : F) (c : ℍ[ℝ]), π a = a → (∀ x ∈ W, x + a ∈ W ∧ α (x + a) = α x) →
        (∀ x ∈ rayDomain π b W, h (x + a) = h x * c) →
          ∀ x ∈ rayDomain π b W, v (x + a) = v x * c := by
  set Φ : ℝ × F → F := rayPoint π b with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_rayPoint
  set D := rayDomain π b W with hDdef
  have hDo : IsOpen D := isOpen_rayDomain hW
  -- the pull-back to the set of the points of the segments
  let W' : Set (ℝ × F) := {q | ∀ θ ∈ Icc (0 : ℝ) 1, Φ (θ * q.1, q.2) ∈ W} ∩ Prod.snd ⁻¹' D
  have hW' : IsOpen W' := (isOpen_setOf_forall_mem
    (f := fun p : ℝ × ℝ × F => Φ (p.1 * p.2.1, p.2.2)) (by fun_prop) hW).inter
      (hDo.preimage continuous_snd)
  have hΦW : ∀ q ∈ W', Φ q ∈ W := fun q hq => by simpa using hq.1 1 (right_mem_Icc.2 zero_le_one)
  let β : ℝ × F → ℝ × F →L[ℝ] ℍ[ℝ] := fun q => (α (Φ q)).comp (fderiv ℝ Φ q)
  have hβ : IsConnectionOn β W' := ⟨(hα.contDiffOn.comp hΦs.contDiffOn hΦW).clm_comp
    (hΦs.fderiv_right (m := ∞) (by simp)).contDiffOn, fun q v hq => hα.re _ _ (hΦW q hq)⟩
  let j : ℝ →L[ℝ] ℝ × F := ContinuousLinearMap.inl ℝ ℝ F
  have hj : ∀ s : ℝ, j s = s • j 1 := fun s => by simp [j]
  have hstar : ∀ q ∈ W', ∀ τ ∈ Icc (0 : ℝ) 1, q - (1 - τ) • j q.1 ∈ W' := fun q hq τ hτ => by
    refine ⟨fun θ hθ => ?_, by simpa [j] using hq.2⟩
    have h2 := hq.1 (θ * τ) ⟨mul_nonneg hθ.1 hτ.1, mul_le_one₀ hθ.2 hτ.1 hτ.2⟩
    have h3 : θ * (q - (1 - τ) • j q.1).1 = θ * τ * q.1 := by
      simp [j]
      ring
    rw [h3]
    simpa [j] using h2
  obtain ⟨g, hg, hg0⟩ := exists_isFrameAlong (j := j) (σ := Prod.fst) (h := fun q => h q.2)
    hβ hW' (fun q _ s s' => by rw [hj s, hj s', formCurvature_smul_smul])
    (fun q s => by simp [j]) contDiff_fst hstar (hh.comp contDiff_snd.contDiffOn fun q hq => hq.2)
    fun q hq => h1 _ hq.2
  have hD : ∀ x ∈ D, ∀ τ ∈ Icc (0 : ℝ) 1, (τ, x) ∈ W' := fun x hx τ hτ =>
    ⟨fun θ hθ => hx _ ⟨mul_nonneg hθ.1 hτ.1, mul_le_one₀ hθ.2 hτ.1 hτ.2⟩, hx⟩
  have hD1 : ∀ x ∈ D, ((1 : ℝ), x) ∈ W' := fun x hx => hD x hx 1 (right_mem_Icc.2 zero_le_one)
  have hD0 : ∀ x ∈ D, ((0 : ℝ), x) ∈ W' := fun x hx => hD x hx 0 (left_mem_Icc.2 zero_le_one)
  have hgd : ∀ q ∈ W', DifferentiableAt ℝ g q := fun q hq =>
    (hg.contDiffOn.contDiffAt (hW'.mem_nhds hq)).differentiableAt (by simp)
  refine ⟨fun x => g (1, x), hg.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn hD1,
    fun x hx => hg.norm_eq_one _ (hD1 x hx), fun x hx hxz => ?_, fun x hx w K hK => ?_,
    fun a c ha hac hhc x hx => ?_⟩
  · -- over the subspace the segment is constant
    have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => g (τ, x)) 0 τ := fun τ hτ => by
      have h2 := (hgd _ (hD x hx τ hτ)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
      have h3 := hg.fderiv_eq _ (1 : ℝ) (hD x hx τ hτ)
      have h4 : β (τ, x) (j 1) = 0 := by
        show α (Φ (τ, x)) (fderiv ℝ Φ (τ, x) (1, 0)) = 0
        rw [fderiv_rayPoint]
        simp [hxz]
      rw [h4, zero_mul, neg_zero] at h3
      exact h2.congr_deriv h3
    have h2 := constant_of_has_deriv_right_zero
      (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    exact h2.trans (hg0 _ (hD0 x hx) rfl)
  · have hline : ∀ τ : ℝ, ((0 : ℝ), x) + τ • j 1 = (τ, x) := fun τ => by simp [j]
    have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => gaugeForm g β (τ, x) (0, w))
        ((g (τ, x))⁻¹ * formCurvature β (τ, x) (j 1) (0, w) * g (τ, x)) τ := fun τ hτ => by
      have h2 := hg.hasDerivAt_gaugeForm hβ hW' (x := (0, x)) (s := 1) (τ := τ)
        (by rw [hline]; exact hD x hx τ hτ) (0, w)
      simpa only [hline] using h2
    have hcurv : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(g (τ, x))⁻¹ * formCurvature β (τ, x) (j 1) (0, w) * g (τ, x)‖ ≤ K := fun τ hτ => by
      have hq := hD x hx τ hτ
      rw [norm_mul, norm_mul, norm_inv, hg.norm_eq_one _ hq, inv_one, one_mul, mul_one,
        formCurvature_comp (φ := Φ) ((hα.contDiffOn.contDiffAt
          (hW.mem_nhds (hΦW _ hq))).differentiableAt (by simp))
          (hΦs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl)]
      have h2 : fderiv ℝ Φ (τ, x) (j 1) = x - (π x + b) := by
        show fderiv ℝ Φ (τ, x) (1, 0) = _
        rw [fderiv_rayPoint]
        simp
      have h3 : fderiv ℝ Φ (τ, x) (0, w) = (1 - τ) • π w + τ • w := by
        rw [fderiv_rayPoint]
        simp
      rw [h2, h3]
      exact hK τ hτ
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun τ hτ => (hd τ hτ).hasDerivWithinAt) fun τ hτ => hcurv τ (Ico_subset_Icc_self hτ)
    have h3 : gaugeForm (fun x => g (1, x)) α x w = gaugeForm g β (1, x) (0, w) := by
      have h4 := ((hgd _ (hD1 x hx)).hasFDerivAt.comp x
        ((hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x))).fderiv
      have h5 : β (1, x) (0, w) = α x w := by
        show α (Φ (1, x)) (fderiv ℝ Φ (1, x) (0, w)) = α x w
        rw [fderiv_rayPoint, hΦ, rayPoint_one]
        simp
      rw [gaugeForm_apply, gaugeForm_apply, h5]
      congr 2
      exact DFunLike.congr_fun h4 w
    have h6 : gaugeForm g β (0, x) (0, w) = gaugeForm h (fun x => (α (π x + b)).comp π) x w := by
      have h4 := ((hgd _ (hD0 x hx)).hasFDerivAt.comp x
        ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)))
      have h5 : β (0, x) (0, w) = α (π x + b) (π w) := by
        show α (Φ (0, x)) (fderiv ℝ Φ (0, x) (0, w)) = _
        rw [fderiv_rayPoint, hΦ, rayPoint_zero]
        simp
      have h8 : (fun y => g (0, y)) =ᶠ[𝓝 x] h := by
        filter_upwards [hDo.mem_nhds hx] with y hy using hg0 _ (hD0 y hy) rfl
      have h9 : fderiv ℝ g (0, x) (0, w) = fderiv ℝ h x w := by
        rw [← h8.fderiv_eq]
        exact (DFunLike.congr_fun h4.fderiv w).symm
      have h10 : g (0, x) = h x := h8.self_of_nhds
      rw [gaugeForm_apply, gaugeForm_apply, h5, h9, h10, ContinuousLinearMap.comp_apply]
    rw [h3, ← h6]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h2 _)
  · have hΦa : ∀ q : ℝ × F, Φ (q + (0, a)) = Φ q + a := fun q => by
      show Φ (q.1 + 0, q.2 + a) = _
      rw [add_zero]
      exact rayPoint_add ha q.1 q.2
    have hdΦa : ∀ q : ℝ × F, fderiv ℝ Φ (q + (0, a)) = fderiv ℝ Φ q := fun q => by
      have h2 : (fun q => Φ (q + (0, a))) = fun q => Φ q + a := funext hΦa
      rw [← fderiv_comp_add_right (0, a), h2, fderiv_add_const]
    have hDa : ∀ x ∈ D, x + a ∈ D := fun x hx τ hτ => by
      rw [rayPoint_add ha]
      exact (hac _ (hx τ hτ)).1
    have hW'a : ∀ q ∈ W', q + (0, a) ∈ W' := fun q hq => by
      refine ⟨fun θ hθ => ?_, hDa _ hq.2⟩
      have h2 := (hac _ (hq.1 θ hθ)).1
      rw [← hΦa] at h2
      simpa using h2
    have hβa : ∀ q ∈ W', β (q + (0, a)) = β q := fun q hq => by
      show (α (Φ (q + (0, a)))).comp (fderiv ℝ Φ (q + (0, a))) = _
      rw [hdΦa, hΦa, (hac _ (hΦW q hq)).2]
    have hg2 : IsFrameAlong j β W' fun q => g (q + (0, a)) := by
      refine ⟨hg.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn hW'a,
        fun q hq => hg.norm_eq_one _ (hW'a q hq), fun q s hq => ?_⟩
      rw [fderiv_comp_add_right, hg.fderiv_eq _ s (hW'a q hq), hβa q hq]
    let U : Set ℝ := {s | ((0 : ℝ), x) + j s ∈ W'}
    have hU : IsOpen U := hW'.preimage (by fun_prop)
    have hU0 : (0 : ℝ) ∈ U := by simpa [U, j] using hD0 x hx
    have hUc : IsPreconnected U := by
      have h2 : StarConvex ℝ 0 U := starConvex_zero_iff.2 fun s hs c hc0 hc1 => by
        refine ⟨fun θ hθ => ?_, by simpa [j] using hx⟩
        have h3 := hs.1 (θ * c) ⟨mul_nonneg hθ.1 hc0, mul_le_one₀ hθ.2 hc0 hc1⟩
        simpa [j, mul_assoc] using h3
      exact (h2.isPathConnected hU0).isConnected.isPreconnected
    have h2 := hg.eq_mul_of_isPreconnected hβ hW' hg2 hU hUc (fun s hs => hs) hU0
      (show (1 : ℝ) ∈ U by simpa [U, j] using hD1 x hx)
    have h3 : ((0 : ℝ), x) + j 1 = (1, x) := by simp [j]
    have h4 : ((1 : ℝ), x) + (0, a) = (1, x + a) := by simp
    have h5 : ((0 : ℝ), x) + (0, a) = (0, x + a) := by simp
    have h6 : g (0, x + a) = g (0, x) * c := by
      rw [hg0 _ (hD0 x hx) rfl, hg0 _ (hD0 _ (hDa x hx)) rfl]
      exact hhc x hx
    simp only [map_zero, add_zero, h3, h4, h5, h6] at h2
    show g (1, x + a) = g (1, x) * c
    rw [h2, ← mul_assoc (star _), Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hg.norm_eq_one _ (hD0 x hx)]
    simp

end FurtherProofs.InstantonKnot.ThinCircle
