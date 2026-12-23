/-
The side about a slit with a field along its edge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.RateField
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Defs
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Relative
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.Bridge.Sutured.IsolatedFlow.EdgeFlow

/-!
# The complement of a finger about a slit

The slit of a slit function is removed together with a thin finger: in the plane the finger is
bounded by two rays near the slit and by an arc about the origin.  Along the edge of what is left the
angle increases along a field tangent to the edge, which vanishes exactly over the two rays.

## Main results

* `FurtherProofs.ContactClass.exists_fingertip`: the function of the arc.
* `FurtherProofs.ContactClass.IsSlitFunction.exists_isEdgePair`: the side with its field.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth function of the distance to the origin of the plane that is zero outside a disc and
decreases inside from a value above `C`. -/
theorem exists_fingertip {r : ℝ} (hr : 0 < r) (C : ℝ) : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ w, 0 ≤ ψ w) ∧ (∀ w, ψ w = 0 ↔ r ≤ ‖w‖) ∧ C < ψ 0 ∧ (∀ w, fderiv ℝ ψ w (I * w) = 0) ∧
    ∀ w, w ≠ 0 → ‖w‖ < r → fderiv ℝ ψ w w < 0 := by
  have hE : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h0 : 0 < expNegInvGlue (r ^ 2) := expNegInvGlue.pos_of_pos (by positivity)
  set m := (|C| + 1) / expNegInvGlue (r ^ 2)
  have hm : 0 < m := by positivity
  have hd : ∀ w v : ℂ, fderiv ℝ (fun w : ℂ => m * expNegInvGlue (r ^ 2 - ‖w‖ ^ 2)) w v =
      -(m * (((r ^ 2 - ‖w‖ ^ 2)⁻¹) ^ 2 * expNegInvGlue (r ^ 2 - ‖w‖ ^ 2)) * (2 * inner ℝ w v)) :=
    fun w v => by
    have h1 : HasFDerivAt (fun w : ℂ => r ^ 2 - ‖w‖ ^ 2) (-(2 • innerSL ℝ w)) w := by
      simpa using (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub (r ^ 2)
    have h2 := ((hE _).comp_hasFDerivAt w h1).const_mul m
    refine (DFunLike.congr_fun h2.fderiv v).trans ?_
    simp
    ring
  refine ⟨fun w => m * expNegInvGlue (r ^ 2 - ‖w‖ ^ 2),
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))),
    fun w => mul_nonneg hm.le (expNegInvGlue.nonneg _), fun w => ?_, ?_, fun w => ?_,
    fun w hw hwr => ?_⟩
  · rw [mul_eq_zero, or_iff_right hm.ne']
    constructor
    · intro h
      by_contra hlt
      have : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      exact (expNegInvGlue.pos_of_pos this).ne' h
    · intro h
      exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  · simp only [norm_zero, m]
    rw [show r ^ 2 - 0 ^ 2 = r ^ 2 by ring, div_mul_cancel₀ _ h0.ne']
    linarith [le_abs_self C]
  · rw [hd, Complex.inner]
    simp
    ring_nf
    simp
  · rw [hd, real_inner_self_eq_norm_sq, neg_lt_zero]
    have h1 : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 := expNegInvGlue.pos_of_pos h1
    have h3 := norm_pos_iff.2 hw
    positivity

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {W : M → ℂ}

/-- Over a compact set of regular points a smooth function is the rate of a complex function along
a field. -/
theorem exists_field_turnAlong (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W) {Q : Set M} (hQ : IsCompact Q)
    (hreg : ∀ x ∈ Q, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x)) {τ : M → ℂ}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ τ) :
    ∃ D : M → E3, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, D x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x ∈ Q, turnAlong D W x = τ x := by
  obtain ⟨X, -, -, hX, -, hX1⟩ := Manifold.exists_field_mfderiv_eq_of_isCompact hW hQ hreg 1
  obtain ⟨Y, -, -, hY, -, hY1⟩ := Manifold.exists_field_mfderiv_eq_of_isCompact hW hQ hreg I
  refine ⟨fun x => (τ x).re • X x + (τ x).im • Y x, ?_, fun x hx => ?_⟩
  · exact ((reCLM.contDiff.comp_contMDiff hτ).smul_section hX).add_section
      ((imCLM.contDiff.comp_contMDiff hτ).smul_section hY)
  · refine (map_add (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x) _ _).trans ?_
    rw [map_smul, map_smul]
    refine (congrArg₂ (fun a b : ℂ => (τ x).re • a + (τ x).im • b) (hX1 x hx) (hY1 x hx)).trans ?_
    exact Manifold.re_smul_one_add_im_smul_I (τ x)

/-- A continuous positive level of the angle about the negative half-line. -/
theorem eventually_lt_abs_arg {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi) {w : ℂ} (hw : w.re < 0)
    (hw' : w.im = 0) : ∀ᶠ z in 𝓝 w, c < |z.arg| := by
  have h0 : w.re - Real.cos c * ‖w‖ < 0 := by
    have h1 : ‖w‖ = -w.re := by
      rw [← abs_of_neg hw, abs_re_eq_norm.2 hw']
    have h2 : -1 < Real.cos c := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hc.le le_rfl hcπ
    rw [h1]
    nlinarith
  have h1 : Continuous fun z : ℂ => z.re - Real.cos c * ‖z‖ := by fun_prop
  have hne : ∀ᶠ z in 𝓝 w, z ≠ 0 :=
    isOpen_ne.mem_nhds fun h' => hw.ne (by rw [h', zero_re])
  filter_upwards [h1.continuousAt.eventually_lt continuousAt_const h0, hne] with z hz hz0
  by_contra! hle
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) hcπ.le hle
  rw [Real.cos_abs, cos_arg hz0, le_div_iff₀ (norm_pos_iff.2 hz0)] at h2
  linarith

/-- The plane less the finger pulls back to a side. -/
private theorem exists_side (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ w, 0 ≤ ψ w) (hψπ : Real.pi ^ 2 < ψ 0) {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi) :
    ∃ k χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, 0 ≤ k x → W x ∈ slitPlane ∧ χ =ᶠ[𝓝 x] 1 ∧
        k =ᶠ[𝓝 x] fun y => c ^ 2 - (W y).arg ^ 2 - ψ (W y)) ∧
      (∀ x, W x ∈ slitPlane → 0 ≤ c ^ 2 - (W x).arg ^ 2 - ψ (W x) → 0 ≤ k x) ∧
      ∀ x, W x ∉ slitPlane → χ =ᶠ[𝓝 x] 0 := by
  set κ : M → ℝ := fun y => c ^ 2 - (W y).arg ^ 2 - ψ (W y)
  have hκ : ∀ x, W x ∈ slitPlane → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ x := fun x hx =>
    ((contDiffAt_const.sub ((Manifold.contDiffAt_arg hx).pow 2)).sub
      hψ.contDiffAt).contMDiffAt.comp x (hW x)
  set K : Set M := {x | W x ∈ slitPlane ∧ 0 ≤ κ x}
  have hK : IsClosed K := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxs : W x ∈ slitPlane
    · filter_upwards [(hκ x hxs).continuousAt.eventually_lt continuousAt_const
        (not_le.1 fun h => hx ⟨hxs, h⟩)] with y hy hyK
      exact hyK.2.not_gt hy
    · have hre : (W x).re ≤ 0 ∧ (W x).im = 0 := by simpa [mem_slitPlane_iff] using hxs
      have h1 : ∀ᶠ z in 𝓝 (W x), c < |z.arg| ∨ Real.pi ^ 2 < ψ z := by
        rcases hre.1.lt_or_eq with h' | h'
        · exact (eventually_lt_abs_arg hc hcπ h' hre.2).mono fun z hz => .inl hz
        · have h0 : W x = 0 := Complex.ext h' hre.2
          exact (hψ.continuous.continuousAt.eventually (lt_mem_nhds (h0 ▸ hψπ))).mono
            fun z hz => .inr hz
      filter_upwards [hW.continuous.continuousAt.eventually h1] with y hy hyK
      have h2 : 0 ≤ c ^ 2 - (W y).arg ^ 2 - ψ (W y) := hyK.2
      rcases hy with hy | hy
      · nlinarith [hψ0 (W y), sq_abs (W y).arg]
      · nlinarith [sq_nonneg (W y).arg]
  have hA : IsClosed {x | W x ∉ slitPlane} :=
    (isOpen_slitPlane.preimage hW.continuous).isClosed_compl
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hA hK (disjoint_left.2 fun x hx hxK => hx hxK.1)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hk : ∀ x, 0 ≤ χ x * κ x - (1 - χ x) ↔ x ∈ K := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hxK
      by_cases hxs : W x ∈ slitPlane
      · have h1 : κ x < 0 := not_le.1 fun h' => hxK ⟨hxs, h'⟩
        rcases (hχI x).1.eq_or_lt with h' | h'
        · rw [← h'] at hx
          norm_num at hx
        · nlinarith [(hχI x).2]
      · rw [show χ x = 0 from (hχ0 x hxs).self_of_nhds] at hx
        norm_num at hx
    · rw [show χ x = 1 from (hχ1 x hx).self_of_nhds]
      simpa using hx.2
  refine ⟨fun x => χ x * κ x - (1 - χ x), χ, fun x => ?_, χ.contMDiff, fun x hx => ?_,
    fun x hx hκx => (hk x).2 ⟨hx, hκx⟩, hχ0⟩
  · by_cases hx : W x ∈ slitPlane
    · exact (χ.contMDiff.contMDiffAt.mul (hκ x hx)).sub
        (contMDiffAt_const.sub χ.contMDiff.contMDiffAt)
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      exact (hχ0 x hx).mono fun y hy => by simp [hy]
  · have hxK := (hk x).1 hx
    exact ⟨hxK.1, hχ1 x hxK, (hχ1 x hxK).mono fun y hy => by simp [hy, κ]⟩

/-- The side `0 ≤ k` is over the plane less a finger of angle `c` with the tip `ψ`, and the set `O`
contains what is removed. -/
private structure IsFinger (W : M → ℂ) (O : Set M) (c r : ℝ) (ψ : ℂ → ℝ) (k χ : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W
  pos : 0 < c
  tip : ContDiff ℝ ∞ ψ
  tip_nonneg : ∀ w, 0 ≤ ψ w
  tip_turn : ∀ w, fderiv ℝ ψ w (I * w) = 0
  tip_neg : ∀ w, w ≠ 0 → ψ w ≠ 0 → fderiv ℝ ψ w w < 0
  tip_lt : ∀ w, ψ w ≠ 0 → ‖w‖ < r
  near : ∀ x, ‖W x‖ ≤ r → x ∈ O ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x)
  side : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  cutoff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ
  mem : ∀ x, 0 ≤ k x → W x ∈ slitPlane
  one : ∀ x, 0 ≤ k x → χ =ᶠ[𝓝 x] 1
  eq : ∀ x, 0 ≤ k x → k =ᶠ[𝓝 x] fun y => c ^ 2 - (W y).arg ^ 2 - ψ (W y)
  nonneg : ∀ x, W x ∈ slitPlane → 0 ≤ c ^ 2 - (W x).arg ^ 2 - ψ (W x) → 0 ≤ k x
  zero : ∀ x, W x ∉ slitPlane → χ =ᶠ[𝓝 x] 0
  regular : ∀ x ∈ O, W x ∈ slitPlane → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) x ≠ 0
  lt : ∀ x ∉ O, |(W x).arg| < c

/-- There is a finger about the slit in every neighbourhood that is so large that it bounds the
angle. -/
private theorem IsSlitFunction.exists_isFinger (h : IsSlitFunction W) {O : Set M} (hO : IsOpen O)
    (hWO : ∀ x, W x ∉ slitPlane → x ∈ O)
    (hne : ∀ x ∈ O, W x ∈ slitPlane → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) x ≠ 0) {c : ℝ}
    (hc : 0 < c) (hcπ : c < Real.pi) (hcO : ∀ x ∉ O, |(W x).arg| < c) :
    ∃ r ψ k χ, IsFinger W O c r ψ k χ := by
  have hWs := h.contMDiff
  have hS := Manifold.isOpen_setOf_surjective_mfderiv_complex hWs
  obtain ⟨r₀, hr₀, hr₀'⟩ := (hO.inter hS).isClosed_compl.isCompact.exists_forall_le'
    (f := fun x => ‖W x‖) (a := 0) hWs.continuous.norm.continuousOn fun x hx =>
      norm_pos_iff.2 fun h0 => hx ⟨hWO x (by simp [h0]), h.surjective x h0⟩
  have hr : 0 < r₀ / 2 := half_pos hr₀
  obtain ⟨ψ, hψ, hψ0, hψr, hψπ, hψI, hψn⟩ := exists_fingertip hr (Real.pi ^ 2)
  obtain ⟨k, χ, hk, hχ, hkK, hKk, hχA⟩ := exists_side hWs hψ hψ0 hψπ hc hcπ
  have hlt : ∀ w, ψ w ≠ 0 → ‖w‖ < r₀ / 2 := fun w hw => not_le.1 fun h' => hw ((hψr _).2 h')
  exact ⟨r₀ / 2, ψ, k, χ, hWs, hc, hψ, hψ0, hψI, fun w hw hw' => hψn w hw (hlt w hw'), hlt,
    fun x hx => by_contra fun hn => by linarith [hr₀' x hn], hk, hχ, fun x hx => (hkK x hx).1,
    fun x hx => (hkK x hx).2.1, fun x hx => (hkK x hx).2.2, hKk, hχA, hne, hcO⟩

namespace IsFinger

variable {O : Set M} {c r : ℝ} {ψ : ℂ → ℝ} {k χ : M → ℝ} (h : IsFinger W O c r ψ k χ)
include h

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The angle, cut off near the slit, is smooth. -/
private theorem contMDiff_angle : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * (W x).arg := fun x => by
  by_cases hx : W x ∈ slitPlane
  · exact (h.cutoff x).mul ((Manifold.contDiffAt_arg hx).contMDiffAt.comp x (h.smooth x))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact (h.zero x hx).mono fun y hy => by simp [hy]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The rate of the function of the side. -/
private theorem rateAlong_side (X : M → E3) {x : M} (hx : 0 ≤ k x) : rateAlong X k x =
    -(2 * (W x).arg * (turnAlong X W x / W x).im) - fderiv ℝ ψ (W x) (turnAlong X W x) := by
  have h1 := (Manifold.contDiffAt_arg (n := ∞) (h.mem x hx)).differentiableAt (by simp)
  have h2 := ((h1.hasFDerivAt.pow 2).const_sub (c ^ 2)).sub
    (h.tip.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  refine (congrArg (fun L : E3 →L[ℝ] ℝ => L (X x)) (h.eq x hx).mfderiv_eq).trans ?_
  refine (rateAlong_comp (u := fun w => c ^ 2 - w.arg ^ 2 - ψ w) h2.differentiableAt
    ((h.smooth x).mdifferentiableAt (by simp))).trans ((DFunLike.congr_fun h2.fderiv _).trans ?_)
  rw [← fderiv_arg (h.mem x hx)]
  simp

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The rate of the height. -/
private theorem rateAlong_height (X : M → E3) {x : M} (hx : 0 ≤ k x) :
    rateAlong X (fun x => c⁻¹ * (χ x * (W x).arg)) x = c⁻¹ * (turnAlong X W x / W x).im := by
  have h1 := (Manifold.contDiffAt_arg (n := ∞) (h.mem x hx)).differentiableAt (by simp)
  have h2 : (fun x => c⁻¹ * (χ x * (W x).arg)) =ᶠ[𝓝 x] fun y => c⁻¹ * (W y).arg :=
    (h.one x hx).mono fun y hy => by simp [hy]
  refine (congrArg (fun L : E3 →L[ℝ] ℝ => L (X x)) h2.mfderiv_eq).trans ?_
  refine (rateAlong_comp (u := fun w => c⁻¹ * w.arg) (h1.const_mul _)
    ((h.smooth x).mdifferentiableAt (by simp))).trans
      ((DFunLike.congr_fun (h1.hasFDerivAt.const_mul c⁻¹).fderiv _).trans ?_)
  rw [← fderiv_arg (h.mem x hx)]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- On the edge the angle is `c` up to sign off the tip. -/
private theorem arg_sq {x : M} (hx : k x = 0) : (W x).arg ^ 2 = c ^ 2 - ψ (W x) := by
  have := (h.eq x hx.ge).self_of_nhds
  linarith

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- On the edge the angle grows in some direction. -/
private theorem exists_turn {x : M} (hx : k x = 0) :
    ∃ v : E3, 0 < (turnAlong (fun _ => v) W x / W x).im := by
  have hxs := h.mem x hx.ge
  by_cases hxψ : ψ (W x) = 0
  · have hxO : x ∈ O := by_contra fun hn => by
      have h2 := h.arg_sq hx
      rw [hxψ, sub_zero, sq_eq_sq_iff_abs_eq_abs, abs_of_pos h.pos] at h2
      exact (h.lt x hn).ne h2
    by_contra! h0
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) x
    have hL : ∀ u, L u ≤ 0 := fun u => (rateAlong_arg (X := fun _ => u)
      ((h.smooth x).mdifferentiableAt (by simp)) hxs).trans_le (h0 u)
    refine h.regular x hxO hxs (ContinuousLinearMap.ext fun (v : E3) => ?_)
    have hv := hL (-v)
    rw [map_neg, neg_nonpos] at hv
    exact (le_antisymm (hL v) hv : L v = 0)
  · obtain ⟨v, hv⟩ := (h.near x (h.tip_lt _ hxψ).le).2 (I * W x)
    refine ⟨v, ?_⟩
    rw [show turnAlong (fun _ => v) W x = I * W x from hv,
      mul_div_cancel_right₀ _ (slitPlane_ne_zero hxs)]
    simp

/-- There is a field along which the height grows on the edge. -/
private theorem exists_upField : ∃ Ξ : M → E3, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, Ξ x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, k x = 0 → 0 < rateAlong Ξ (fun x => c⁻¹ * (χ x * (W x).arg)) x := by
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => c⁻¹ * (χ x * (W x).arg) :=
    contMDiff_const.mul h.contMDiff_angle
  obtain ⟨Ξ, h1, h2, -⟩ := HandleCalculus.exists_field_of_rates (ι := Unit) (n := 3) (M := M)
    (S := fun _ => {x | k x = 0}) (O := fun _ => univ)
    (f := fun _ x => c⁻¹ * (χ x * (W x).arg)) (P := ∅) (O' := ∅) (W := fun _ => 0)
    (fun _ => isClosed_eq h.side.continuous continuous_const) (fun _ => isOpen_univ)
    (fun _ => subset_univ _) (fun _ => (hg.of_le (by simp)).contMDiffOn) (fun x => by
      by_cases hx : k x = 0
      · obtain ⟨v, hv⟩ := h.exists_turn hx
        exact ⟨v, fun _ _ => (mul_pos (inv_pos.2 h.pos) hv).trans_eq
          (h.rateAlong_height (fun _ => v) hx.ge).symm⟩
      · exact ⟨0, fun _ hx' => absurd hx' hx⟩) isClosed_empty
    isOpen_empty subset_rfl (fun x hx => hx.elim) fun _ x _ hx => hx.elim
  exact ⟨Ξ, h1, fun x hx => h2 () x hx⟩

/-- There is a field that turns about the tip, at the rate in the sense of the angle and of the
radius that keeps the edge. -/
private theorem exists_tipField : ∃ D : M → E3, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, D x⟩ : TangentBundle (𝓡 3) M)) ∧ ∀ x, 0 ≤ k x → ψ (W x) ≠ 0 →
      turnAlong D W x = ((-fderiv ℝ ψ (W x) (W x) : ℝ) * I + (2 * (W x).arg : ℝ)) * W x := by
  have h1 : ContDiff ℝ ∞ fun w => ((-fderiv ℝ ψ w w : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((h.tip.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id).neg
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
      ((-fderiv ℝ ψ p.1 p.1 : ℝ) * I + (2 * p.2 : ℝ)) * p.1 :=
    (((h1.comp contDiff_fst).mul contDiff_const).add
      (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))).mul contDiff_fst
  obtain ⟨D, hD, hDW⟩ := exists_field_turnAlong h.smooth (Q := {x | ‖W x‖ ≤ r})
    (isClosed_le h.smooth.continuous.norm continuous_const).isCompact (fun x hx => (h.near x hx).2)
    (h2.comp_contMDiff (h.smooth.prodMk_space h.contMDiff_angle))
  refine ⟨D, hD, fun x hx hxψ => (hDW x (h.tip_lt _ hxψ).le).trans ?_⟩
  simp only [comp_apply]
  rw [show χ x = 1 from (h.one x hx).self_of_nhds, one_mul]

/-- The side has a field along its edge. -/
private theorem exists_isEdgePair :
    ∃ X : M → E3, IsEdgePair k X fun x => c⁻¹ * (χ x * (W x).arg) := by
  obtain ⟨Ξ, hΞ, hΞg⟩ := h.exists_upField
  obtain ⟨D, hD, hDW⟩ := h.exists_tipField
  set g : M → ℝ := fun x => c⁻¹ * (χ x * (W x).arg)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.mul h.contMDiff_angle
  set X : M → E3 := fun x => k x • Ξ x + ψ (W x) • D x
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M) :=
    (h.side.smul_section hΞ).add_section ((h.tip.comp_contMDiff h.smooth).smul_section hD)
  have hXu : ∀ (u : M → ℝ) x, rateAlong X u x = k x * rateAlong Ξ u x + ψ (W x) * rateAlong D u x :=
    fun u x => by
      let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
      show L (k x • Ξ x + ψ (W x) • D x) = k x * L (Ξ x) + ψ (W x) * L (D x)
      simp
  -- the rates along the field of the tip
  have hDg : ∀ x, 0 ≤ k x → ψ (W x) ≠ 0 → rateAlong D g x = c⁻¹ * -fderiv ℝ ψ (W x) (W x) :=
    fun x hx hψ => by
      rw [h.rateAlong_height D hx, hDW x hx hψ, mul_div_cancel_right₀ _ (slitPlane_ne_zero (h.mem x hx))]
      simp
  have hDk : ∀ x, 0 ≤ k x → ψ (W x) ≠ 0 → rateAlong D k x = 0 := fun x hx hψ => by
    have e : ((-fderiv ℝ ψ (W x) (W x) : ℝ) * I + (2 * (W x).arg : ℝ)) * W x =
        (-fderiv ℝ ψ (W x) (W x)) • (I * W x) + (2 * (W x).arg) • W x := by
      rw [real_smul, real_smul]
      ring
    rw [h.rateAlong_side D hx, hDW x hx hψ, mul_div_cancel_right₀ _ (slitPlane_ne_zero (h.mem x hx)),
      e, map_add, map_smul, map_smul, h.tip_turn]
    simp
  have hpos : ∀ x, 0 ≤ k x → ψ (W x) ≠ 0 → 0 < ψ (W x) * rateAlong D g x := fun x hx hψ => by
    rw [hDg x hx hψ]
    have := h.tip_neg (W x) (slitPlane_ne_zero (h.mem x hx)) hψ
    have := h.pos
    have := (h.tip_nonneg (W x)).lt_of_ne' hψ
    exact mul_pos this (mul_pos (inv_pos.2 h.pos) (by linarith))
  have habs : ∀ x, 0 ≤ k x → |g x| = c⁻¹ * |(W x).arg| := fun x hx => by
    simp only [g]
    rw [show χ x = 1 from (h.one x hx).self_of_nhds, one_mul, abs_mul, abs_of_pos (inv_pos.2 h.pos)]
  have hX0 : ∀ x, k x = 0 → ψ (W x) = 0 → X x = 0 := fun x hx hψ => by simp [X, hx, hψ]
  have hXg : ∀ x, k x = 0 → ψ (W x) ≠ 0 → 0 < rateAlong X g x := fun x hx hψ => by
    rw [hXu, hx, zero_mul, zero_add]
    exact hpos x hx.ge hψ
  refine ⟨X, h.side, fun x hx => ?_, hX, hg, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx hne => hXg x hx fun h0 => hne (hX0 x hx h0), ?_⟩
  · let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      have hL : ∀ v, L v = _ := fun v => h.rateAlong_side (fun _ => v) hx.ge
      by_cases hψ : ψ (W x) = 0
      · obtain ⟨v, hv⟩ := h.exists_turn hx
        have h1 : fderiv ℝ ψ (W x) = 0 :=
          IsLocalMin.fderiv_eq_zero (.of_forall fun w => hψ ▸ h.tip_nonneg w)
        have h2 := h.arg_sq hx
        refine ⟨v, ?_⟩
        rw [hL, h1]
        have h3 : (W x).arg ≠ 0 := fun h0 => by
          rw [h0, hψ] at h2
          nlinarith [h.pos]
        simpa [h3] using hv.ne'
      · obtain ⟨(v : E3), hv⟩ := (h.near x (h.tip_lt _ hψ).le).2 (W x)
        refine ⟨v, ?_⟩
        have hne := slitPlane_ne_zero (h.mem x hx.ge)
        rw [hL, show turnAlong (fun _ => v) W x = W x from hv, div_self hne]
        simpa using (h.tip_neg _ hne hψ).ne
    intro y
    refine ⟨((show ℝ from y) / L v) • v, ?_⟩
    show L _ = _
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · rw [habs x hx, inv_mul_le_one₀ h.pos]
    have := (h.eq x hx).self_of_nhds
    refine abs_le_of_sq_le_sq ?_ h.pos.le
    linarith [h.tip_nonneg (W x)]
  · rw [hXu, hx, zero_mul, zero_add]
    by_cases hψ : ψ (W x) = 0
    · rw [hψ, zero_mul]
    · rw [hDk x hx.ge hψ, mul_zero]
  · have hsq := h.arg_sq hx
    have h1 : |g x| = 1 ↔ c ^ 2 = (W x).arg ^ 2 := by
      rw [habs x hx.ge, inv_mul_eq_one₀ h.pos.ne', sq_eq_sq_iff_abs_eq_abs, abs_of_pos h.pos]
    rw [h1]
    by_cases hψ : ψ (W x) = 0
    · exact iff_of_true (hX0 x hx hψ) (by rw [hsq, hψ, sub_zero])
    · refine iff_of_false (fun h0 => (hXg x hx hψ).ne' ?_) fun h0 => hψ (by linarith)
      exact (congrArg (fun v : E3 => (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v : ℝ)) h0).trans
        (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x))
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    filter_upwards [(contMDiff_rateAlong' hg hΞ).continuous.continuousAt.eventually
      (lt_mem_nhds (hΞg x hx))] with y hy hky
    rw [hXu]
    refine add_pos_of_pos_of_nonneg (mul_pos hky hy) ?_
    by_cases hψ : ψ (W y) = 0
    · rw [hψ, zero_mul]
    · exact (hpos y hky.le hψ).le

end IsFinger

/-- **The side about a slit.**  Let `c < π` bound the angle off a neighbourhood of the slit in which
the angle has no critical points.  There is a side that contains the complement of the neighbourhood
and misses the slit, on which the angle is at most `c`, with a field along its edge. -/
theorem IsSlitFunction.exists_isEdgePair (h : IsSlitFunction W) {O : Set M} (hO : IsOpen O)
    (hWO : ∀ x, W x ∉ slitPlane → x ∈ O)
    (hne : ∀ x ∈ O, W x ∈ slitPlane → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (W y).arg) x ≠ 0) {c : ℝ}
    (hc : 0 < c) (hcπ : c < Real.pi) (hcO : ∀ x ∉ O, |(W x).arg| < c) :
    ∃ (k χ : M → ℝ) (X : M → E3), IsEdgePair k X (fun x => c⁻¹ * (χ x * (W x).arg)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ k x → W x ∈ slitPlane ∧ χ =ᶠ[𝓝 x] 1) ∧
      (∀ x, W x ∉ slitPlane → χ =ᶠ[𝓝 x] 0) ∧ (∀ x, k x ≤ 0 → x ∈ O) ∧
      ∀ x, 0 < k x → |(W x).arg| < c := by
  obtain ⟨r, ψ, k, χ, hf⟩ := h.exists_isFinger hO hWO hne hc hcπ hcO
  obtain ⟨X, hX⟩ := hf.exists_isEdgePair
  refine ⟨k, χ, X, hX, hf.cutoff, fun x hx => ⟨hf.mem x hx, hf.one x hx⟩, hf.zero, fun x hx => ?_,
    fun x hx => ?_⟩
  · by_contra hn
    have h1 : ψ (W x) = 0 := by_contra fun h0 => hn (hf.near x (hf.tip_lt _ h0).le).1
    have h2 : 0 < c ^ 2 - (W x).arg ^ 2 - ψ (W x) := by
      rw [h1, sub_zero, sub_pos, ← sq_abs]
      exact pow_lt_pow_left₀ (hcO x hn) (abs_nonneg _) two_ne_zero
    have h3 := hf.nonneg x (by_contra fun h' => hn (hWO x h')) h2.le
    exact (h2.trans_eq (hf.eq x h3).self_of_nhds.symm).not_ge hx
  · have h1 := (hf.eq x hx.le).self_of_nhds
    rw [h1] at hx
    refine abs_lt_of_sq_lt_sq ?_ hc.le
    linarith [hf.tip_nonneg (W x)]

end FurtherProofs.ContactClass

end
