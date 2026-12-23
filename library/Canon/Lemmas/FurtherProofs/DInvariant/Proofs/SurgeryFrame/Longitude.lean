import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Chord
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.FrameLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.SquareLift

/-!
# The loop of frames along a longitude

A surgery on a tube in space with an integral slope glues a disc to a thin longitude.  The frame
along this longitude, with the vector that turns once against the product frame of the tube, lifts
to a loop of spinors if it is turned by a function whose square root has the sign of the vectors
from the longitude to the core.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_root_turn`: the square root along one turn of a
  plane frame.
* `FurtherProofs.DInvariant.SurgeryFrame.IsTube.exists_transverse`: the frame near the core.
* `FurtherProofs.DInvariant.SurgeryFrame.exists_loop_of_root`: the rotating frame.
* `FurtherProofs.DInvariant.SurgeryFrame.IsTube.exists_frameSpinor_longitude`: the frame along the
  longitude. -/

open Set Function PoleDegree FloerAnalysis.SpinClass ComplexConjugate

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

/-! ### A rotating vector -/

/-- A square root along one turn of a plane frame with the orientation of the plane. -/
theorem exists_root_turn_of_pos {Q : ℝ → ℂ} (hQ : ContinuousOn Q (Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (Q u).im) (h1 : Q 1 = Q 0) {c : ℝ} (hc : 0 < c) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1,
      l u ^ 2 = Real.cos (2 * π * u) * Q u - c * Real.sin (2 * π * u)) ∧ l 1 = -l 0 := by
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, Q u + c * Complex.I ∈ Complex.slitPlane := fun u hu =>
    Or.inr (by simpa using (add_pos (h0 u hu) hc).ne')
  have hA0 : ∀ u ∈ Icc (0 : ℝ) 1, Q u + c * Complex.I ≠ 0 := fun u hu =>
    Complex.slitPlane_ne_zero (hA u hu)
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, ‖(Q u - c * Complex.I) / (Q u + c * Complex.I)‖ < 1 :=
    fun u hu => by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hA0 u hu)), ← sq_lt_sq₀ (norm_nonneg _)
        (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [mul_pos (h0 u hu) hc]
  set e : ℝ → ℂ := fun u => Complex.exp ((π * u : ℝ) * Complex.I) with he
  have hce : Continuous e := by fun_prop
  have he4 : ∀ u, ‖(e u ^ 4)⁻¹‖ = 1 := fun u => by
    rw [norm_inv, norm_pow, he, Complex.norm_exp_ofReal_mul_I, one_pow, inv_one]
  have hB : ∀ u ∈ Icc (0 : ℝ) 1,
      1 + (e u ^ 4)⁻¹ * ((Q u - c * Complex.I) / (Q u + c * Complex.I)) ∈ Complex.slitPlane :=
    fun u hu => Complex.mem_slitPlane_of_norm_lt_one (by
      rw [norm_mul, he4, one_mul]
      exact hlt u hu)
  have he0 : ∀ u, e u ≠ 0 := fun u => Complex.exp_ne_zero _
  have hes : ∀ u, e u ^ 2 = Real.cos (2 * π * u) + Real.sin (2 * π * u) * Complex.I := fun u => by
    rw [he, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have h10 : e 1 = -1 ∧ e 0 = 1 := by
    constructor
    · simp [e, Complex.exp_pi_mul_I]
    · simp [e]
  refine ⟨fun u => e u * (((Q u + c * Complex.I) * 2) ^ ((2 : ℕ) : ℂ)⁻¹ / 2) *
    (1 + (e u ^ 4)⁻¹ * ((Q u - c * Complex.I) / (Q u + c * Complex.I))) ^ ((2 : ℕ) : ℂ)⁻¹,
    ?_, fun u hu => ?_, ?_⟩
  · refine (hce.continuousOn.mul (ContinuousOn.div_const (ContinuousOn.cpow_const
      (by fun_prop) fun u hu => ?_) _)).mul (ContinuousOn.cpow_const ?_ hB)
    · refine Or.inr ?_
      simpa using (add_pos (h0 u hu) hc).ne'
    · have h4 : Continuous fun u => (e u ^ 4)⁻¹ := (hce.pow 4).inv₀ fun u => pow_ne_zero 4 (he0 u)
      exact continuousOn_const.add (h4.continuousOn.mul
        ((hQ.sub continuousOn_const).div (hQ.add continuousOn_const) hA0))
  · have hA := hA0 u hu
    have h4 := he0 u
    have h2 := hes u
    have h3 : (e u ^ 2)⁻¹ = Real.cos (2 * π * u) - Real.sin (2 * π * u) * Complex.I := by
      refine inv_eq_of_mul_eq_one_right ?_
      have := Complex.sin_sq_add_cos_sq ((2 * π * u : ℝ) : ℂ)
      rw [h2, Complex.ofReal_cos, Complex.ofReal_sin]
      linear_combination this - Complex.sin ((2 * π * u : ℝ) : ℂ) ^ 2 * Complex.I_sq
    rw [mul_pow, mul_pow, div_pow, Complex.cpow_nat_inv_pow _ two_ne_zero,
      Complex.cpow_nat_inv_pow _ two_ne_zero]
    have e1 : (e u ^ 4)⁻¹ = (e u ^ 2)⁻¹ * (e u ^ 2)⁻¹ := by
      rw [← mul_inv]
      ring
    have e2 : e u ^ 2 * (e u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 h4)
    have e3 : (Q u + c * Complex.I) * ((Q u - c * Complex.I) / (Q u + c * Complex.I)) =
        Q u - c * Complex.I := mul_div_cancel₀ _ hA
    rw [e1]
    linear_combination (e u ^ 2 * (e u ^ 2)⁻¹ * (e u ^ 2)⁻¹ / 2) * e3 +
      ((e u ^ 2)⁻¹ * (Q u - c * Complex.I) / 2) * e2 + (Q u + c * Complex.I) / 2 * h2 +
      (Q u - c * Complex.I) / 2 * h3 + Real.sin (2 * π * u) * c * Complex.I_sq
  · simp only [h10.1, h10.2, h1]
    norm_num

/-- **A square root along one turn of a plane frame** changes its sign. -/
theorem exists_root_turn {Q : ℝ → ℂ} (hQ : ContinuousOn Q (Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, (Q u).im ≠ 0) (h1 : Q 1 = Q 0) {c : ℝ} (hc : 0 < c) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1,
      l u ^ 2 = Real.cos (2 * π * u) * Q u - c * Real.sin (2 * π * u)) ∧ l 1 = -l 0 := by
  have hco : ((fun u => (Q u).im) '' Icc 0 1).OrdConnected :=
    (isPreconnected_Icc.image _ (Complex.continuous_im.comp_continuousOn hQ)).ordConnected
  have hm : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rcases lt_or_gt_of_ne (h0 0 hm) with hn | hp
  · have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (conj (Q u)).im := fun u hu => by
      rw [Complex.conj_im, neg_pos]
      by_contra hle
      obtain ⟨w, hw, e⟩ := hco.out (mem_image_of_mem _ hm) (mem_image_of_mem _ hu)
        ⟨hn.le, not_lt.1 hle⟩
      exact h0 w hw e
    obtain ⟨l, hl, hl2, hl1⟩ := exists_root_turn_of_pos
      (Complex.continuous_conj.comp_continuousOn hQ) hpos (by simp only [comp_apply, h1]) hc
    refine ⟨fun u => conj (l u), Complex.continuous_conj.comp_continuousOn hl, fun u hu => ?_,
      by simp only [hl1, map_neg]⟩
    rw [← map_pow, hl2 u hu]
    simp only [comp_apply, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  · refine exists_root_turn_of_pos hQ (fun u hu => ?_) h1 hc
    by_contra hle
    obtain ⟨w, hw, e⟩ := hco.out (mem_image_of_mem _ hu) (mem_image_of_mem _ hm)
      ⟨not_lt.1 hle, hp.le⟩
    exact h0 w hw e

/-! ### The frame near the core -/

/-- **Thin longitudes.**  The vectors from a thin longitude to the core, moved to a normal vector
of the longitude, are independent of the core and the second normal vector. -/
theorem IsTube.exists_transverse {τ : ℝ × ℂ → ℝ × ℂ} (h : IsTube τ) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ a b c : ℝ,
      fderiv ℝ τ (u, (q * r : ℝ) * Complex.I) (a, b * Complex.I) =
        c • ((1 - q) • (τ (u, 0) - τ (u, (r : ℂ))) +
          q • fderiv ℝ τ (u, (q * r : ℝ) * Complex.I) (0, ((-(2 * π * r) : ℝ) : ℂ))) →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd : Continuous (fderiv ℝ τ) := h.contDiff.continuous_fderiv one_ne_zero
  obtain ⟨C, hCc, hC1, hC0⟩ := exists_quotient h.contDiff (0, 1)
  have hCr : ∀ u r : ℝ, τ (u, (r : ℂ)) - τ (u, 0) = r • C ((u, 0), r) := fun u r => by
    simpa using hC1 (u, 0) r
  set B : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => (1 - p.2.2) • C ((p.2.1, 0), p.1) +
    p.2.2 • fderiv ℝ τ (p.2.1, (p.2.2 * p.1 : ℝ) * Complex.I) (0, ((2 * π : ℝ) : ℂ)) with hB
  set Φ : ℝ × ℝ × ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun p =>
    (fderiv ℝ τ (p.2.1, (p.2.2 * p.1 : ℝ) * Complex.I)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((Complex.imCLM.smulRight Complex.I).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (B p) with hΦ
  have hΦa : ∀ p x, Φ p x = fderiv ℝ τ (p.2.1, (p.2.2 * p.1 : ℝ) * Complex.I)
      (x.1, x.2.im * Complex.I) + x.2.re • B p := fun p x => by
    simp [Φ]
  have hD : Continuous fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ τ (p.2.1, (p.2.2 * p.1 : ℝ) * Complex.I) := hd.comp (by fun_prop)
  have hq : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hCp : Continuous fun p : ℝ × ℝ × ℝ => C ((p.2.1, 0), p.1) := hCc.comp (by fun_prop)
  have hBc : Continuous B :=
    ((continuous_const.sub hq).smul hCp).add (hq.smul (hD.clm_apply continuous_const))
  have hΦc : Continuous Φ := by
    refine continuous_clm_apply.2 fun x => ?_
    simp only [hΦa]
    have hBx : Continuous fun p => x.2.re • B p := hBc.const_smul x.2.re
    exact (hD.clm_apply continuous_const).add hBx
  have h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Injective (Φ (0, p)) := fun p hp => by
    have e : ∀ x, Φ (0, p) x = fderiv ℝ τ (p.1, 0)
        (x.1, x.2.im * Complex.I + (x.2.re * (1 - p.2 + p.2 * (2 * π)) : ℝ)) := fun x => by
      have e2 : ((0 : ℝ), ((2 * π : ℝ) : ℂ)) = (2 * π) • ((0 : ℝ), (1 : ℂ)) := by simp
      rw [hΦa]
      simp only [B, mul_zero, Complex.ofReal_zero, zero_mul, hC0, e2, map_smul, smul_smul,
        ← add_smul]
      rw [← map_smul, ← map_add]
      congr 1
      refine Prod.ext (by simp) ?_
      simp
    intro x y hxy
    rw [e, e] at hxy
    have h2 := h.injective_fderiv _ hxy
    have h3 := congrArg Prod.snd h2
    have h4 : x.1 = y.1 := (Prod.mk.inj h2).1
    have hpos : 0 < 1 - p.2 + p.2 * (2 * π) := by
      nlinarith [hp.2.1, hp.2.2, Real.two_le_pi]
    refine Prod.ext h4 (Complex.ext ?_ ?_)
    · simpa [hpos.ne'] using congrArg Complex.re h3
    · simpa using congrArg Complex.im h3
  obtain ⟨ε, hε, hinj⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r p => Injective (Φ (r, p))) fun p hp =>
      hΦc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (h0 p hp)))
  refine ⟨ε / 2, half_pos hε, fun r hr u hu q hq a b c hab => ?_⟩
  have hi : Injective (Φ (r, u, q)) := hinj (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
    linarith [hr.2]) (u, q) ⟨hu, hq⟩
  have e1 : Φ (r, u, q) (a, b * Complex.I) = Φ (r, u, q) (0, ((-(c * r) : ℝ) : ℂ)) := by
    have e2 : ((0 : ℝ), ((-(2 * π * r) : ℝ) : ℂ)) = (-r) • ((0 : ℝ), ((2 * π : ℝ) : ℂ)) := by
      simp [mul_comm]
    have e3 : τ (u, 0) - τ (u, (r : ℂ)) = (-r) • C ((u, 0), r) := by rw [neg_smul, ← hCr, neg_sub]
    rw [hΦa, hΦa]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, zero_smul, Complex.ofReal_zero]
    rw [hab, e2, e3, map_smul]
    simp only [B]
    rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, map_zero, zero_add]
    module
  have e2 := hi e1
  have e3 := congrArg Prod.snd e2
  have e4 := congrArg Complex.re e3
  have e5 := congrArg Complex.im e3
  refine ⟨congrArg Prod.fst e2, by simpa using e5, ?_⟩
  simpa [hr.1.ne'] using e4

/-! ### Frames and turns -/

/-- The normal coordinate is additive. -/
theorem normal_add (s : ℂ × ℂ) (Y Z : ℝ × ℂ) : normal s (Y + Z) = normal s Y + normal s Z := by
  rw [normal, map_add]
  rfl

/-- A square root of the turn moves the spinor of a frame to a spinor of the turned frame. -/
theorem IsFrameSpinor.turn {v Y : ℝ × ℂ} {s : ℂ × ℂ} (h : IsFrameSpinor v Y s) {ρ : ℂ}
    (hρ : ρ ≠ 0) : IsFrameSpinor (turn (ρ ^ 2) v) (turn (ρ ^ 2) Y) (conj ρ * s.1, ρ * s.2) := by
  have hn : ((‖ρ ^ 2‖ : ℝ) : ℂ) = ρ * conj ρ := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  have hl : len (SurgeryFrame.turn (ρ ^ 2) v) = ‖ρ ^ 2‖ * len v := by
    rw [turn_apply, len, len, norm_mul, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hN : normal (conj ρ * s.1, ρ * s.2) (SurgeryFrame.turn (ρ ^ 2) Y) =
      ((‖ρ ^ 2‖ ^ 2 : ℝ) : ℂ) * normal s Y := by
    rw [turn_apply]
    simp only [normal_eq, map_mul, map_pow]
    push_cast
    rw [hn]
    ring
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hl, turn_apply]
    simp only [map_mul, map_pow]
    rw [← mul_sub, Complex.ofReal_mul, hn]
    linear_combination conj ρ ^ 2 * ρ * h1
  · rw [hl, turn_apply]
    dsimp only
    rw [← mul_add, Complex.ofReal_mul, hn]
    linear_combination ρ ^ 2 * conj ρ * h2
  · rw [hN, Complex.re_ofReal_mul]
    exact mul_pos (pow_pos (norm_pos_iff.2 (pow_ne_zero 2 hρ)) 2) h3
  · rw [hN, Complex.im_ofReal_mul, h4, mul_zero]

/-- The normal coordinates of a family of vectors are continuous. -/
theorem continuousOn_normal {s : ℝ → ℂ × ℂ} {Y : ℝ → ℝ × ℂ} {K : Set ℝ} (hs : ContinuousOn s K)
    (hY : ContinuousOn Y K) : ContinuousOn (fun u => normal (s u) (Y u)) K := by
  have h := continuous_normal.comp_continuousOn (hs.prodMk hY)
  exact h

/-- **A rotating frame.**  Let a square root of the normal coordinate of `X` take up the sign `-ν`
against the spinor, and `ρ` the sign `ν`.  Then the frame with the vector that turns once from `Y`
through `-X`, turned by the square of `ρ`, lifts to a loop of spinors. -/
theorem exists_loop_of_root {s : ℝ → ℂ × ℂ} (hs : ContinuousOn s (Icc 0 1)) {v X Y : ℝ → ℝ × ℂ}
    (hX : ContinuousOn X (Icc 0 1)) (hY : ContinuousOn Y (Icc 0 1))
    (hsp : ∀ u ∈ Icc (0 : ℝ) 1, v u ≠ 0 ∧ IsSpinor (v u) (s u) ∧ s u ≠ 0)
    (hfree : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b c : ℝ, a • X u + b • Y u = c • v u → a = 0 ∧ b = 0)
    (hX1 : X 1 = X 0) (hY1 : Y 1 = Y 0) {κ ν : ℂ} (hκ : κ ≠ 0) (hν : ν = 1 ∨ ν = -1)
    (hs1 : s 1 = (κ * (s 0).1, κ * (s 0).2)) {m ρ : ℝ → ℂ} (hm : Continuous m)
    (hm2 : ∀ u ∈ Icc (0 : ℝ) 1, m u ≠ 0 ∧ m u ^ 2 = normal (s u) (X u))
    (hm1 : m 1 = -(ν * κ * m 0)) (hρ : Continuous ρ) (hρ0 : ∀ u ∈ Icc (0 : ℝ) 1, ρ u ≠ 0)
    (hρ1 : ρ 1 = ν * ρ 0) {c : ℝ} (hc : 0 < c) :
    ∃ s₀ : ℝ → ℂ × ℂ, ContinuousOn s₀ (Icc 0 1) ∧ s₀ 1 = s₀ 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      IsFrameSpinor (turn (ρ u ^ 2) (v u)) (turn (ρ u ^ 2)
        ((-(c * Real.sin (2 * π * u))) • X u + Real.cos (2 * π * u) • Y u)) (s₀ u) := by
  have hlin : ∀ u, ∀ a b : ℝ, normal (s u) (a • X u + b • Y u) =
      a * normal (s u) (X u) + b * normal (s u) (Y u) := fun u a b => by
    rw [normal_add, normal_smul, normal_smul]
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ,
      a * normal (s u) (X u) + b * normal (s u) (Y u) = 0 → a = 0 ∧ b = 0 := by
    intro u hu a b e
    rw [← hlin] at e
    by_contra hab
    exact normal_ne_zero (hsp u hu).1 (hsp u hu).2.1 (hsp u hu).2.2
      (fun c e' => hab (hfree u hu a b c e')) e
  have hX0 : ∀ u ∈ Icc (0 : ℝ) 1, normal (s u) (X u) ≠ 0 := fun u hu =>
    (hm2 u hu).2 ▸ pow_ne_zero 2 (hm2 u hu).1
  have him : ∀ u ∈ Icc (0 : ℝ) 1, (normal (s u) (Y u) / normal (s u) (X u)).im ≠ 0 := by
    intro u hu e
    have e1 : normal (s u) (Y u) =
        ((normal (s u) (Y u) / normal (s u) (X u)).re : ℂ) * normal (s u) (X u) := by
      rw [show ((normal (s u) (Y u) / normal (s u) (X u)).re : ℂ) =
        normal (s u) (Y u) / normal (s u) (X u) from Complex.ext rfl e.symm,
        div_mul_cancel₀ _ (hX0 u hu)]
    refine one_ne_zero (hne u hu (-(normal (s u) (Y u) / normal (s u) (X u)).re) 1 ?_).2
    push_cast
    linear_combination e1
  have hQ1 : normal (s 1) (Y 1) / normal (s 1) (X 1) = normal (s 0) (Y 0) / normal (s 0) (X 0) := by
    simp only [hs1, hX1, hY1, normal_mul]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hκ)
  obtain ⟨l, hl, hl2, hl1⟩ := exists_root_turn
    (Q := fun u => normal (s u) (Y u) / normal (s u) (X u))
    ((continuousOn_normal hs hY).div (continuousOn_normal hs hX) hX0) him hQ1 hc
  have hR2 : ∀ u ∈ Icc (0 : ℝ) 1, (m u * l u) ^ 2 = normal (s u)
      ((-(c * Real.sin (2 * π * u))) • X u + Real.cos (2 * π * u) • Y u) := fun u hu => by
    have := hX0 u hu
    rw [hlin, mul_pow, (hm2 u hu).2, hl2 u hu]
    push_cast
    field_simp
    ring
  have hR0 : ∀ u ∈ Icc (0 : ℝ) 1, m u * l u ≠ 0 := fun u hu e => by
    have h1 := hR2 u hu
    rw [e, hlin, zero_pow two_ne_zero] at h1
    obtain ⟨h2, h3⟩ := hne u hu _ _ h1.symm
    have := Real.sin_sq_add_cos_sq (2 * π * u)
    rw [h3, (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hc.ne'] at this
    norm_num at this
  refine ⟨fun u => (conj (ρ u) * ((m u * l u)⁻¹ * (s u).1), ρ u * ((m u * l u)⁻¹ * (s u).2)),
    ?_, ?_, fun u hu => ?_⟩
  · have hi : ContinuousOn (fun u => (m u * l u)⁻¹) (Icc 0 1) :=
      (hm.continuousOn.mul hl).inv₀ hR0
    exact ((Complex.continuous_conj.comp hρ).continuousOn.mul (hi.mul hs.fst)).prodMk
      (hρ.continuousOn.mul (hi.mul hs.snd))
  · have h0 := hR0 0 (left_mem_Icc.2 zero_le_one)
    simp only [hρ1, hm1, hl1, hs1]
    rcases hν with rfl | rfl
    · refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp
    · refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp
  · refine IsFrameSpinor.turn (s := ((m u * l u)⁻¹ * (s u).1, (m u * l u)⁻¹ * (s u).2))
      ⟨(hsp u hu).2.1.mul _, ?_⟩ (hρ0 u hu)
    rw [normal_mul, ← hR2 u hu, ← mul_pow, inv_mul_cancel₀ (hR0 u hu)]
    simp

/-- A turn with a factor is injective. -/
theorem injective_turn {c : ℂ} (hc : c ≠ 0) : Injective (turn c) := fun v w e => by
  rw [turn_apply, turn_apply, Prod.mk.injEq] at e
  exact Prod.ext (mul_left_cancel₀ (norm_ne_zero_iff.2 hc) e.1) (mul_left_cancel₀ hc e.2)

/-- **The frame along a longitude.**  Let the square root of `g` along a thin longitude of a tube
take up the sign of the vectors from the longitude to the core.  Then the frame of a new meridian,
turned by `g`, lifts to a loop of spinors. -/
theorem IsTube.exists_frameSpinor_longitude {τ : ℝ × ℂ → ℝ × ℂ} (h : IsTube τ) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∀ S α β ν,
      IsSquareLift (fun p => τ (p.2, 0) - τ (p.1, (r : ℂ))) S α β ν →
      ∀ g : ℝ × ℂ → ℂ, Continuous g →
      (∀ u θ : ℝ, g (τ (u, r * Complex.exp (θ * Complex.I))) ≠ 0) →
      HasRootSign (fun u => g (τ (u, (r : ℂ)))) ν →
      ∀ T : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, Continuous T → (∀ x, Injective (T x)) →
      T 0 = ContinuousLinearMap.id ℝ _ →
      ∃ s : ℝ → ℂ × ℂ, ContinuousOn s (Icc 0 1) ∧ s 1 = s 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        let x := τ (u, r * Complex.I)
        let D := (turn (g x)).comp ((T x).comp (fderiv ℝ τ (u, r * Complex.I)))
        IsFrameSpinor (D (0, ((-(2 * π * r) : ℝ) : ℂ)))
          (D (-(Real.sin (2 * π * u) / (2 * π * r)), Real.cos (2 * π * u) * Complex.I)) (s u) := by
  obtain ⟨G, hG, hGd, hG0, hside, r₁, hr₁, hch⟩ := h.exists_chord
  obtain ⟨r₂, hr₂, hind⟩ := h.exists_transverse
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr S α β ν hS g hg hg0 ⟨ρ, hρ, hρ2, hρ1⟩ T hT hTi
    hT0 => ?_⟩
  have hr0 : 0 < r := hr.1
  replace hind := hind r ⟨hr0, hr.2.trans (min_le_right _ _)⟩
  replace hch := hch r ⟨hr0, hr.2.trans (min_le_left _ _)⟩
  obtain ⟨m, hm, hm2, hm1⟩ := hS.exists_root_diagonal hG hG0 hside
    (fun s t h0 h1 h2 c hc => (hch s t h0 h1 h2 c hc).1)
    fun s t h0 h1 h2 c hc => (hch s t h0 h1 h2 c hc).2
  have hτ : Continuous τ := h.contDiff.continuous
  have hd : Continuous (fderiv ℝ τ) := h.contDiff.continuous_fderiv one_ne_zero
  -- the vectors of the frames, and their motion
  set W : ℝ × ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun p =>
    fderiv ℝ τ (p.2, (p.1 * r : ℝ) * Complex.I) with hW
  set A : ℝ × ℝ → ℝ × ℂ := fun p => (1 - p.1) • (τ (p.2, 0) - τ (p.2, (r : ℂ))) +
    p.1 • W p (0, ((-(2 * π * r) : ℝ) : ℂ)) with hA
  set E : ℝ × ℝ → ℝ × ℂ := fun p =>
    W p (-(Real.sin (2 * π * p.2) / (2 * π * r)), Real.cos (2 * π * p.2) * Complex.I) with hE
  set L : ℝ × ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun p =>
    (turn (g (τ (p.2, r * Complex.exp ((π / 2 * p.1 : ℝ) * Complex.I))))).comp
      (T (p.1 • τ (p.2, r * Complex.I))) with hL
  have hA0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, A p ≠ 0 := fun p hp e =>
    one_ne_zero (hind p.2 hp.2 p.1 hp.1 0 0 1 (by
      rw [Complex.ofReal_zero, zero_mul, one_smul]
      exact (map_zero _).trans e.symm)).2.2
  have hEA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ c : ℝ, E p ≠ c • A p := fun p hp c e => by
    obtain ⟨h1, h2, -⟩ := hind p.2 hp.2 p.1 hp.1 _ _ c e
    have := Real.sin_sq_add_cos_sq (2 * π * p.2)
    rw [h2, show Real.sin (2 * π * p.2) = 0 by
      rw [neg_eq_zero, div_eq_zero_iff] at h1
      exact h1.resolve_right (by positivity)] at this
    norm_num at this
  have hLi : ∀ p, Injective (L p) := fun p => (injective_turn (hg0 _ _)).comp (hTi _)
  have hWc : Continuous W := hd.comp (by fun_prop)
  have hAc : Continuous A := by
    have h1 : Continuous fun p : ℝ × ℝ => τ (p.2, 0) - τ (p.2, (r : ℂ)) :=
      (hτ.comp (by fun_prop)).sub (hτ.comp (by fun_prop))
    have h2 : Continuous fun p : ℝ × ℝ => W p (0, ((-(2 * π * r) : ℝ) : ℂ)) :=
      hWc.clm_apply continuous_const
    exact ((continuous_const.sub continuous_fst).smul h1).add (continuous_fst.smul h2)
  have hEc : Continuous E := hWc.clm_apply (by fun_prop)
  have hLc : ∀ {F : ℝ × ℝ → ℝ × ℂ}, Continuous F → Continuous fun p => L p (F p) := by
    intro F hF
    have h1 : Continuous fun p : ℝ × ℝ =>
        g (τ (p.2, r * Complex.exp ((π / 2 * p.1 : ℝ) * Complex.I))) :=
      hg.comp (hτ.comp (by fun_prop))
    have h2 : Continuous fun p : ℝ × ℝ => T (p.1 • τ (p.2, r * Complex.I)) (F p) :=
      (hT.comp (continuous_fst.smul (hτ.comp (by fun_prop)))).clm_apply hF
    exact (h1.norm.mul h2.fst).prodMk (h1.mul h2.snd)
  have hτ1 : ∀ z, τ (1, z) = τ (0, z) := fun z => by simpa using h.periodic 0 z
  have hd1 : ∀ z, fderiv ℝ τ (1, z) = fderiv ℝ τ (0, z) := fun z => by
    simpa using h.fderiv_add_one 0 z
  -- the frame along the core
  have hdiag : ∀ u ∈ Icc (0 : ℝ) 1, (u, u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun u hu => ⟨hu, hu⟩
  have hS1 : S (1, 1) = ((α 0 * β 1) ^ 2 * (S (0, 0)).1, (α 0 * β 1) ^ 2 * (S (0, 0)).2) := by
    rw [(hS.right 1 (right_mem_Icc.2 zero_le_one)).2, (hS.left 0 (left_mem_Icc.2 zero_le_one)).2,
      smul_smul, mul_pow, mul_comm]
    rfl
  have hκ : (α 0 * β 1) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero
    (hS.left 0 (left_mem_Icc.2 zero_le_one)).1 (hS.right 1 (right_mem_Icc.2 zero_le_one)).1)
  have hWu : ∀ w, Continuous fun u => fderiv ℝ τ (u, 0) w := fun w =>
    (hd.comp (by fun_prop : Continuous fun u : ℝ => (u, (0 : ℂ)))).clm_apply continuous_const
  have hW0 : ∀ u, W (0, u) = fderiv ℝ τ (u, 0) := fun u => by simp [W]
  have hlin : ∀ u, ∀ a b : ℝ, fderiv ℝ τ (u, 0) (a, b * Complex.I) =
      a • fderiv ℝ τ (u, 0) (1, 0) + b • fderiv ℝ τ (u, 0) (0, Complex.I) := fun u a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  obtain ⟨s₀, hs₀, hs₁, hsp⟩ := exists_loop_of_root (s := fun u => S (u, u))
    (v := fun u => τ (u, 0) - τ (u, (r : ℂ))) (hS.continuousOn.comp (by fun_prop) hdiag)
    (hWu (1, 0)).continuousOn (hWu (0, Complex.I)).continuousOn
    (fun u hu => hS.isSpinor _ (hdiag u hu))
    (fun u hu a b c e => (hind u hu 0 (left_mem_Icc.2 zero_le_one) a b c (by
      simpa [hlin] using e)).imp_right And.left)
    (by rw [hd1]) (by rw [hd1]) hκ hS.sign hS1 hm (fun u hu => by rw [← hGd]; exact hm2 u hu) hm1
    hρ (fun u hu => (hρ2 u hu).1) hρ1 (c := 1 / (2 * π * r)) (by positivity)
  have hL0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w, L (0, u) w = turn (ρ u ^ 2) w := fun u hu w => by
    simp only [L, ContinuousLinearMap.comp_apply, zero_smul, hT0, (hρ2 u hu).2]
    simp
  -- the motion to the longitude
  obtain ⟨s₁, h1, h2, h3⟩ := exists_loop_frameSpinor (v := fun p => L p (A p))
    (Y := fun p => L p (E p)) (hLc hAc).continuousOn (hLc hEc).continuousOn
    (fun p hp => ⟨fun e => hA0 p hp (hLi p (e.trans (map_zero _).symm)), fun c e =>
      hEA p hp c (hLi p (e.trans (map_smul _ _ _).symm))⟩)
    (fun t _ => by constructor <;> simp [L, A, E, W, hτ1, hd1]) hs₀ hs₁ fun u hu => by
      rw [hL0 u hu, hL0 u hu]
      convert hsp u hu using 2
      · simp [A]
      · rw [div_mul_eq_mul_div, one_mul, ← hlin, ← hW0]
  refine ⟨s₁, h1, h2, fun u hu => ?_⟩
  have h4 := h3 u hu
  have e1 : ((π / 2 * (1 : ℝ) : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I := by push_cast; ring
  simp only [L, A, E, W, e1, Complex.exp_pi_div_two_mul_I, one_mul, one_smul, sub_self, zero_smul,
    zero_add] at h4
  exact h4

end FurtherProofs.DInvariant.SurgeryFrame
