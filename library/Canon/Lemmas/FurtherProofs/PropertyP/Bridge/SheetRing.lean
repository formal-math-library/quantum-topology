/-
The ring around the crossing of two sheets of holes.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CrossingBand

/-!
# The ring around a crossing

Two sheets in a collar of a surface cross along a circle.  Around this circle there is a ring, in
which the time and the two maps to the circle are explicit functions.

## Main results

* `FurtherProofs.PropertyP.exists_sign_det_mfderiv`: the derivative of a local diffeomorphism has
  one sign on a connected set.
* `FurtherProofs.PropertyP.isLocalDiffeomorphAt_ringCoord`: the coordinates of the crossing.
* `FurtherProofs.PropertyP.IsSheetPair.exists_ring`: the ring.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The sign of a local diffeomorphism.**  On a connected set of a vector space its derivative has
one sign in a frame. -/
theorem exists_sign_det_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {f : Fin n → (y : M) → TangentSpace I y}
    (hf : IsLocalFrameOn I E ∞ f univ) {v : Fin n → V} (hv : LinearIndependent ℝ v) {U : Set V}
    (hU : IsOpen U) (hUc : IsPreconnected U) {κ : V → M}
    (hκ : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ κ q) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ U, ∃ A : Matrix (Fin n) (Fin n) ℝ, 0 < s * A.det ∧
      ∀ i, mfderiv 𝓘(ℝ, V) I κ q (v i) = ∑ k, A i k • f k (κ q) := by
  let A : V → Matrix (Fin n) (Fin n) ℝ := fun q i k =>
    hf.coeff k (κ q) (mfderiv 𝓘(ℝ, V) I κ q (v i))
  have hA : ∀ q i, mfderiv 𝓘(ℝ, V) I κ q (v i) = ∑ k, A q i k • f k (κ q) := fun q i => by
    simpa [A, IsLocalFrameOn.coeff] using
      ((hf.toBasisAt (mem_univ (κ q))).sum_repr (mfderiv 𝓘(ℝ, V) I κ q (v i))).symm
  have h0 : ∀ q ∈ U, (A q).det ≠ 0 := fun q hq h => by
    obtain ⟨w, hw, hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine hw (funext (Fintype.linearIndependent_iff.1 hv w
      (((hκ q hq).mfderivToContinuousLinearEquiv (by simp)).injective (Eq.trans ?_
        (map_zero (mfderiv 𝓘(ℝ, V) I κ q)).symm))))
    refine (map_sum (mfderiv 𝓘(ℝ, V) I κ q) _ _).trans ?_
    have h1 : ∀ i, mfderiv 𝓘(ℝ, V) I κ q (w i • v i) = ∑ k, (w i * A q i k) • f k (κ q) :=
      fun i => (map_smul (mfderiv 𝓘(ℝ, V) I κ q) (w i) (v i)).trans
        ((congrArg (w i • ·) (hA q i)).trans (Finset.smul_sum.trans
          (Finset.sum_congr rfl fun k _ => smul_smul _ _ _)))
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_smul, show ∑ i, w i * A q i k = 0 from congrFun hwA k, zero_smul]
  have hc : ContinuousOn (fun q => (A q).det) U := by
    refine (continuous_id.matrix_det).comp_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_)
    have h1 : ContMDiffOn 𝓘(ℝ, V) I ∞ κ U := fun q hq => (hκ q hq).contMDiffAt.contMDiffWithinAt
    have h2 : Continuous fun q : V => (⟨q, v i⟩ : TangentBundle 𝓘(ℝ, V) V) :=
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (n := 0))).continuous
    have h3 := ((continuous_apply k).comp (contMDiff_frame_coeff_totalSpace hf).continuous)
      |>.comp_continuousOn ((h1.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp
        h2.continuousOn fun q hq => hq)
    refine h3.congr fun q hq => ?_
    simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hq]
  have h1 : (∀ q ∈ U, 0 < (A q).det) ∨ ∀ q ∈ U, (A q).det < 0 := by
    by_contra h
    push Not at h
    obtain ⟨⟨q, hq, hq0⟩, p, hp, hp0⟩ := h
    obtain ⟨r, hr, hr0⟩ := hUc.intermediate_value hq hp hc ⟨hq0, hp0⟩
    exact h0 r hr hr0
  rcases h1 with h1 | h1
  · exact ⟨1, .inl rfl, fun q hq => ⟨A q, by rw [one_mul]; exact h1 q hq, hA q⟩⟩
  · exact ⟨-1, .inr rfl, fun q hq => ⟨A q, by linarith [h1 q hq], hA q⟩⟩

/-- The point of the ring in the coordinates of the crossing: its time, a point of the annulus, and
its place in the collar. -/
def ringCoord (c η : ℝ) (q : ℂ × ℂ) : ℝ × ℂ × ℝ :=
  (1 / 2 + q.2.re / 10,
    Real.exp (2 * Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10) -
      2 / c * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10) - Real.log ‖q.1‖) • q.1,
    2 / c * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10))

/-- The inverse of the coordinates of the crossing. -/
def ringCoordInv (c η : ℝ) (p : ℝ × ℂ × ℝ) : ℂ × ℂ :=
  (Real.exp (η * (5 * (Real.tan (c * p.2.2 / 2) - Real.tan ((Real.log ‖p.2.1‖ + p.2.2) / 2))) -
      Real.log ‖p.2.1‖) • p.2.1,
    ⟨10 * (p.1 - 1 / 2),
      5 * (Real.tan (c * p.2.2 / 2) + Real.tan ((Real.log ‖p.2.1‖ + p.2.2) / 2))⟩)

private theorem log_norm_exp_smul {u : ℂ} (hu : u ≠ 0) (a : ℝ) :
    Real.log ‖Real.exp (a - Real.log ‖u‖) • u‖ = a := by
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hu), Real.log_exp, sub_add_cancel]

section Point

variable {c η : ℝ} (hc : c ≠ 0) (hη : η = 1 ∨ η = -1)
include hc hη

theorem ringCoordInv_ringCoord {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ringCoordInv c η (ringCoord c η q) = q := by
  have h1 : ∀ x : ℝ, c * (2 / c * x) / 2 = x := fun x => by field_simp
  have h2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have h3 := log_norm_exp_smul hq (2 * Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10) -
      2 / c * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10))
  have h4 : ∀ x y : ℝ, (2 * x - y + y) / 2 = x := fun x y => by ring
  simp only [ringCoordInv, ringCoord, h1, h3, h4, Real.tan_arctan]
  refine Prod.ext ?_ (Complex.ext (show 10 * (1 / 2 + q.2.re / 10 - 1 / 2) = q.2.re by ring) ?_)
  · rw [smul_smul, ← Real.exp_add]
    have h5 : η * (5 * ((q.2.im + η * Real.log ‖q.1‖) / 10 - (q.2.im - η * Real.log ‖q.1‖) / 10)) =
        Real.log ‖q.1‖ := by linear_combination (Real.log ‖q.1‖) * h2
    rw [h5, sub_add_sub_cancel', sub_self, Real.exp_zero, one_smul]
  · show 5 * ((q.2.im + η * Real.log ‖q.1‖) / 10 + (q.2.im - η * Real.log ‖q.1‖) / 10) = q.2.im
    ring

theorem ringCoord_ringCoordInv {p : ℝ × ℂ × ℝ} (hp : p.2.1 ≠ 0)
    (h1 : c * p.2.2 / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h2 : (Real.log ‖p.2.1‖ + p.2.2) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ringCoord c η (ringCoordInv c η p) = p := by
  have h3 := log_norm_exp_smul hp (η * (5 * (Real.tan (c * p.2.2 / 2) -
    Real.tan ((Real.log ‖p.2.1‖ + p.2.2) / 2))))
  have h4 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have h5 : ∀ x y : ℝ, (5 * (x + y) + η * (η * (5 * (x - y)))) / 10 = x := fun x y => by
    linear_combination (5 * (x - y)) / 10 * h4
  have h6 : ∀ x y : ℝ, (5 * (x + y) - η * (η * (5 * (x - y)))) / 10 = y := fun x y => by
    linear_combination -(5 * (x - y)) / 10 * h4
  simp only [ringCoordInv, ringCoord, h3, h5, h6, Real.arctan_tan h1.1 h1.2,
    Real.arctan_tan h2.1 h2.2]
  have h7 : 2 / c * (c * p.2.2 / 2) = p.2.2 := by field_simp
  refine Prod.ext (by ring) (Prod.ext ?_ h7)
  rw [smul_smul, ← Real.exp_add, h7]
  ring_nf
  simp

/-- The coordinates of the crossing are smooth, with a smooth inverse. -/
theorem isLocalDiffeomorphAt_ringCoord {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) ∞ (ringCoord c η) q := by
  let T : Set (ℝ × ℂ × ℝ) := {p | p.2.1 ≠ 0 ∧ c * p.2.2 / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    (Real.log ‖p.2.1‖ + p.2.2) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hlog : ∀ p : ℝ × ℂ × ℝ, p.2.1 ≠ 0 →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => Real.log ‖p.2.1‖) p := fun p hp =>
    ((contDiffAt_norm ℝ hp).comp p (contDiffAt_fst.comp p contDiffAt_snd)).log
      (norm_ne_zero_iff.2 hp)
  have hlog' : ∀ q : ℂ × ℂ, q.1 ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => Real.log ‖q.1‖) q :=
    fun q hq => ((contDiffAt_norm ℝ hq).comp q contDiffAt_fst).log (norm_ne_zero_iff.2 hq)
  have hT : IsOpen T := by
    have h1 : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} := isOpen_ne.preimage (by fun_prop)
    have h2 : ContinuousOn (fun p : ℝ × ℂ × ℝ => (c * p.2.2 / 2, (Real.log ‖p.2.1‖ + p.2.2) / 2))
        {p | p.2.1 ≠ 0} := fun p hp => ContinuousAt.continuousWithinAt (by
      have := (hlog p hp).continuousAt
      fun_prop)
    exact h2.isOpen_inter_preimage h1 (isOpen_Ioo.prod isOpen_Ioo)
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) ∞ (ringCoord c η)
      {q | q.1 ≠ 0} := by
    intro q hq
    have h2 := hlog' q hq
    have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2.im) q :=
      Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_snd
    have h4 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2.re) q :=
      Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_snd
    have h5 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
        Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10)) q :=
      ((h3.add (contDiffAt_const.mul h2)).div_const 10).arctan
    have h6 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
        Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10)) q :=
      ((h3.sub (contDiffAt_const.mul h2)).div_const 10).arctan
    refine (ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_ ?_)).contMDiffWithinAt
    · exact (contDiffAt_const.add (h4.div_const 10)).contMDiffAt
    · exact (((contDiffAt_const.mul h6).sub (contDiffAt_const.mul h5)).sub h2).exp.smul
        contDiffAt_fst |>.contMDiffAt
    · exact (contDiffAt_const.mul h5).contMDiffAt
  have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) 𝓘(ℝ, ℂ × ℂ) ∞ (ringCoordInv c η) T := by
    have hid : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) 𝓘(ℝ, ℝ × ℂ × ℝ) ∞
        fun p : ℝ × ℂ × ℝ => p := contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ContMDiffAt.comp p (f := fun p => p) (g := ringCoordInv c η)
      (ContDiffAt.contMDiffAt ?_) hid.contMDiffAt
    have h3 := hlog p hp.1
    have hcos : ∀ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Real.cos x ≠ 0 := fun x hx =>
      (Real.cos_pos_of_mem_Ioo hx).ne'
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => Real.tan (c * p.2.2 / 2)) p :=
      (Real.contDiffAt_tan.2 (hcos _ hp.2.1)).comp p (f := fun p : ℝ × ℂ × ℝ => c * p.2.2 / 2)
        (by fun_prop)
    have h5 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ =>
        Real.tan ((Real.log ‖p.2.1‖ + p.2.2) / 2)) p :=
      (Real.contDiffAt_tan.2 (hcos _ hp.2.2)).comp p (f := fun p : ℝ × ℂ × ℝ =>
        (Real.log ‖p.2.1‖ + p.2.2) / 2) (by fun_prop)
    refine ContDiffAt.prodMk ?_ ?_
    · exact ((contDiffAt_const.mul (contDiffAt_const.mul (h4.sub h5))).sub h3).exp.smul
        (contDiffAt_fst.comp p contDiffAt_snd)
    · refine (Complex.equivRealProdCLM.symm.contDiff.contDiffAt).comp p
        (ContDiffAt.prodMk (f := fun p : ℝ × ℂ × ℝ => 10 * (p.1 - 1 / 2)) (by fun_prop)
          (contDiffAt_const.mul (h4.add h5)))
  exact ⟨{
    toFun := ringCoord c η
    invFun := ringCoordInv c η
    source := {q | q.1 ≠ 0}
    target := T
    map_source' := fun q hq => by
      have h3 : ∀ x : ℝ, c * (2 / c * x) / 2 = x := fun x => by field_simp
      have h4 : ∀ x y : ℝ, (2 * x - y + y) / 2 = x := fun x y => by ring
      refine ⟨smul_ne_zero (Real.exp_pos _).ne' hq, ?_, ?_⟩
      · simp only [ringCoord, h3]
        exact Real.arctan_mem_Ioo _
      · simp only [ringCoord, log_norm_exp_smul hq, h4]
        exact Real.arctan_mem_Ioo _
    map_target' := fun p hp => smul_ne_zero (Real.exp_pos _).ne' hp.1
    left_inv' := fun q hq => ringCoordInv_ringCoord hc hη hq
    right_inv' := fun p hp => ringCoord_ringCoordInv hc hη hp.1 hp.2.1 hp.2.2
    open_source := isOpen_ne.preimage continuous_fst
    open_target := hT
    contMDiffOn_toFun := h1
    contMDiffOn_invFun := h2 }, hq, fun _ _ => rfl⟩

end Point

/-- The number of norm one whose half angle has the tangent `v`. -/
private theorem exp_two_mul_arctan (v : ℝ) : Complex.exp ((2 * Real.arctan v : ℝ) * Complex.I) =
    (1 + v * Complex.I) / (1 - v * Complex.I) := by
  have h1 : (Real.cos (Real.arctan v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.cos_arctan_pos v).ne'
  have h2 : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Complex.exp ((ε * Real.arctan v : ℝ) * Complex.I) =
      Real.cos (Real.arctan v) * (1 + ε * v * Complex.I) := fun ε hε => by
    have h3 : Real.sin (Real.arctan v) = Real.cos (Real.arctan v) * v := by
      nth_rw 3 [← Real.tan_arctan v]
      rw [mul_comm, Real.tan_mul_cos (Real.cos_arctan_pos v).ne']
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hε with rfl | rfl
    · rw [one_mul, h3]
      push_cast
      ring
    · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, h3]
      push_cast
      ring
  have h3 := h2 1 (.inl rfl)
  have h4 := h2 (-1) (.inr rfl)
  have h5 : (1 - v * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  rw [eq_div_iff h5, show ((2 * Real.arctan v : ℝ) * Complex.I : ℂ) =
    (1 * Real.arctan v : ℝ) * Complex.I - (-1 * Real.arctan v : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_sub, h3, h4, div_mul_eq_mul_div, div_eq_iff]
  · push_cast
    ring
  · refine mul_ne_zero h1 ?_
    push_cast
    simpa [sub_eq_add_neg] using h5

private theorem tanSq_exp {θ : ℝ} (h : |θ| < Real.pi) :
    tanSq (Complex.exp (θ * Complex.I)) = Real.tan (θ / 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 := Real.cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith, by linarith⟩
  have h4 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have h5 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [tanSq, Complex.exp_ofReal_mul_I_re, h4, Real.tan_eq_sin_div_cos, div_pow,
    div_eq_div_iff (by nlinarith) (by positivity)]
  linear_combination (-2 * Real.cos (θ / 2) ^ 2) * h5

/-- The ring is connected. -/
theorem isPreconnected_ring (r : ℝ) : IsPreconnected (ring r) := by
  have h1 : ring r = (fun p : ℂ × ℂ => (Complex.exp p.1, p.2)) ''
      {p | p.1.re ^ 2 + ‖p.2‖ ^ 2 < r ^ 2} := by
    ext q
    constructor
    · exact fun hq => ⟨(Complex.log q.1, q.2), by simpa [Complex.log_re] using hq.2,
        Prod.ext (Complex.exp_log hq.1) rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Complex.exp_ne_zero _, by simpa [Complex.norm_exp] using hp⟩
  rw [h1]
  refine IsPreconnected.image ?_ _ (by fun_prop)
  rcases ({p : ℂ × ℂ | p.1.re ^ 2 + ‖p.2‖ ^ 2 < r ^ 2}).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isPreconnected_empty
  obtain ⟨p, hp⟩ := h
  have h0 : (0 : ℂ × ℂ) ∈ {p : ℂ × ℂ | p.1.re ^ 2 + ‖p.2‖ ^ 2 < r ^ 2} := by
    simpa using (add_nonneg (sq_nonneg p.1.re) (sq_nonneg ‖p.2‖)).trans_lt hp
  refine (StarConvex.isPathConnected (starConvex_zero_iff.2 fun p hp a ha ha1 => ?_)
    h0).isConnected.isPreconnected
  have h2 : (a • p).1.re ^ 2 + ‖(a • p).2‖ ^ 2 = a ^ 2 * (p.1.re ^ 2 + ‖p.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Complex.smul_re, smul_eq_mul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [mem_ofPred_eq, h2]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha ha1)).trans_lt hp

private theorem abs_arctan_le (v : ℝ) : |Real.arctan v| ≤ |v| := by
  have h1 : ∀ v : ℝ, 0 ≤ v → Real.arctan v ≤ v := fun v hv => by
    simpa using Real.le_tan (Real.arctan_nonneg.2 hv) (Real.arctan_lt_pi_div_two v)
  rcases abs_cases v with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, abs_of_nonneg (Real.arctan_nonneg.2 h3)]
    exact h1 v h3
  · rw [h2, ← abs_neg, ← Real.arctan_neg, abs_of_nonneg (Real.arctan_nonneg.2 (by linarith))]
    exact h1 _ (by linarith)

/-- Estimates in the ring. -/
private theorem ringCoord_bounds {c η : ℝ} (hc : 3 < c) (hη : η = 1 ∨ η = -1) {q : ℂ × ℂ}
    (hq : q ∈ ring 3) : |(ringCoord c η q).2.2| < 7 / 10 ∧ (ringCoord c η q).2.1 ≠ 0 ∧
      Real.log ‖(ringCoord c η q).2.1‖ = 2 * Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10) -
        (ringCoord c η q).2.2 ∧ |Real.log ‖(ringCoord c η q).2.1‖| < Real.pi := by
  have h1 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have h2 : q.2.im ^ 2 ≤ ‖q.2‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h3 : ∀ ε : ℝ, ε * ε = 1 → |Real.arctan ((q.2.im + ε * Real.log ‖q.1‖) / 10)| < 1 / 2 :=
    fun ε hε => by
      have h4 : |(q.2.im + ε * Real.log ‖q.1‖) / 10| < 1 / 2 := by
        refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
        nlinarith [hq.2, sq_nonneg (q.2.im - ε * Real.log ‖q.1‖)]
      exact (abs_arctan_le _).trans_lt h4
  have h4 := h3 η h1
  have h5 := h3 (-η) (by linarith)
  rw [neg_mul, ← sub_eq_add_neg] at h5
  have h6 : |(ringCoord c η q).2.2| < 7 / 10 := by
    have h7 : 2 / c < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h8 : 0 < 2 / c := div_pos two_pos (by linarith)
    show |2 / c * _| < _
    rw [abs_mul, abs_of_pos h8]
    nlinarith [abs_nonneg (Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10))]
  have h7 := log_norm_exp_smul hq.1 (2 * Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10) -
      2 / c * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10))
  refine ⟨h6, smul_ne_zero (Real.exp_pos _).ne' hq.1, h7, ?_⟩
  refine (congrArg abs h7).trans_lt ((abs_sub _ _).trans_lt ?_)
  rw [abs_mul, abs_two]
  have h8 : |2 / c * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10)| < 7 / 10 := h6
  linarith [Real.pi_gt_three]

section Ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → N} {B E : N → ℂ}

/-- **The ring around the crossing** of two sheets. -/
theorem IsSheetPair.exists_ring [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [CompactSpace S] (h : IsSheetPair ρ g J B E) {b : N → ℂ}
    (hb : IsCircleMap b) (hg : IsCrossing g fun s => b (J (s, 0)))
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ κ : ℂ × ℂ → ℝ × N, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ (ring 3) ∧
      InjOn κ (ring 3) ∧
      (∀ q ∈ ring 3, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q
          ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
            ∑ k, A i k • InstantonFloer.cylinderFrame f k (κ q)) ∧
      (∃ r : ℂ × ℂ → ℂ, ContinuousOn r (ring 3) ∧ ∀ q ∈ ring 3, b (κ q).2 = r q ^ 2 * q.1) ∧
      (∀ q ∈ ring 3, (κ q).1 = 1 / 2 + q.2.re / 10 ∧
        E (κ q).2 = (1 + (q.2.im + η * Real.log ‖q.1‖) / 10 * Complex.I) /
          (1 - (q.2.im + η * Real.log ‖q.1‖) / 10 * Complex.I) ∧
        B (κ q).2 = (1 + (q.2.im - η * Real.log ‖q.1‖) / 10 * Complex.I) /
          (1 - (q.2.im - η * Real.log ‖q.1‖) / 10 * Complex.I)) ∧
      ∀ p : ℝ × N, pairBump (p.1 - 1 / 2) (E p.2) (B p.2) ≠ 0 →
        p ∈ κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2} := by
  obtain ⟨c, hc, hcq⟩ := exists_quickAngle_eq_mul
  have hc0 : c ≠ 0 := by linarith [hc.1]
  obtain ⟨a, r₀, ha, hai, had, hr₀, hau⟩ := hg.exists_annulus
    (hb.contMDiff.continuous.comp (h.contMDiff.continuous.comp (by fun_prop)))
    fun s => hb.norm_eq_one _
  let G : ℝ × ℂ × ℝ → ℝ × N := fun p => (p.1, J (a p.2.1, p.2.2))
  have hG : ∀ q ∈ ring 3, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞
      (fun q => G (ringCoord c η q)) q := fun q hq => by
    obtain ⟨h1, h2, -, h3⟩ := ringCoord_bounds hc.1 hη hq
    have h4 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) (𝓘(ℝ).prod (𝓡 3)) ∞ G
        (ringCoord c η q) := IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)
      ((IsLocalDiffeomorphAt.prodMap (had _ h3 h2).1
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)).comp _ _
          (h.isLocalDiffeomorphAt _ (abs_lt.1 (h1.trans (by linarith [h.one_lt])))))
    exact (isLocalDiffeomorphAt_ringCoord hc0 hη hq.1).comp _ _ h4
  -- the orientation
  obtain ⟨δ, hδ, hδδ, hδn, ⟨r₁, hr₁, hδr⟩, hA⟩ : ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ u, δ (δ u) = u) ∧
      (∀ u, ‖δ u‖ = ‖u‖) ∧ IsSquareTimes {u | u ≠ 0} (fun u => u) δ ∧
      ∀ q ∈ ring 3, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) (fun q => G (ringCoord c η (δ q.1, q.2))) q
          ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
            ∑ k, A i k • InstantonFloer.cylinderFrame f k (G (ringCoord c η (δ q.1, q.2))) := by
    have hv : LinearIndependent ℝ
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) := by
      rw [Fintype.linearIndependent_iff]
      intro w hw i
      have h1 := congrArg (fun p : ℂ × ℂ => (p.1.re, p.1.im, p.2.re, p.2.im)) hw
      simp only [Fin.sum_univ_four] at h1
      fin_cases i <;> simp_all
    obtain ⟨s, hs | hs, hA⟩ := exists_sign_det_mfderiv
      (InstantonFloer.isLocalFrameOn_cylinderFrame hf) hv (isOpen_ring 3) (isPreconnected_ring 3) hG
    · refine ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl,
        ⟨fun _ => 1, continuousOn_const, fun u _ => ⟨one_ne_zero, by simp⟩⟩, fun q hq => ?_⟩
      obtain ⟨A, h1, h2⟩ := hA q hq
      exact ⟨A, by rwa [hs, one_mul] at h1, h2⟩
    · refine ⟨conj, Complex.conjCLE.contDiff, Complex.conj_conj, Complex.norm_conj,
        ⟨fun u => ‖u‖ / u, (Complex.continuous_ofReal.comp continuous_norm).continuousOn.div
          continuousOn_id fun u hu => hu, fun u hu => ⟨div_ne_zero (Complex.ofReal_ne_zero.2
            (norm_ne_zero_iff.2 hu)) hu, ?_⟩⟩, fun q hq => ?_⟩
      · rw [div_pow, sq u, div_mul_eq_mul_div, mul_div_mul_right _ _ hu, eq_div_iff hu,
          Complex.conj_mul']
      · have hq' : (conj q.1, q.2) ∈ ring 3 :=
          ⟨(map_ne_zero _).2 hq.1, by rw [Complex.norm_conj]; exact hq.2⟩
        obtain ⟨A, h1, h2⟩ := hA _ hq'
        let R : ℂ × ℂ →L[ℝ] ℂ × ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (.id ℝ ℂ)
        refine ⟨.of fun i k => ![1, -1, 1, 1] i * A i k, ?_, fun i => ?_⟩
        · rw [Matrix.det_mul_column]
          simpa [Fin.prod_univ_four, hs] using h1
        · have h3 := ((((hG _ hq').mdifferentiableAt (by simp)).hasMFDerivAt.comp q
            R.hasMFDerivAt).mfderiv)
          have h4 : ∀ i, R ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
              (![1, -1, 1, 1] : Fin 4 → ℝ) i •
                (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i := fun i => by
            fin_cases i <;> simp [R]
          let L := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) (fun q => G (ringCoord c η q))
            (conj q.1, q.2)
          exact (DFunLike.congr_fun h3 _).trans ((congrArg L (h4 i)).trans ((map_smul L _ _).trans
            ((congrArg _ (h2 i)).trans (Finset.smul_sum.trans
              (Finset.sum_congr rfl fun k _ => smul_smul _ _ _)))))
  have hδ0 : ∀ u, u ≠ 0 → δ u ≠ 0 := fun u hu => norm_ne_zero_iff.1 (by
    rw [hδn]
    exact norm_ne_zero_iff.2 hu)
  have hR : ∀ q ∈ ring 3, (δ q.1, q.2) ∈ ring 3 := fun q hq => ⟨hδ0 _ hq.1, by
    show Real.log ‖δ q.1‖ ^ 2 + _ < _
    rw [hδn]
    exact hq.2⟩
  have hRs : ContDiff ℝ ∞ fun q : ℂ × ℂ => (δ q.1, q.2) :=
    (hδ.comp contDiff_fst).prodMk contDiff_snd
  let P : ℂ × ℂ → ℝ × ℂ × ℝ := fun q => ringCoord c η (δ q.1, q.2)
  have hP : ∀ q ∈ ring 3, |(P q).2.2| < 7 / 10 ∧ (P q).2.1 ≠ 0 ∧ Real.log ‖(P q).2.1‖ =
      2 * Real.arctan ((q.2.im - η * Real.log ‖q.1‖) / 10) - (P q).2.2 ∧
        |Real.log ‖(P q).2.1‖| < Real.pi := fun q hq => by
    have h1 := ringCoord_bounds hc.1 hη (hR q hq)
    rwa [hδn] at h1
  have hPI : ∀ {q}, q ∈ ring 3 → (P q).2.2 ∈ Ioo (-ρ) ρ := fun hq =>
    abs_lt.1 ((hP _ hq).1.trans (by linarith [h.one_lt]))
  have hPi : ∀ q ∈ ring 3, ringCoordInv c η (P q) = (δ q.1, q.2) := fun q hq =>
    ringCoordInv_ringCoord hc0 hη (q := (δ q.1, q.2)) (hδ0 _ hq.1)
  refine ⟨fun q => G (P q), fun q hq => ?_, fun q hq q' hq' hqq => ?_, hA, ?_, fun q hq => ?_,
    fun p hp => ?_⟩
  · exact ((hG _ (hR q hq)).contMDiffAt.comp q hRs.contMDiff.contMDiffAt).contMDiffWithinAt
  · have h1 := h.injOn ⟨mem_univ _, hPI hq⟩ ⟨mem_univ _, hPI hq'⟩ (congrArg Prod.snd hqq)
    have h2 := hai ⟨(hP q hq).2.2.2, (hP q hq).2.1⟩ ⟨(hP q' hq').2.2.2, (hP q' hq').2.1⟩
      (congrArg Prod.fst h1)
    have h3 : (P q).1 = (P q').1 := (Prod.ext_iff.1 hqq).1
    have h4 : (P q).2.2 = (P q').2.2 := (Prod.ext_iff.1 h1).2
    have h5 : (δ q.1, q.2) = (δ q'.1, q'.2) := by
      rw [← hPi q hq, ← hPi q' hq', show P q = P q' from Prod.ext h3 (Prod.ext h2 h4)]
    have h6 := congrArg (fun p => δ p.1) h5
    exact Prod.ext (by simpa only [hδδ] using h6) (Prod.ext_iff.1 h5).2
  · have hPc : ContinuousOn P (ring 3) := fun q hq =>
      ((isLocalDiffeomorphAt_ringCoord hc0 hη (hR q hq).1).contMDiffAt.continuousAt.comp
        (f := fun q : ℂ × ℂ => (δ q.1, q.2)) hRs.continuous.continuousAt).continuousWithinAt
    have h1 : IsSquareTimes (ring 3) (fun q => q.1) fun q => δ q.1 :=
      ⟨fun q => r₁ q.1, hr₁.comp continuous_fst.continuousOn fun q hq => hq.1,
        fun q hq => hδr q.1 hq.1⟩
    have h2 : IsSquareTimes (ring 3) (fun q => δ q.1) fun q => (P q).2.1 :=
      .of_slitPlane (hδ.continuous.comp continuous_fst).continuousOn hPc.snd.fst fun q hq => by
        show _ • δ q.1 / δ q.1 ∈ _
        rw [Complex.real_smul, mul_div_cancel_right₀ _ (hδ0 _ hq.1), Complex.ofReal_mem_slitPlane]
        exact Real.exp_pos _
    have hb0 : ∀ y, b y ≠ 0 := fun y => norm_pos_iff.1 (by rw [hb.norm_eq_one]; exact one_pos)
    have h3 : IsSquareTimes (ring 3) (fun q => (P q).2.1) fun q => b (J (a (P q).2.1, 0)) :=
      ⟨fun q => r₀ (P q).2.1, hr₀.comp hPc.snd.fst fun q hq => ⟨(hP q hq).2.2.2, (hP q hq).2.1⟩,
        fun q hq => ⟨fun (h0 : r₀ (P q).2.1 = 0) => hb0 (J (a (P q).2.1, 0)) (by
          rw [(had _ (hP q hq).2.2.2 (hP q hq).2.1).2.2, h0, sq, zero_mul, zero_mul]),
            (had _ (hP q hq).2.2.2 (hP q hq).2.1).2.2⟩⟩
    have h4 : IsSquareTimes (ring 3) (fun q => b (J (a (P q).2.1, 0)))
        fun q => b (J (a (P q).2.1, (P q).2.2)) := by
      have h5 := IsSquareTimes.of_homotopy (U := ring 3)
        (K := fun p => b (J (a (P p.2).2.1, p.1 * (P p.2).2.2))) ?_ fun t _ q _ => hb0 _
      · simpa only [zero_mul, one_mul] using h5
      · have h6 : ContinuousOn (fun p : ℝ × ℂ × ℂ => P p.2) (Icc 0 1 ×ˢ ring 3) :=
          hPc.comp continuous_snd.continuousOn fun p hp => hp.2
        refine (hb.contMDiff.continuous.comp h.contMDiff.continuous).comp_continuousOn
          ((ha.continuousOn.comp h6.snd.fst fun p hp => ⟨(hP _ hp.2).2.2.2, (hP _ hp.2).2.1⟩).prodMk
            (continuous_fst.continuousOn.mul h6.snd.snd))
    obtain ⟨r, hr, hrb⟩ := ((h1.trans h2).trans h3).trans h4
    exact ⟨r, hr, fun q hq => (hrb q hq).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP q hq
    refine ⟨rfl, (h.left_apply _ (hPI hq)).trans ?_, (h.right_apply _ (hPI hq)).trans ?_⟩
    · have h5 : quickAngle (P q).2.2 = 2 * Real.arctan ((q.2.im + η * Real.log ‖q.1‖) / 10) := by
        rw [hcq _ h1.le]
        show c * (2 / c * Real.arctan ((q.2.im + η * Real.log ‖δ q.1‖) / 10)) = _
        rw [hδn]
        field_simp
      rw [h5, exp_two_mul_arctan]
      push_cast
      rfl
    · rw [(had _ h4 h2).2.1, neg_mul, neg_neg, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        h3, sub_add_cancel, exp_two_mul_arctan]
      push_cast
      rfl
  · unfold pairBump at hp
    split_ifs at hp with hre
    swap
    · exact (hp rfl).elim
    have h1 := not_le.1 (mt Real.smoothTransition.zero_iff_nonpos.2 hp)
    obtain h2 | ⟨s, t, ht, hst⟩ := h.left_eq p.2
    · rw [h2] at hre
      norm_num at hre
    have htρ : t ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1, h.one_lt], by linarith [ht.2, h.one_lt]⟩
    have hE := h.left_apply s htρ
    have hB := h.right_apply s htρ
    rw [hst] at hE hB
    -- the angle of the first map
    have hqπ : |quickAngle t| < Real.pi := by
      have h3 : ∀ t ∈ Ioo (0 : ℝ) 1, |quickAngle t| < Real.pi := fun t ht => by
        rw [abs_of_pos (ht.1.trans (lt_quickAngle ⟨ht.1, ht.2.le⟩))]
        exact quickAngle_lt_pi ht
      rcases lt_trichotomy t 0 with h4 | rfl | h4
      · rw [← abs_neg, ← quickAngle_neg]
        exact h3 _ ⟨by linarith, by linarith [ht.1]⟩
      · rw [hcq 0 (by norm_num), mul_zero, abs_zero]
        exact Real.pi_pos
      · exact h3 t ⟨h4, ht.2⟩
    have hq2 : |quickAngle t| < Real.pi / 2 := by
      by_contra h0
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h0) (by linarith [Real.pi_pos])
      rw [Real.cos_abs, ← Complex.exp_ofReal_mul_I_re, ← hE] at this
      linarith [hre.1]
    have ht7 : |t| ≤ 7 / 10 := by
      by_contra h0
      have h3 := monotone_of_deriv_nonneg (contDiff_quickAngle.differentiable (by simp))
        deriv_quickAngle_nonneg (not_le.1 h0).le
      rw [hcq _ (by norm_num)] at h3
      have h4 : quickAngle |t| ≤ |quickAngle t| := by
        rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · exact le_abs_self _
        · rw [quickAngle_neg]
          exact neg_le_abs _
      linarith [hc.1, Real.pi_lt_d2]
    have hqt := hcq t ht7
    -- the angle of the second map
    set β := Complex.arg (B p.2)
    have hβ : |β| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre.2)
    have hBβ : B p.2 = Complex.exp (β * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (B p.2)
      rwa [h.right.norm_eq_one, Complex.ofReal_one, one_mul, eq_comm] at this
    have hgs : g s = -Complex.exp ((β - t : ℝ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hBβ, hB, neg_div, neg_neg,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    have hβt : |β - t| < Real.pi := by
      have := abs_sub β t
      linarith [Real.pi_gt_three]
    have hlog : ∀ x : ℝ, |x| < Real.pi → Complex.log (Complex.exp (x * Complex.I)) =
        x * Complex.I := fun x hx => by
      obtain ⟨h3, h4⟩ := abs_lt.1 hx
      exact Complex.log_exp (by simpa using h3) (by simpa using h4.le)
    have hg1 : g s ≠ 1 := fun h0 => by
      have h3 := hlog _ hβt
      rw [hgs, neg_eq_iff_eq_neg] at h0
      rw [h0, Complex.log_neg_one] at h3
      have h4 : Real.pi = β - t := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
      linarith [le_abs_self (β - t)]
    obtain ⟨u, hu, rfl⟩ := hau.ge hg1
    have hφ : Real.log ‖u‖ = β - t := by
      have h3 := hlog _ hu.1
      rw [← neg_inj.1 ((had u hu.1 hu.2).2.1.symm.trans hgs).symm, hlog _ hβt] at h3
      exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero h3).symm
    have hβφ : (Real.log ‖u‖ + t) / 2 = β / 2 := by rw [hφ, sub_add_cancel]
    have h3 := ringCoord_ringCoordInv hc0 hη (p := (p.1, u, t)) hu.2
      (by
        rw [← hqt]
        obtain ⟨h4, h5⟩ := abs_lt.1 hqπ
        exact ⟨by linarith, by linarith⟩)
      (by
        rw [hβφ]
        obtain ⟨h4, h5⟩ := abs_lt.1 hβ
        exact ⟨by linarith, by linarith⟩)
    refine ⟨(δ (ringCoordInv c η (p.1, u, t)).1, (ringCoordInv c η (p.1, u, t)).2), ⟨?_, ?_⟩, ?_⟩
    · exact hδ0 _ (smul_ne_zero (Real.exp_pos _).ne' hu.2)
    · have h4 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
      rw [hE, hBβ, tanSq_exp hqπ, tanSq_exp (hβ.trans (by linarith [Real.pi_pos]))] at h1
      simp only [hδn, ringCoordInv, log_norm_exp_smul hu.2, Complex.sq_norm, Complex.normSq_mk, hβφ,
        ← hqt]
      linear_combination h1.le + 25 * (Real.tan (quickAngle t / 2) - Real.tan (β / 2)) ^ 2 * h4
    · show G (ringCoord c η (δ (δ _), _)) = p
      rw [hδδ, h3]
      exact Prod.ext rfl hst

end Ring

end FurtherProofs.PropertyP
