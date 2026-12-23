/-
The ends of the four-manifold which arises when two strands are cut along discs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareRing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitEnd

/-!
# The edges of the slits

The ring is cut along discs across two strands, the set where the function `F.slit` is positive or
zero.  In the covering the edges of these discs are two tori, and `F.slit` is the coordinate in the
plane normal to them.

## Main definitions

* `FurtherProofs.PropertyP.edgePoint`: coordinates around the edge of one disc, in the ring.
* `FurtherProofs.PropertyP.edgeMatrix`: the coordinate fields in the frame of the ring.

## Main results

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_isZeroTube`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The tori in coordinates

The coordinates `p.1` of a point `p` are those of the torus: the second one turns the first
coordinate of the ring, and the first one turns the value of the function.  The coordinate in the
plane normal to the torus is `p.2`. -/

section Coordinates

variable (a : ℝ → ℂ) (ε r : ℝ) (m : ℕ) (p : (Fin 2 → ℝ) × ℂ)

/-- The root of the first coordinate. -/
def edgeAngle : ℂ := exp (ε * p.2.im / 2 + 2 * Real.pi * p.1 1 * I)

/-- The root of the other label. -/
def edgeRoot : ℂ :=
  √(r - p.2.re) * exp (m * (ε * p.2.im) / 2 + 2 * Real.pi * (ε * p.1 0 + m * p.1 1) * I)

/-- The value of the function whose zeros are the strands. -/
def edgeValue : ℂ := (r - p.2.re) * exp (4 * Real.pi * (ε * p.1 0) * I)

/-- The second coordinate of the ring, divided by its value `b` on the strand.  It is a square root
with positive real part. -/
def edgeQuotient : ℂ := exp (log ((edgeValue ε r p - a (ε * p.2.im)) / -a 0) / 2)

variable {a ε r m p}

theorem edgeAngle_sq : edgeAngle ε p ^ 2 = exp (ε * p.2.im + 4 * Real.pi * p.1 1 * I) := by
  rw [edgeAngle, ← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem edgeRoot_sq (hp : p.2.re ≤ r) :
    edgeRoot ε r m p ^ 2 = (edgeAngle ε p ^ 2) ^ m * edgeValue ε r p := by
  have h1 : ((√(r - p.2.re) : ℝ) : ℂ) ^ 2 = r - p.2.re := by
    rw [← ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hp), ofReal_sub]
  rw [edgeRoot, mul_pow, h1, edgeAngle_sq, edgeValue, ← exp_nat_mul, ← exp_nat_mul,
    mul_left_comm (exp (m * _)), ← exp_add]
  congr 2
  push_cast
  ring

theorem norm_edgeValue (hp : p.2.re ≤ r) : ‖edgeValue ε r p‖ = r - p.2.re := by
  have h1 : (4 * Real.pi * (ε * p.1 0) * I : ℂ) = (4 * Real.pi * (ε * p.1 0) : ℝ) * I := by
    push_cast
    rfl
  rw [edgeValue, norm_mul, h1, norm_exp_ofReal_mul_I, mul_one, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 hp)]

/-- Coordinates around the edge of the disc across the strand through `(1, b)`. -/
def edgePoint (a : ℝ → ℂ) (ε r : ℝ) (b : ℂ) (p : (Fin 2 → ℝ) × ℂ) : ℂ × ℂ :=
  (edgeAngle ε p ^ 2, b * edgeQuotient a ε r p)

theorem contDiff_edgeAngle (ε : ℝ) : ContDiff ℝ ∞ (edgeAngle ε) := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ => ((p.2.im : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ => ((p.1 1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 1).comp contDiff_fst)
  exact (((contDiff_const.mul h1).div_const 2).add
    ((contDiff_const.mul h2).mul contDiff_const)).cexp

theorem contDiff_edgeValue (ε r : ℝ) : ContDiff ℝ ∞ (edgeValue ε r) := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ => ((p.2.re : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ => ((p.1 0 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)
  exact (contDiff_const.sub h1).mul
    ((contDiff_const.mul (contDiff_const.mul h2)).mul contDiff_const).cexp

/-- The two square roots of `F - a` are smooth functions. -/
theorem contDiffAt_edgeQuotient (ha : ContDiff ℝ ∞ a)
    (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) :
    ContDiffAt ℝ ∞ (edgeQuotient a ε r) p := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ =>
      (edgeValue ε r p - a (ε * p.2.im)) / -a 0 :=
    ((contDiff_edgeValue ε r).sub (ha.comp (contDiff_const.mul (imCLM.contDiff.comp
      contDiff_snd)))).div_const _
  exact ((((contDiffAt_log hp).restrict_scalars ℝ).comp p h1.contDiffAt).div_const 2).cexp

/-- The matrix of the coordinate fields of the tube in the frame of the ring. -/
def edgeMatrix (a : ℝ → ℂ) (ε r : ℝ) (b : ℂ) (p : (Fin 2 → ℝ) × ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ringDual j (fderiv ℝ (edgePoint a ε r b) p (torusBasis i))

theorem edgePoint_sq {b : ℂ} (hb : b ^ 2 = -a 0) (hb0 : b ≠ 0)
    (hp : edgeValue ε r p ≠ a (ε * p.2.im)) :
    (edgePoint a ε r b p).2 ^ 2 = edgeValue ε r p - a (ε * p.2.im) := by
  have h0 : -a 0 ≠ 0 := hb ▸ pow_ne_zero 2 hb0
  rw [edgePoint, mul_pow, hb, edgeQuotient, ← exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, exp_log (div_ne_zero (sub_ne_zero.2 hp) h0),
    mul_div_cancel₀ _ h0]

private theorem det_of_rows (κ q s : ℂ) (ε ρ : ℝ) : (!![0, 0, -κ.re, -κ.im;
    ε * q.re, ε * q.im, s.re, s.im; 0, 0, -(4 * Real.pi * (ε * ρ) * κ.im),
      4 * Real.pi * (ε * ρ) * κ.re; -(4 * Real.pi * q.im), 4 * Real.pi * q.re, 0, 0] :
        Matrix (Fin 4) (Fin 4) ℝ).det =
      16 * Real.pi ^ 2 * (ε ^ 2 * ρ) * (q.re ^ 2 + q.im ^ 2) * (κ.re ^ 2 + κ.im ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem exists_edgeMatrix_eq (ha : ContDiff ℝ ∞ a) {b : ℂ} (hb : b ^ 2 = -a 0) (hb0 : b ≠ 0)
    (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) :
    ∃ κ s : ℂ, κ ≠ 0 ∧ edgeMatrix a ε r b p = !![0, 0, -κ.re, -κ.im;
      ε * (edgeAngle ε p ^ 2).re, ε * (edgeAngle ε p ^ 2).im, s.re, s.im;
      0, 0, -(4 * Real.pi * (ε * (r - p.2.re)) * κ.im), 4 * Real.pi * (ε * (r - p.2.re)) * κ.re;
      -(4 * Real.pi * (edgeAngle ε p ^ 2).im), 4 * Real.pi * (edgeAngle ε p ^ 2).re, 0, 0] := by
  -- the first coordinate
  let L₁ : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ := ofRealCLM.comp (ε • imCLM.comp (.snd ℝ (Fin 2 → ℝ) ℂ)) +
    ((4 * Real.pi * I : ℂ) • ofRealCLM.comp
      ((ContinuousLinearMap.proj 1).comp (.fst ℝ (Fin 2 → ℝ) ℂ)))
  have hL₁ : ∀ v, L₁ v = ε * v.2.im + 4 * Real.pi * v.1 1 * I := fun v => by
    simp [L₁]
    ring
  have h1 : HasFDerivAt (fun p => edgeAngle ε p ^ 2) (edgeAngle ε p ^ 2 • L₁) p := by
    refine ((L₁.hasFDerivAt (x := p)).cexp.congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_fderiv ?_
    · simp only [edgeAngle_sq, hL₁]
    · rw [edgeAngle_sq, hL₁]
  -- the value of the function
  let L₂ : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ := (4 * Real.pi * I : ℂ) • ofRealCLM.comp
    (ε • (ContinuousLinearMap.proj 0).comp (.fst ℝ (Fin 2 → ℝ) ℂ))
  have hL₂ : ∀ v, L₂ v = 4 * Real.pi * (ε * v.1 0) * I := fun v => by
    simp [L₂]
    ring
  let L₃ : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ := ofRealCLM.comp (reCLM.comp (.snd ℝ (Fin 2 → ℝ) ℂ))
  set e : ℂ := exp (4 * Real.pi * (ε * p.1 0) * I)
  have h2 : HasFDerivAt (edgeValue ε r) ((r - p.2.re : ℂ) • e • L₂ - e • L₃) p := by
    refine (((hasFDerivAt_const (r : ℂ) p).sub (L₃.hasFDerivAt (x := p))).mul
      (L₂.hasFDerivAt (x := p)).cexp |>.congr_of_eventuallyEq
        (.of_forall fun v => ?_)).congr_fderiv ?_
    · simp only [edgeValue, hL₂]
      rfl
    · rw [hL₂]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [e, L₃]
      ring
  -- the second coordinate
  have h0 : -a 0 ≠ 0 := hb ▸ pow_ne_zero 2 hb0
  have h3 : ∀ {p}, (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane →
      edgeValue ε r p ≠ a (ε * p.2.im) := fun h h' => by
    rw [h', sub_self, zero_div] at h
    exact zero_notMem_slitPlane h
  set f : (Fin 2 → ℝ) × ℂ → ℂ := fun p => (edgePoint a ε r b p).2
  have hf0 : f p ≠ 0 := mul_ne_zero hb0 (exp_ne_zero _)
  have hf : HasFDerivAt f (fderiv ℝ f p) p :=
    ((contDiffAt_const.mul (contDiffAt_edgeQuotient ha hp)).differentiableAt (by simp)).hasFDerivAt
  let L₄ : (Fin 2 → ℝ) × ℂ →L[ℝ] ℝ := ε • imCLM.comp (.snd ℝ (Fin 2 → ℝ) ℂ)
  have h4 : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℂ => edgeValue ε r p - a (ε * p.2.im))
      ((r - p.2.re : ℂ) • e • L₂ - e • L₃ - (fderiv ℝ a (ε * p.2.im)).comp L₄) p :=
    h2.sub ((ha.differentiable (by simp) _).hasFDerivAt.comp p (L₄.hasFDerivAt (x := p)))
  have h5 : ∀ v : (Fin 2 → ℝ) × ℂ, v.2.im = 0 → 2 * f p * fderiv ℝ f p v =
      (r - p.2.re) * e * L₂ v - e * v.2.re := fun v hv => by
    have h6 : HasFDerivAt (fun p => f p ^ 2) _ p := hf.pow 2
    have h7 : (fun p => f p ^ 2) =ᶠ[𝓝 p] fun p => edgeValue ε r p - a (ε * p.2.im) := by
      have h8 : ContinuousAt (fun p : (Fin 2 → ℝ) × ℂ =>
        (edgeValue ε r p - a (ε * p.2.im)) / -a 0) p := h4.continuousAt.div_const _
      filter_upwards [h8.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hp)] with p' hp'
      exact edgePoint_sq hb hb0 (h3 hp')
    have h8 := congrArg (fun L : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ => L v)
      (h6.unique (h4.congr_of_eventuallyEq h7))
    simp [L₃, L₄, hv] at h8
    linear_combination h8
  have h6 : ∀ v, fderiv ℝ (edgePoint a ε r b) p v = (edgeAngle ε p ^ 2 * L₁ v, fderiv ℝ f p v) :=
    fun v => congrArg (fun L : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ × ℂ => L v) (h1.prodMk hf).fderiv
  have h7 : fderiv ℝ f p (torusBasis 0) = -(e / (2 * f p)) := by
    have h := h5 (torusBasis 0) (by simp [torusBasis])
    rw [hL₂] at h
    rw [← neg_div, eq_div_iff (mul_ne_zero two_ne_zero hf0), mul_comm, h]
    simp [torusBasis]
  have h8 : fderiv ℝ f p (torusBasis 2) =
      (4 * Real.pi * (ε * (r - p.2.re)) : ℝ) * I * (e / (2 * f p)) := by
    have h := h5 (torusBasis 2) (by simp [torusBasis])
    rw [hL₂] at h
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero two_ne_zero hf0), mul_comm, h]
    simp [torusBasis]
    ring
  have h10 : fderiv ℝ f p (torusBasis 3) = 0 := by
    have h := h5 (torusBasis 3) (by simp [torusBasis])
    rw [hL₂] at h
    exact (mul_eq_zero.1 (h.trans (by simp [torusBasis]))).resolve_left
      (mul_ne_zero two_ne_zero hf0)
  refine ⟨e / (2 * f p), fderiv ℝ f p (torusBasis 1),
    div_ne_zero (exp_ne_zero _) (mul_ne_zero two_ne_zero hf0), ?_⟩
  have hd : ∀ (c : ℂ × ℂ) j, ringDual j c = ![c.1.re, c.1.im, c.2.re, c.2.im] j := fun c j => by
    fin_cases j <;> rfl
  have h9 : ∀ c : ℝ, ((c : ℂ) * I * (e / (2 * f p))).re = -(c * (e / (2 * f p)).im) ∧
      ((c : ℂ) * I * (e / (2 * f p))).im = c * (e / (2 * f p)).re := fun c => by
    constructor <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring
  ext i j
  rw [edgeMatrix, Matrix.of_apply, h6, hd]
  fin_cases i
  · have h : L₁ (torusBasis 0) = 0 := by simp [hL₁, torusBasis]
    simp only [Fin.zero_eta, h, h7, mul_zero]
    fin_cases j <;> simp
  · have h : L₁ (torusBasis 1) = ε := by simp [hL₁, torusBasis]
    simp only [Fin.mk_one, h]
    fin_cases j <;> simp [mul_comm]
  · have h : L₁ (torusBasis 2) = 0 := by simp [hL₁, torusBasis]
    simp only [Fin.reduceFinMk, h, h8, mul_zero, h9]
    fin_cases j <;> simp
  · have h : L₁ (torusBasis 3) = (4 * Real.pi : ℝ) * I := by simp [hL₁, torusBasis]
    simp only [Fin.reduceFinMk, h, h10]
    fin_cases j <;> simp [mul_comm]

theorem det_edgeMatrix_pos (ha : ContDiff ℝ ∞ a) {b : ℂ} (hb : b ^ 2 = -a 0) (hb0 : b ≠ 0)
    (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) (hε : ε = 1 ∨ ε = -1)
    (hr : p.2.re < r) : 0 < (edgeMatrix a ε r b p).det := by
  obtain ⟨κ, s, hκ, h1⟩ := exists_edgeMatrix_eq ha hb hb0 hp
  have h2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h3 := normSq_pos.2 hκ
  have h4 := normSq_pos.2 (pow_ne_zero 2 (exp_ne_zero _ : edgeAngle ε p ≠ 0))
  rw [normSq_apply, ← sq, ← sq] at h3 h4
  rw [h1, det_of_rows, h2, one_mul]
  exact mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.2 hr)) h4) h3

theorem contDiffAt_edgePoint (ha : ContDiff ℝ ∞ a) (b : ℂ)
    (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) :
    ContDiffAt ℝ ∞ (edgePoint a ε r b) p :=
  ((contDiff_edgeAngle ε).pow 2).contDiffAt.prodMk
    (contDiffAt_const.mul (contDiffAt_edgeQuotient ha hp))

theorem contDiffAt_edgeMatrix (ha : ContDiff ℝ ∞ a) (b : ℂ)
    (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => edgeMatrix a ε r b p i j) p :=
  (ringDual j).contDiff.contDiffAt.comp p
    (((contDiffAt_edgePoint ha b hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

private theorem exp_pi_mul_int (n : ℤ) : exp (Real.pi * n * I) = (-1) ^ n := by
  rw [← exp_pi_mul_I, ← exp_int_mul]
  congr 1
  ring

/-- Translations of the torus turn the first coordinate of the ring. -/
theorem edge_eq (hε : ε = 1 ∨ ε = -1) (b : ℂ) {u v : Fin 2 → ℝ} {n : ℤ} {s : ℝ}
    (h₀ : 2 * v 0 = 2 * u 0 + n) (h₁ : 2 * v 1 = 2 * u 1 + s) (z : ℂ) :
    edgePoint a ε r b (v, z) = (exp (2 * Real.pi * s * I) * (edgePoint a ε r b (u, z)).1,
        (edgePoint a ε r b (u, z)).2) ∧
      edgeRoot ε r m (v, z) =
        (-1) ^ n * exp (Real.pi * (m * s) * I) * edgeRoot ε r m (u, z) ∧
      edgeAngle ε (v, z) = exp (Real.pi * s * I) * edgeAngle ε (u, z) := by
  have hv₀ : (v 0 : ℂ) = u 0 + n / 2 := by
    rw [show v 0 = u 0 + n / 2 by linarith]
    push_cast
    rfl
  have hv₁ : (v 1 : ℂ) = u 1 + s / 2 := by
    rw [show v 1 = u 1 + s / 2 by linarith]
    push_cast
    rfl
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, ε = k ∧ (k = 1 ∨ k = -1) := by
    rcases hε with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  have h1 : edgeAngle ε (v, z) = exp (Real.pi * s * I) * edgeAngle ε (u, z) := by
    rw [edgeAngle, edgeAngle, ← exp_add, hv₁]
    congr 1
    ring
  have h2 : edgeValue ε r (v, z) = edgeValue ε r (u, z) := by
    rw [edgeValue, edgeValue]
    refine congrArg _ (exp_eq_exp_iff_exists_int.2 ⟨k * n, ?_⟩)
    rw [hv₀, hk]
    push_cast
    ring
  refine ⟨?_, ?_, h1⟩
  · rw [edgePoint, edgePoint, h1, mul_pow, ← exp_nat_mul, edgeQuotient, edgeQuotient, h2]
    congr 3
    push_cast
    ring
  · have h3 : ((-1) ^ n : ℂ) = (-1) ^ (k * n) := by
      rw [zpow_mul]
      rcases hk' with rfl | rfl <;> simp
    rw [edgeRoot, edgeRoot, h3, ← exp_pi_mul_int, ← exp_add, mul_left_comm (exp _), ← exp_add, hv₀,
      hv₁, hk]
    congr 2
    push_cast
    ring

/-- Half periods of the torus. -/
theorem edge_eq_of_two_mul_eq (hε : ε = 1 ∨ ε = -1) (b : ℂ) {u v : Fin 2 → ℝ} {z : ℂ}
    {n : Fin 2 → ℤ} (h : ∀ i, 2 * u i = 2 * v i + n i) :
    edgePoint a ε r b (u, z) = edgePoint a ε r b (v, z) ∧
      edgeRoot ε r m (u, z) = (-1) ^ n 0 * ((-1) ^ n 1) ^ m * edgeRoot ε r m (v, z) ∧
        edgeAngle ε (u, z) = (-1) ^ n 1 * edgeAngle ε (v, z) := by
  obtain ⟨h1, h2, h3⟩ := edge_eq (a := a) (r := r) (m := m) hε b (h 0) (h 1) z
  have h4 : exp (Real.pi * (n 1 : ℝ) * I) = (-1) ^ n 1 := by exact_mod_cast exp_pi_mul_int (n 1)
  have h5 : exp (Real.pi * (m * (n 1 : ℝ)) * I) = ((-1) ^ n 1) ^ m := by
    rw [← h4, ← exp_nat_mul]
    congr 1
    ring
  have h6 : exp (2 * Real.pi * (n 1 : ℝ) * I) = 1 :=
    exp_eq_one_iff.2 ⟨n 1, by push_cast; ring⟩
  rw [h6, one_mul] at h1
  exact ⟨h1, h5 ▸ h2, h4 ▸ h3⟩

/-- Every point with the right absolute values is on the torus. -/
theorem exists_edge_eq (hε : ε = 1 ∨ ε = -1) {A₀ A₁ z : ℂ} (h₁ : ‖A₁‖ ^ 2 = Real.exp (ε * z.im))
    (h₀ : ‖A₀‖ ^ 2 = Real.exp (ε * z.im) ^ m * (r - z.re)) :
    ∃ u : Fin 2 → ℝ, edgeRoot ε r m (u, z) = A₀ ∧ edgeAngle ε (u, z) = A₁ := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : ‖A₁‖ = Real.exp (ε * z.im / 2) := by
    rw [Real.exp_half, ← h₁, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖A₀‖ = √(r - z.re) * Real.exp (m * (ε * z.im) / 2) := by
    rw [Real.exp_half, mul_comm, ← Real.sqrt_mul (Real.exp_pos _).le, Real.exp_nat_mul, ← h₀,
      Real.sqrt_sq (norm_nonneg _)]
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨![ε * ((arg A₀ - m * arg A₁) / (2 * Real.pi)), arg A₁ / (2 * Real.pi)], ?_, ?_⟩
  · refine Eq.trans ?_ (norm_mul_exp_arg_mul_I A₀)
    have h3 : 2 * Real.pi * (ε * (ε * ((arg A₀ - m * arg A₁) / (2 * Real.pi))) +
        m * (arg A₁ / (2 * Real.pi))) = arg A₀ := by
      rw [← mul_assoc ε, hε2, one_mul]
      field_simp
      ring
    rw [h2, edgeRoot, exp_add, ofReal_mul, ofReal_exp, mul_assoc (√_ : ℂ)]
    congr 3
    · push_cast
      rfl
    · exact_mod_cast congrArg (fun x : ℝ => (x * I : ℂ)) h3
  · refine Eq.trans ?_ (norm_mul_exp_arg_mul_I A₁)
    rw [h1, edgeAngle, exp_add, ofReal_exp]
    congr 2
    · push_cast
      rfl
    · have h3 : 2 * Real.pi * (arg A₁ / (2 * Real.pi)) = arg A₁ := mul_div_cancel₀ _ hπ
      exact_mod_cast congrArg (fun x : ℝ => (x * I : ℂ)) h3

private theorem exists_int_of_exp_eq {c : ℂ} {s t : ℝ}
    (h : exp (c + 2 * Real.pi * s * I) = exp (c + 2 * Real.pi * t * I)) : ∃ n : ℤ, s = t + n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero ?_)⟩
  push_cast
  linear_combination hn

/-- The quotient is the square root with positive real part. -/
theorem re_edgeQuotient_pos (hp : (edgeValue ε r p - a (ε * p.2.im)) / -a 0 ∈ slitPlane) :
    0 < (edgeQuotient a ε r p).re := by
  rw [edgeQuotient, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := (arg_le_pi _).lt_of_ne (slitPlane_arg_ne_pi hp)
  have h2 := neg_pi_lt_arg ((edgeValue ε r p - a (ε * p.2.im)) / -a 0)
  rw [← log_im] at h1 h2
  have h3 (w : ℂ) : (w / 2).im = w.im / 2 := by simp
  rw [h3]
  constructor <;> linarith

end Coordinates

namespace RingHole

variable {F F₀ : RingHole} {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

variable (F m) in
/-- The map `ρ` is the lift to the covering of the rotation of the first coordinate of the ring by
the angle `2 π s`. -/
def IsRotation (s : ℝ) (ρ : F.piece m → F.piece m) : Prop :=
  ∀ x, F.base m (ρ x) = (exp (2 * Real.pi * s * I) * (F.base m x).1, (F.base m x).2) ∧
    F.root m 0 (ρ x) = exp (Real.pi * (m * s) * I) * F.root m 0 x ∧
    F.root m 1 (ρ x) = exp (Real.pi * s * I) * F.root m 1 x

/-- **The two tori on the edges of the slits.**  The rotations of the ring translate the second
coordinate of the tori, which is the angle of the first coordinate of the ring. -/
theorem IsHalfBraid.exists_isZeroTube (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R)
    (hr : IsSlitRadius a c₀ R₀ r) {T : F.piece m → F.piece m}
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) :
    ∃ A Ψ, Piece.IsZeroTube (fun g => ![g 0 * g 1 ^ m, g 1]) T (F.slit m r ε R₀ R)
        (F.slitPart m r R₀) δ A Ψ ∧
      (∀ k p, ‖p.2‖ < δ → (F.base m (Ψ k p)).1 =
        ‖(F.base m (Ψ k p)).1‖ * exp (4 * Real.pi * p.1 1 * I)) ∧
      ∀ s ρ, F.IsRotation m s ρ → ∀ k u z, ‖z‖ < δ →
        ρ (Ψ k (u, z)) = Ψ k (fun i => u i + ![0, s / 2] i, z) := by
  obtain ⟨η, hη, hs⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ x ∈ F.slitPart m r R₀,
      F.slit m r ε R₀ R x = ⟨r - ‖F (F.base m x)‖, η * ringLog (F.base m x)⟩ :=
    ⟨-ε, by rcases h.sign_eq with rfl | rfl <;> simp, fun x hx => by
      rw [h.slit_eq hx.2.1.le, neg_mul]⟩
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hη1 : ∀ y, |η * y| = |y| := fun y => by rcases hη with rfl | rfl <;> simp
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b ^ 2 = -a 0 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have ha0 := h.coeff_ne_zero 0
  have hb0 : b ≠ 0 := fun hb0 => ha0 (by simpa [hb0] using hb.symm)
  have ha := h.contDiff_coeff
  have hr0 := hr.pos
  have hr1 := hr.lt
  let S : Set ((Fin 2 → ℝ) × ℂ) := {p | ‖p.2‖ < δ}
  have hS : IsOpen S := isOpen_lt continuous_snd.norm continuous_const
  have hre : ∀ p ∈ S, |p.2.re| < r := fun p hp =>
    (Complex.abs_re_le_norm _).trans_lt (lt_of_lt_of_le hp hδr)
  have him : ∀ p ∈ S, |η * p.2.im| < r := fun p hp => by
    rw [hη1]
    exact (Complex.abs_im_le_norm _).trans_lt (lt_of_lt_of_le hp hδr)
  have hVn : ∀ p ∈ S, ‖edgeValue η r p‖ = r - p.2.re := fun p hp =>
    norm_edgeValue (abs_lt.1 (hre p hp)).2.le
  have hVn' : ∀ p ∈ S, ‖edgeValue η r p‖ < 2 * r := fun p hp => by
    linarith [hVn p hp, (abs_lt.1 (hre p hp)).1]
  have hw : ∀ p ∈ S, (edgeValue η r p - a (η * p.2.im)) / -a 0 ∈ slitPlane := fun p hp => by
    refine ball_one_subset_slitPlane (mem_ball_iff_norm.2 ?_)
    have h1 : (edgeValue η r p - a (η * p.2.im)) / -a 0 - 1 =
        (edgeValue η r p - (a (η * p.2.im) - a 0)) / -a 0 := by
      field_simp
      ring
    rw [h1, norm_div, norm_neg, div_lt_one (norm_pos_iff.2 ha0)]
    have h2 := hr.norm_sub_lt (y := η * p.2.im) (by linarith [him p hp])
    linarith [norm_sub_le (edgeValue η r p) (a (η * p.2.im) - a 0), hVn' p hp]
  have hlog : ∀ p, ringLog (edgePoint a η r b p) = η * p.2.im := fun p => by
    rw [ringLog, edgePoint, edgeAngle_sq, norm_exp, Real.log_exp]
    simp
  have hsq : ∀ p ∈ S, (edgePoint a η r b p).2 ^ 2 = edgeValue η r p - a (η * p.2.im) :=
    fun p hp => edgePoint_sq hb hb0 fun h' => by
      have h1 := hw p hp
      rw [h', sub_self, zero_div] at h1
      exact zero_notMem_slitPlane h1
  have hn : ∀ p ∈ S, ‖(edgePoint a η r b p).2‖ < R₀ := fun p hp => by
    have h1 := congrArg norm (hsq p hp)
    rw [norm_pow] at h1
    have h2 := hr.norm_lt (y := η * p.2.im) (by linarith [him p hp])
    refine lt_of_pow_lt_pow_left₀ 2 h.radius_pos.le ?_
    linarith [norm_sub_le (edgeValue η r p) (a (η * p.2.im)), hVn' p hp]
  -- the tubes
  let σ (k : Bool) : ℂ := bif k then 1 else -1
  have hσ2 (k : Bool) : σ k ^ 2 = 1 := by cases k <;> simp [σ]
  have hσn (k : Bool) (z : ℂ) : ‖σ k * z‖ = ‖z‖ := by cases k <;> simp [σ]
  let g (k : Bool) (p : (Fin 2 → ℝ) × ℂ) : ℂ × ℂ :=
    ((edgePoint a η r b p).1, σ k * (edgePoint a η r b p).2)
  have hg0 (k p) : (g k p).1 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
  have hgl (k p) : ringLog (g k p) = η * p.2.im := hlog p
  have hgn (k) : ∀ p ∈ S, ‖(g k p).2‖ < R₀ := fun p hp => (hσn k _).trans_lt (hn p hp)
  have hgF (k) : ∀ p ∈ S, F (g k p) = edgeValue η r p := fun p hp => by
    rw [h.new_eq (hg0 k p) (by rw [hgl]; linarith [him p hp, h.length_lt])
      ((hgn k p hp).trans h.radius_lt), hgl]
    simp only [g]
    rw [mul_pow, hσ2, one_mul, hsq p hp, sub_add_cancel]
  have hV0 : ∀ p ∈ S, edgeValue η r p ≠ 0 := fun p hp =>
    norm_pos_iff.1 ((hVn p hp).symm ▸ sub_pos.2 (abs_lt.1 (hre p hp)).2)
  have hgU (k) : MapsTo (g k) S F.part := fun p hp => by
    refine ⟨mem_ring.2 ⟨hg0 k p, ?_⟩, (hgF k p hp).trans_ne (hV0 p hp)⟩
    have h1 := h.sq_add_sq_le
    have h2 : |ringLog (g k p)| < c := by rw [hgl]; linarith [him p hp, h.length_lt]
    have h3 : ringLog (g k p) ^ 2 < c ^ 2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
    have h4 := (hgn k p hp).trans h.radius_lt
    show ringLog (g k p) ^ 2 + ‖(g k p).2‖ ^ 2 < 3 ^ 2
    nlinarith [norm_nonneg (g k p).2]
  have h0S : ((0, 0) : (Fin 2 → ℝ) × ℂ) ∈ S := by simpa [S] using hδ
  have : Nonempty ((F.isLabelling m).piece finrank_ring isLocalFrameOn_ringFrame) := by
    obtain ⟨x, -⟩ : g true (0, 0) ∈ range (F.base m) :=
      (F.isLabelling m).range_base.superset (hgU true h0S)
    exact ⟨x⟩
  have hgs (k) : ∀ p ∈ S, ContDiffAt ℝ ∞ (g k) p := fun p hp =>
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffAt.comp p
      (contDiffAt_edgePoint ha b (hw p hp))
  have hΨ (k) : ∃ Ψ : (Fin 2 → ℝ) × ℂ → F.piece m,
      ContMDiffOn 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ Ψ S ∧ ∀ p ∈ S, F.base m (Ψ p) = g k p ∧
        F.root m 0 (Ψ p) = σ k * edgeRoot η r m p ∧ F.root m 1 (Ψ p) = edgeAngle η p := by
    have h1 : ContinuousOn (edgeRoot η r m) S := by
      have h2 : Continuous fun p : (Fin 2 → ℝ) × ℂ => ((√(r - p.2.re) : ℝ) : ℂ) := by fun_prop
      have h3 : Continuous fun p : (Fin 2 → ℝ) × ℂ =>
        exp (m * (η * p.2.im) / 2 + 2 * Real.pi * (η * p.1 0 + m * p.1 1) * I) := by fun_prop
      exact (h2.mul h3).continuousOn
    have h4 : ∀ p ∈ S, (σ k * edgeRoot η r m p) ^ 2 = (g k p).1 ^ m * F (g k p) := fun p hp => by
      rw [mul_pow, hσ2, one_mul, edgeRoot_sq (abs_lt.1 (hre p hp)).2.le, hgF k p hp]
      rfl
    obtain ⟨Ψ, hΨ, hΨ'⟩ := IsLabelling.exists_lift (hA := F.isLabelling m) (hE := finrank_ring)
      (he := isLocalFrameOn_ringFrame) hS (g := g k)
      (ρ := ![fun p => σ k * edgeRoot η r m p, edgeAngle η])
      (fun p hp => (hgs k p hp).contMDiffAt.contMDiffWithinAt) (hgU k)
      (Fin.forall_fin_two.2 ⟨continuousOn_const.mul h1,
        (contDiff_edgeAngle η).continuous.continuousOn⟩)
      (Fin.forall_fin_two.2 ⟨h4, fun p hp => rfl⟩)
    exact ⟨Ψ, hΨ, fun p hp => ⟨(hΨ' p hp).1, (hΨ' p hp).2 0, (hΨ' p hp).2 1⟩⟩
  choose Ψ hΨs hΨ using hΨ
  have hmem (k) : ∀ p ∈ S, Ψ k p ∈ F.slitPart m r R₀ := fun p hp => by
    show |ringLog (F.base m (Ψ k p))| < 2 * r ∧ ‖(F.base m (Ψ k p)).2‖ < R₀ ∧
      ‖F (F.base m (Ψ k p))‖ < 2 * r
    rw [(hΨ k p hp).1, hgl, hgF k p hp]
    exact ⟨by linarith [him p hp], hgn k p hp, hVn' p hp⟩
  have hmap (k) {p : (Fin 2 → ℝ) × ℂ} (hp : ‖p.2‖ < δ) : F.slit m r ε R₀ R (Ψ k p) = p.2 := by
    have h1 := (hΨ k p hp).1
    rw [hs _ (hmem k p hp), h1, hgF k p hp, hVn p hp, hgl]
    refine Complex.ext (by simp) ?_
    show η * (η * p.2.im) = p.2.im
    rw [← mul_assoc, hη2, one_mul]
  have hangle (k) : ∀ p ∈ S, (F.base m (Ψ k p)).1 =
      ‖(F.base m (Ψ k p)).1‖ * exp (4 * Real.pi * p.1 1 * I) := fun p hp => by
    have h1 : (F.base m (Ψ k p)).1 = exp ((η * p.2.im : ℝ) + (4 * Real.pi * p.1 1 : ℝ) * I) := by
      rw [(hΨ k p hp).1]
      refine edgeAngle_sq.trans ?_
      push_cast
      rfl
    rw [h1, exp_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_exp, ofReal_re, ofReal_exp]
    push_cast
    rfl
  have hturn (s : ℝ) (ρ) (hρ : F.IsRotation m s ρ) (k u) (z : ℂ) (hz : ‖z‖ < δ) :
      ρ (Ψ k (u, z)) = Ψ k (fun i => u i + ![0, s / 2] i, z) := by
    obtain ⟨hu, hu₀, hu₁⟩ := hΨ k (u, z) hz
    obtain ⟨hv, hv₀, hv₁⟩ := hΨ k (fun i => u i + ![0, s / 2] i, z) hz
    obtain ⟨h1, h2, h3⟩ := hρ (Ψ k (u, z))
    obtain ⟨h4, h5, h6⟩ := edge_eq (a := a) (r := r) (m := m) hη b (u := u)
      (v := fun i => u i + ![0, s / 2] i) (n := 0) (s := s) (by simp) (by simp; ring) z
    rw [hu] at h1
    rw [hu₀] at h2
    rw [hu₁] at h3
    rw [zpow_zero, one_mul] at h5
    refine IsLabelling.ext (hA := F.isLabelling m) (h1.trans (Eq.trans ?_ hv.symm))
      (Fin.forall_fin_two.2 ⟨h2.trans (Eq.trans ?_ hv₀.symm), h3.trans (h6.symm.trans hv₁.symm)⟩)
    · simp only [g, h4]
    · rw [h5, mul_left_comm]
  refine ⟨edgeMatrix a η r b, Ψ, ?_, fun k p => hangle k p, hturn⟩
  constructor
  case contMDiffOn => exact hΨs
  case mfderiv_tube =>
    intro k p hp i
    let D := fderiv ℝ (edgePoint a η r b) p
    have h1 : ∀ v, fderiv ℝ (g k) p v = ((D v).1, σ k * (D v).2) := fun v => by
      have h2 := ((contDiffAt_edgePoint ha b (hw p hp)).differentiableAt (by simp)).hasFDerivAt
      exact congrArg (fun L : (Fin 2 → ℝ) × ℂ →L[ℝ] ℂ × ℂ => L v)
        (h2.fst.prodMk (h2.snd.const_mul (σ k))).fderiv
    have h2 : ∀ j, (edgeMatrix a η r b p * planeTurn (if k then 0 else Real.pi)) i j =
        ringDual j (fderiv ℝ (g k) p (torusBasis i)) := fun j => by
      rw [h1]
      cases k <;> fin_cases j <;>
        simp [edgeMatrix, planeTurn, Matrix.mul_apply, Fin.sum_univ_four, ringDual, σ, D]
    refine mfderiv_eq_sum_of_comp (IsLabelling.isLocalDiffeomorph_base (Ψ k p)) (fun j =>
      IsLabelling.mfderiv_base_frame j _) (((hΨs k).contMDiffAt (hS.mem_nhds hp)).mdifferentiableAt
        (by simp)) (Filter.eventuallyEq_of_mem (hS.mem_nhds hp) fun p hp => (hΨ k p hp).1) ?_
    simp only [h2]
    rw [mfderiv_eq_fderiv]
    exact (sum_ringDual_smul _).symm
  case contDiffOn_matrix =>
    exact fun i j p hp => (contDiffAt_edgeMatrix ha b (hw p hp) i j).contDiffWithinAt
  case det_pos =>
    exact fun {p} hp => det_edgeMatrix_pos ha hb hb0 (hw p hp) hη (abs_lt.1 (hre p hp)).2
  case matrix_add =>
    intro u z i hz
    have h1 (p : (Fin 2 → ℝ) × ℂ) :
        (p.1 + Pi.single i (1 / 2), p.2) = p + (Pi.single i (1 / 2), 0) :=
      Prod.ext rfl (add_zero p.2).symm
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := edgePoint a η r b) (x := (u, z))
      (Pi.single i (1 / 2), 0)
    rw [funext fun p => (congrArg _ (h1 p).symm).trans (edge_eq_of_two_mul_eq (a := a) (r := r)
      (m := m) hη b (n := Pi.single i 1) fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_one]
          ring
        · simp [hj]).1] at h2
    ext j k
    rw [edgeMatrix, edgeMatrix, Matrix.of_apply, Matrix.of_apply, h1 (u, z), h2]
  case map_eq => exact hmap
  case eq_iff =>
    intro k k' u v z hz
    obtain ⟨hu, hu₀, hu₁⟩ := hΨ k (u, z) hz
    obtain ⟨hv, hv₀, hv₁⟩ := hΨ k' (v, z) hz
    constructor
    · intro he
      rw [he] at hu hu₀ hu₁
      have h1 := congrArg Prod.snd (hu.symm.trans hv)
      simp only [g, edgePoint] at h1
      rw [mul_left_comm, mul_left_comm (σ k')] at h1
      have h2 := congrArg re (mul_left_cancel₀ hb0 h1)
      have h3 := re_edgeQuotient_pos (hw (u, z) hz)
      have h4 := re_edgeQuotient_pos (hw (v, z) hz)
      obtain rfl : k = k' := by
        cases k <;> cases k' <;> simp [σ] at h2 ⊢ <;> linarith
      have h5 : σ k ≠ 0 := by cases k <;> simp [σ]
      have h6 := mul_left_cancel₀ h5 (hu₀.symm.trans hv₀)
      simp only [edgeRoot] at h6
      replace h6 := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2
        (abs_lt.1 (hre (u, z) hz)).2)).ne') h6
      obtain ⟨n₀, h7⟩ := exists_int_of_exp_eq (s := η * u 0 + m * u 1) (t := η * v 0 + m * v 1)
        (by exact_mod_cast h6)
      obtain ⟨n₁, h8⟩ := exists_int_of_exp_eq (hu₁.symm.trans hv₁)
      obtain ⟨n, hn⟩ : ∃ n : ℤ, η * (n₀ - m * n₁) = n := by
        rcases hη with rfl | rfl
        exacts [⟨n₀ - m * n₁, by simp⟩, ⟨-(n₀ - m * n₁), by simp⟩]
      refine ⟨rfl, ![n, n₁], Fin.forall_fin_two.2 ⟨?_, h8⟩⟩
      show u 0 = v 0 + n
      rw [← hn]
      linear_combination η * h7 - η * m * h8 - (u 0 - v 0) * hη2
    · rintro ⟨rfl, n, hn⟩
      obtain ⟨h1, h2, h3⟩ := edge_eq_of_two_mul_eq (a := a) (r := r) (m := m) hη b (z := z)
        (u := u) (v := v) (n := fun i => 2 * n i) fun i => by
          rw [hn]
          push_cast
          ring
      have h4 (i : Fin 2) : ((-1 : ℂ) ^ (2 * n i)) = 1 := by
        rw [zpow_mul]
        simp
      rw [h4, one_mul] at h3
      rw [h4, h4, one_pow, one_mul, one_mul] at h2
      refine IsLabelling.ext (hA := F.isLabelling m) (hu.trans (Eq.trans ?_ hv.symm))
        (Fin.forall_fin_two.2 ⟨hu₀.trans (Eq.trans ?_ hv₀.symm), hu₁.trans (h3.trans hv₁.symm)⟩)
      · simp only [g, h1]
      · rw [h2]
  case smul =>
    intro q k u z hz
    obtain ⟨hu, hu₀, hu₁⟩ := hΨ k (u, z) hz
    set κ : Fin 2 → ℤˣ := ![q 0 * q 1 ^ m, q 1] with hκ
    obtain ⟨hv, hv₀, hv₁⟩ := hΨ k (fun i => u i + halfShift κ i.castSucc, z) hz
    obtain ⟨h1, h2, h3⟩ := edge_eq_of_two_mul_eq (a := a) (r := r) (m := m) hη b (z := z)
      (u := fun i => u i + halfShift κ i.castSucc) (v := u)
      (n := fun i => if κ i = 1 then 0 else 1) fun i => by
        rw [halfShift_castSucc]
        split_ifs <;> push_cast <;> ring
    have h4 (i : Fin 2) : ((-1) ^ (if κ i = 1 then 0 else 1 : ℤ) : ℂ) = (κ i : ℤ) := by
      rcases Int.units_eq_one_or (κ i) with h | h <;> simp [h]
    have h5 : ((κ 0 : ℤ) : ℂ) * (κ 1 : ℤ) ^ m = (q 0 : ℤ) := by
      have h6 : κ 0 * κ 1 ^ m = q 0 := by
        show q 0 * q 1 ^ m * q 1 ^ m = q 0
        rw [mul_assoc, ← mul_pow, Int.units_mul_self, one_pow, mul_one]
      rw [← h6]
      push_cast
      rfl
    refine IsLabelling.ext (hA := F.isLabelling m) ((IsLabelling.base_smul q _).trans
      (hu.trans (Eq.trans ?_ hv.symm))) (Fin.forall_fin_two.2
        ⟨(IsLabelling.root_smul q 0 _).trans (Eq.trans ?_ hv₀.symm),
          (IsLabelling.root_smul q 1 _).trans (Eq.trans ?_ hv₁.symm)⟩)
    · simp only [g, h1]
    · rw [h2, h4, h4, h5, mul_left_comm]
      exact congrArg _ hu₀
    · rw [h3, h4]
      exact congrArg _ hu₁
  case map_tube =>
    intro k p hp
    obtain ⟨hu, hu₀, hu₁⟩ := hΨ k p hp
    obtain ⟨hv, hv₀, hv₁⟩ := hΨ (!k) p hp
    obtain ⟨h1, h2, h3⟩ := hT _ (hmem k p hp)
    have h4 : σ (!k) = -σ k := by cases k <;> simp [σ]
    rw [hu] at h1
    rw [hu₀] at h2
    rw [hu₁] at h3
    refine IsLabelling.ext (hA := F.isLabelling m) (h1.trans (Eq.trans ?_ hv.symm))
      (Fin.forall_fin_two.2 ⟨h2.trans (Eq.trans ?_ hv₀.symm), h3.trans hv₁.symm⟩)
    · simp only [g, h4, neg_mul]
    · rw [h4, neg_mul]
  case exists_eq_iff =>
    intro x
    constructor
    · rintro ⟨k, p, hp, rfl⟩
      exact ⟨hmem k p hp, (congrArg norm (hmap k hp)).trans_lt hp⟩
    · rintro ⟨hx, hxδ⟩
      have h0 : F.root m 0 x ^ 2 = (F.base m x).1 ^ m * F (F.base m x) :=
        IsLabelling.root_sq (hA := F.isLabelling m) 0 x
      have h1 : F.root m 1 x ^ 2 = (F.base m x).1 := IsLabelling.root_sq (hA := F.isLabelling m) 1 x
      have hq : (F.base m x).1 ≠ 0 := (base_mem x).1.1
      set z := F.slit m r ε R₀ R x with hz
      have hz1 := hz.trans (hs x hx)
      have h2 : Real.exp (η * z.im) = ‖(F.base m x).1‖ := by
        rw [hz1, ← mul_assoc, hη2, one_mul, ringLog, Real.exp_log (norm_pos_iff.2 hq)]
      have h3 : r - z.re = ‖F (F.base m x)‖ := by
        rw [hz1]
        exact sub_sub_cancel _ _
      obtain ⟨u, hu, hu'⟩ := exists_edge_eq (r := r) (m := m) hη (z := z)
        (A₁ := F.root m 1 x) (A₀ := F.root m 0 x) (by rw [← norm_pow, h1, h2]) (by
          rw [← norm_pow, h0, h2, h3, norm_mul, norm_pow])
      have h4 : edgeValue η r (u, z) = F (F.base m x) := by
        have h5 := edgeRoot_sq (ε := η) (m := m) (p := (u, z)) (abs_lt.1 (hre (u, z) hxδ)).2.le
        rw [hu, hu', h0, h1] at h5
        exact (mul_left_cancel₀ (pow_ne_zero m hq) h5).symm
      have h5 : η * z.im = ringLog (F.base m x) := by
        rw [hz1, ← mul_assoc, hη2, one_mul]
      obtain ⟨k, hk⟩ : ∃ k, (F.base m x).2 = σ k * (edgePoint a η r b (u, z)).2 := by
        have h6 := hsq (u, z) hxδ
        rw [h4, h5, h.new_eq hq (by rw [← h5]; linarith [him (u, z) hxδ, h.length_lt])
          (hx.2.1.trans h.radius_lt), add_sub_cancel_right, sq_eq_sq_iff_eq_or_eq_neg] at h6
        rcases h6 with h6 | h6
        · exact ⟨true, by simp [σ, h6]⟩
        · exact ⟨false, by simp [σ, h6]⟩
      obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℝ, edgePoint a η r b (v, z) = edgePoint a η r b (u, z) ∧
          edgeRoot η r m (v, z) = σ k * edgeRoot η r m (u, z) ∧
            edgeAngle η (v, z) = edgeAngle η (u, z) := by
        have h6 := edge_eq_of_two_mul_eq (a := a) (r := r) (m := m) hη b (z := z) (v := u)
          (u := fun i => u i + (Pi.single 0 (bif k then 0 else 1) : Fin 2 → ℤ) i / 2)
          (n := Pi.single 0 (bif k then 0 else 1)) fun i => by ring
        refine ⟨_, h6.1, h6.2.1.trans ?_, h6.2.2.trans ?_⟩
        · cases k <;> simp [σ]
        · simp
      obtain ⟨h6, h7, h8⟩ := hΨ k (v, z) hxδ
      refine ⟨k, (v, z), hxδ, IsLabelling.ext (hA := F.isLabelling m) (h6.trans ?_)
        (Fin.forall_fin_two.2 ⟨h7.trans ?_, h8.trans (hv.2.2.trans hu')⟩)⟩
      · refine Prod.ext ((congrArg Prod.fst hv.1).trans ?_)
          ((congrArg (σ k * Prod.snd ·) hv.1).trans hk.symm)
        rw [edgePoint, hu', h1]
        rfl
      · rw [hv.2.1, ← mul_assoc, ← sq, hσ2, one_mul, hu]
        rfl

end RingHole

end FurtherProofs.PropertyP
