/-
Coordinates of the ball and of the handles of the 0-framed Hopf link in `S² × S²`.
-/
import Canon.Lemmas.Kirby.ZeroTrace.CollarMap
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Profile

/-!
# The coordinates

On the ball the map is `(z, w) ↦ (e^{3|z|²} z, e^{3|w|²} w)`, and on a thickened handle it is
`handleCoord`, read in the coordinates `(1/z, w)`.  Both are injective immersions, and on the
collar they agree through the collar map of the model tube.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.stretchPair`, `Lasagna.SphereSquare.Handlebody.handleCoord`.
* `Lasagna.SphereSquare.Handlebody.bijective_fderiv_stretchPair`,
  `Lasagna.SphereSquare.Handlebody.bijective_fderiv_handleCoord`.
* `Lasagna.SphereSquare.Handlebody.injective_stretchPair`,
  `Lasagna.SphereSquare.Handlebody.injOn_handleCoord`.
* `Lasagna.SphereSquare.Handlebody.handleCoord_eq_collar`: the agreement on the collar.
-/

open Set Filter Real
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The stretching of one complex coordinate. -/
def stretchCoord (z : ℂ) : ℂ := exp (3 * Complex.normSq z) • z

/-- The stretching of both coordinates. -/
def stretchPair (p : ℂ × ℂ) : ℂ × ℂ := (stretchCoord p.1, stretchCoord p.2)

/-- The squared modulus is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
  simp only [funext Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- Stretching one coordinate is smooth. -/
theorem contDiff_stretchCoord : ContDiff ℝ ∞ stretchCoord :=
  (contDiff_exp.comp (contDiff_const.mul contDiff_normSq)).smul contDiff_id

/-- Stretching is smooth. -/
theorem contDiff_stretchPair : ContDiff ℝ ∞ stretchPair :=
  (contDiff_stretchCoord.comp contDiff_fst).prodMk (contDiff_stretchCoord.comp contDiff_snd)

/-- Stretching changes the modulus by `stretchLength`. -/
theorem norm_stretchCoord (z : ℂ) : ‖stretchCoord z‖ = stretchLength ‖z‖ := by
  rw [stretchCoord, norm_smul, Real.norm_of_nonneg (exp_pos _).le, stretchLength, ← Complex.sq_norm,
    mul_comm]

/-- Stretching one coordinate is injective. -/
theorem injective_stretchCoord : Function.Injective stretchCoord := by
  intro z z' h
  have hn : ‖z‖ = ‖z'‖ := strictMonoOn_stretchLength.injOn (norm_nonneg z) (norm_nonneg z')
    (by rw [← norm_stretchCoord, ← norm_stretchCoord, h])
  rw [stretchCoord, stretchCoord, ← Complex.sq_norm z, ← Complex.sq_norm z', hn] at h
  exact smul_right_injective ℂ (exp_pos _).ne' h

/-- Stretching is injective. -/
theorem injective_stretchPair : Function.Injective stretchPair := fun _ _ h =>
  Prod.ext (injective_stretchCoord (congrArg Prod.fst h))
    (injective_stretchCoord (congrArg Prod.snd h))

/-- Stretching one coordinate fixes `0`. -/
theorem stretchCoord_zero : stretchCoord 0 = 0 := smul_zero _

/-- An endomorphism of the coordinates with trivial kernel is bijective. -/
theorem bijective_of_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →L[ℝ] V) (h : ∀ v, L v = 0 → v = 0) : Function.Bijective L := by
  have hi : Function.Injective (L : V →ₗ[ℝ] V) := (injective_iff_map_eq_zero _).2 h
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The differential of stretching one coordinate has trivial kernel. -/
theorem fderiv_stretchCoord_eq_zero {z v : ℂ} (h : fderiv ℝ stretchCoord z v = 0) : v = 0 := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => exp (3 * Complex.normSq w)) z :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_normSq)).differentiable (by simp) z
  set D := fderiv ℝ (fun w : ℂ => exp (3 * Complex.normSq w)) z with hD
  have hd : HasFDerivAt stretchCoord _ z := hc.hasFDerivAt.smul (hasFDerivAt_id z)
  rw [hd.fderiv] at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply] at h
  set α : ℝ := -(D v / exp (3 * Complex.normSq z)) with hα
  have hv : v = α • z := by
    have h' := congrArg (fun w : ℂ => (exp (3 * Complex.normSq z))⁻¹ • w) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (exp_pos _).ne', one_smul, smul_zero] at h'
    rw [eq_neg_of_add_eq_zero_left h', hα, ← neg_smul]
    congr 1
    rw [← hD, div_eq_inv_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using hv
  -- along the ray through `z` the stretched length has positive derivative
  have hline : HasDerivAt (fun t : ℝ => (1 + t * α) • z) (α • z) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const α).const_add 1).smul_const z
  have h1 : HasDerivAt (fun t : ℝ => stretchCoord ((1 + t * α) • z))
      (fderiv ℝ stretchCoord z (α • z)) 0 :=
    (contDiff_stretchCoord.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have h2 : HasDerivAt (fun t : ℝ => stretchCoord ((1 + t * α) • z))
      ((α * exp (3 * Complex.normSq z) * (1 + 6 * Complex.normSq z)) • z) 0 := by
    have e : (fun t : ℝ => stretchCoord ((1 + t * α) • z)) = fun t =>
        (exp (3 * ((1 + t * α) ^ 2 * Complex.normSq z)) * (1 + t * α)) • z := by
      funext t
      rw [stretchCoord, Complex.real_smul (x := 1 + t * α), map_mul, Complex.normSq_ofReal,
        ← Complex.real_smul, smul_smul, sq]
    rw [e]
    have hl : HasDerivAt (fun t : ℝ => 1 + t * α) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add 1
    have hs :=
      ((((hl.pow 2).mul_const (Complex.normSq z)).const_mul (3 : ℝ)).exp.mul hl).smul_const z
    refine hs.congr_deriv ?_
    congr 1
    simp
    ring
  have h3 := h1.unique h2
  rw [← hv] at h3
  have h0 : fderiv ℝ stretchCoord z v = 0 := by
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    exact h
  rw [h0] at h3
  rcases smul_eq_zero.1 h3.symm with h4 | h4
  · have hpos : 0 < exp (3 * Complex.normSq z) * (1 + 6 * Complex.normSq z) :=
      mul_pos (exp_pos _) (by linarith [Complex.normSq_nonneg z])
    rw [mul_assoc] at h4
    rw [hv, (mul_eq_zero.1 h4).resolve_right hpos.ne', zero_smul]
  · exact absurd h4 hz

/-- The differential of stretching is bijective. -/
theorem bijective_fderiv_stretchPair (p : ℂ × ℂ) :
    Function.Bijective (fderiv ℝ stretchPair p) := by
  refine bijective_of_ker _ fun v hv => ?_
  have hd : ∀ z : ℂ, HasFDerivAt stretchCoord (fderiv ℝ stretchCoord z) z := fun z =>
    (contDiff_stretchCoord.differentiable (by simp) z).hasFDerivAt
  have h : HasFDerivAt stretchPair _ p :=
    ((hd p.1).comp p hasFDerivAt_fst).prodMk ((hd p.2).comp p hasFDerivAt_snd)
  rw [h.fderiv] at hv
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  exact Prod.ext (fderiv_stretchCoord_eq_zero h1) (fderiv_stretchCoord_eq_zero h2)

/-- The factor of the conjugate of the first handle coordinate. -/
def farFactor (x N : ℝ) : ℝ := (blend x * stretchLength ((2 - blend x) * widthFst N))⁻¹

/-- The factor of the second handle coordinate. -/
def nearFactor (x N : ℝ) : ℝ :=
  (2 - blend x) * widthSnd N * exp (3 * (((2 - blend x) * widthSnd N) ^ 2 * N))

/-- The handle in the coordinates `(1/z, w)`. -/
def handleCoord (q : ℂ × ℂ) : ℂ × ℂ :=
  (farFactor ‖q.1‖ (Complex.normSq q.2) • conj q.1, nearFactor ‖q.1‖ (Complex.normSq q.2) • q.2)

/-- The height is positive on the thickened handle. -/
theorem height_pos {x : ℝ} (hx : x < 5 / 4) : 0 < 2 - blend x :=
  sub_pos.2 (lt_of_le_of_lt (blend_le x) (max_lt (by norm_num) (by linarith)))

/-- The far factor is positive. -/
theorem farFactor_pos {x N : ℝ} (hx : x < 5 / 4) (hN : 0 ≤ N) : 0 < farFactor x N :=
  inv_pos.2 (mul_pos (lt_of_lt_of_le (by norm_num) (le_blend x))
    (stretchLength_pos (mul_pos (height_pos hx) (widthFst_pos hN))))

/-- The near factor is positive. -/
theorem nearFactor_pos {x N : ℝ} (hx : x < 5 / 4) (hN : 0 ≤ N) : 0 < nearFactor x N :=
  mul_pos (mul_pos (height_pos hx) (widthSnd_pos hN)) (exp_pos _)

/-- The modulus of the first coordinate. -/
theorem norm_handleCoord_fst {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) :
    ‖(handleCoord q).1‖ = farLength ‖q.1‖ ‖q.2‖ := by
  rw [handleCoord, norm_smul, Real.norm_of_nonneg (farFactor_pos hq (Complex.normSq_nonneg _)).le,
    Complex.norm_conj, farFactor, farLength, Complex.sq_norm, mul_comm]

/-- The modulus of the second coordinate. -/
theorem norm_handleCoord_snd {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) :
    ‖(handleCoord q).2‖ = nearLength ‖q.1‖ ‖q.2‖ := by
  rw [handleCoord, norm_smul, Real.norm_of_nonneg (nearFactor_pos hq (Complex.normSq_nonneg _)).le,
    nearFactor, nearLength, stretchLength, Complex.sq_norm, ← Complex.sq_norm q.2]
  ring_nf

/-- The blended modulus is smooth. -/
theorem contDiff_blend_norm : ContDiff ℝ ∞ fun a : ℂ => blend ‖a‖ := by
  rw [contDiff_iff_contDiffAt]
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · refine (contDiffAt_const (c := (3 / 5 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (ε := 3 / 5) (by norm_num)] with b hb
    exact blend_eq_const (le_of_lt (mem_ball_zero_iff.1 hb))
  · exact contDiff_blend.contDiffAt.comp a (contDiffAt_norm ℝ ha)

/-- The first width is smooth on the nonnegative numbers. -/
theorem contDiffAt_widthFst {N : ℝ} (hN : 0 ≤ N) : ContDiffAt ℝ ∞ widthFst N :=
  ((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.add (contDiffAt_const.mul
    contDiffAt_id)) (show (1 + 2 * N : ℝ) ≠ 0 by positivity)).sqrt
    (show (1 + N) / (1 + 2 * N) ≠ (0 : ℝ) by positivity)

/-- The second width is smooth on the nonnegative numbers. -/
theorem contDiffAt_widthSnd {N : ℝ} (hN : 0 ≤ N) : ContDiffAt ℝ ∞ widthSnd N :=
  ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt
    (show (1 + 2 * N : ℝ) ≠ 0 by positivity)).inv (sqrt_pos.2 (by positivity)).ne'

/-- The two factors are smooth on the thickened handle. -/
theorem contDiffAt_factors {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => farFactor ‖p.1‖ (Complex.normSq p.2)) q ∧
      ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => nearFactor ‖p.1‖ (Complex.normSq p.2)) q := by
  have hN : 0 ≤ Complex.normSq q.2 := Complex.normSq_nonneg _
  have hb : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => blend ‖p.1‖) q :=
    (contDiff_blend_norm.comp contDiff_fst).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Complex.normSq p.2) q :=
    (contDiff_normSq.comp contDiff_snd).contDiffAt
  have hs := (contDiffAt_const (c := (2 : ℝ))).sub hb
  constructor
  · refine (hb.mul (contDiff_stretchLength.contDiffAt.comp q
      (hs.mul ((contDiffAt_widthFst hN).comp q hn)))).inv ?_
    exact fun h => (farFactor_pos hq hN).ne' (by rw [farFactor]; exact inv_eq_zero.2 h)
  · exact (hs.mul ((contDiffAt_widthSnd hN).comp q hn)).mul (contDiff_exp.contDiffAt.comp q
      (contDiffAt_const.mul (((hs.mul ((contDiffAt_widthSnd hN).comp q hn)).pow 2).mul hn)))

/-- The handle map is smooth on the thickened handle. -/
theorem contDiffAt_handleCoord {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) : ContDiffAt ℝ ∞ handleCoord q :=
  ((contDiffAt_factors hq).1.smul (Complex.conjCLE.contDiff.comp contDiff_fst).contDiffAt).prodMk
    ((contDiffAt_factors hq).2.smul contDiffAt_snd)

/-- The logarithmic rate of a far length that does not change. -/
theorem rate_of_farLength {l b u : ℝ → ℝ} {c b₀ K u₀ r : ℝ} (hl : HasDerivAt l c 0) (hl0 : l 0 = 1)
    (hb : HasDerivAt b K 0) (hb0 : b 0 = b₀) (hbp : 0 < b₀) (hu : HasDerivAt u (u₀ * r) 0)
    (hu0 : u 0 = u₀) (hup : 0 < u₀)
    (h : HasDerivAt (fun t => l t * (b t * stretchLength (u t))⁻¹) 0 0) :
    c - K / b₀ - r * (1 + 6 * u₀ ^ 2) = 0 := by
  have hL : HasDerivAt (fun t => stretchLength (u t))
      (u₀ * r * exp (3 * u₀ ^ 2) * (1 + 6 * u₀ ^ 2)) 0 := by
    have := hu.fun_mul ((hu.fun_pow 2).const_mul (3 : ℝ)).exp
    refine this.congr_deriv ?_
    simp [hu0]
    ring
  have hD : b 0 * stretchLength (u 0) ≠ 0 := by
    rw [hb0, hu0]
    exact (mul_pos hbp (stretchLength_pos hup)).ne'
  have h2 := h.unique (hl.fun_mul ((hb.fun_mul hL).fun_inv hD))
  simp only [hl0, hb0, hu0, stretchLength, one_mul] at h2
  have hu' := hup.ne'
  have hb' := hbp.ne'
  have he := (exp_pos (3 * u₀ ^ 2)).ne'
  field_simp at h2 ⊢
  linear_combination -h2

/-- The logarithmic rate of a near length that does not change. -/
theorem rate_of_nearLength {l u n : ℝ → ℝ} {c u₀ r n₀ β : ℝ} (hl : HasDerivAt l c 0)
    (hl0 : l 0 = 1) (hu : HasDerivAt u (u₀ * r) 0) (hu0 : u 0 = u₀) (hup : 0 < u₀)
    (hn : HasDerivAt n (2 * n₀ * β) 0) (hn0 : n 0 = n₀)
    (h : HasDerivAt (fun t => l t * (u t * exp (3 * (u t ^ 2 * n t)))) 0 0) :
    c + r + 6 * u₀ ^ 2 * n₀ * (r + β) = 0 := by
  have h2 := h.unique (hl.fun_mul (hu.fun_mul (((hu.fun_pow 2).fun_mul hn).const_mul (3 : ℝ)).exp))
  simp only [hl0, hu0, hn0, one_mul] at h2
  have key : u₀ * exp (3 * (u₀ ^ 2 * n₀)) * (c + r + 6 * u₀ ^ 2 * n₀ * (r + β)) = 0 := by
    rw [h2]
    push_cast
    ring
  exact (mul_eq_zero.1 key).resolve_left (mul_pos hup (exp_pos _)).ne'

/-- Rates of change of the two radii which leave both lengths fixed vanish. -/
theorem rates_eq_zero {x N α β : ℝ} (hx0 : 0 ≤ x) (hx : x < 5 / 4) (hN : 0 ≤ N)
    (hα : x = 0 → α = 0) (hβ : N = 0 → β = 0)
    (hfar : x ≠ 0 → HasDerivAt
      (fun t => (1 + t * α) * farFactor (x * (1 + t * α)) (N * (1 + t * β) ^ 2)) 0 0)
    (hnear : N ≠ 0 → HasDerivAt
      (fun t => (1 + t * β) * nearFactor (x * (1 + t * α)) (N * (1 + t * β) ^ 2)) 0 0) :
    α = 0 ∧ β = 0 := by
  set b := blend x with hb
  set s := 2 - b with hs
  set db := deriv blend x with hdb
  set M := (1 + N) / (1 + 2 * N) with hM
  set K := db * (x * α) with hK
  have hs0 : 0 < s := height_pos hx
  have hb0 : 3 / 5 ≤ b := le_blend x
  have hb1 : b ≤ 5 / 4 := (blend_le x).trans (max_le (by norm_num) hx.le)
  have hdb0 : 0 ≤ db := deriv_blend_nonneg x
  have hM0 : 0 < M := by positivity
  set Q := s⁻¹ + 6 * s * N / (1 + 2 * N) with hQ
  set P := (1 + 2 * N)⁻¹ + 6 * s ^ 2 * N / (1 + 2 * N) ^ 2 with hP
  have hQ0 : 0 < Q := by positivity
  have hP0 : 0 < P := by positivity
  set G := s⁻¹ + 6 * s * M - b⁻¹ with hG
  have hG0 : 0 < G := by
    have := inv_lt_heightBound hb0 hb1 hN
    linarith
  set R := N / ((1 + N) * (1 + 2 * N)) + 6 * s ^ 2 * N / (1 + 2 * N) ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hl : ∀ c : ℝ, HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := fun c => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  have hx' : HasDerivAt (fun t : ℝ => blend (x * (1 + t * α))) K 0 :=
    HasDerivAt.comp_of_eq (h₂ := blend) 0 (contDiff_blend.differentiable (by simp) x).hasDerivAt
      ((hl α).const_mul x) (by simp)
  have hs' : HasDerivAt (fun t : ℝ => 2 - blend (x * (1 + t * α))) (-K) 0 := hx'.const_sub 2
  have hN' : HasDerivAt (fun t : ℝ => N * (1 + t * β) ^ 2) (2 * N * β) 0 := by
    refine (((hl β).pow 2).const_mul N).congr_deriv ?_
    simp
    ring
  have h12 : HasDerivAt (fun t : ℝ => 1 + 2 * (N * (1 + t * β) ^ 2)) (2 * (2 * N * β)) 0 :=
    (hN'.const_mul 2).const_add 1
  have hwF : HasDerivAt (fun t : ℝ => widthFst (N * (1 + t * β) ^ 2))
      (-(N * β) / (1 + 2 * N) ^ 2 / widthFst N) 0 := by
    refine (((hN'.const_add 1).div h12 (show (1 + 2 * (N * (1 + 0 * β) ^ 2) : ℝ) ≠ 0 by
      positivity)).sqrt ?_).congr_deriv ?_
    · simp only [Pi.div_apply]
      positivity
    · simp only [zero_mul, add_zero, one_pow, mul_one, Pi.div_apply]
      rw [widthFst]
      field_simp
      ring
  have hwS : HasDerivAt (fun t : ℝ => widthSnd (N * (1 + t * β) ^ 2))
      (-(2 * N * β) * widthSnd N / (1 + 2 * N)) 0 := by
    refine ((h12.sqrt (show (1 + 2 * (N * (1 + 0 * β) ^ 2) : ℝ) ≠ 0 by positivity)).inv
      (sqrt_pos.2 (show (0 : ℝ) < 1 + 2 * (N * (1 + 0 * β) ^ 2) by positivity)).ne').congr_deriv ?_
    simp only [zero_mul, add_zero, one_pow, mul_one]
    rw [widthSnd, sq_sqrt (by positivity)]
    field_simp
  have hwF0 := widthFst_pos hN
  have hwS0 := widthSnd_pos hN
  have E1 : x ≠ 0 → α + K * G + β * R = 0 := by
    intro hx2
    have hr : HasDerivAt (fun t => (2 - blend (x * (1 + t * α))) * widthFst (N * (1 + t * β) ^ 2))
        (s * widthFst N * (-(K / s) - N * β / ((1 + N) * (1 + 2 * N)))) 0 := by
      refine (hs'.fun_mul hwF).congr_deriv ?_
      simp only [zero_mul, add_zero, one_pow, mul_one, ← hb, ← hs]
      have hsq := widthFst_sq hN
      rw [mul_sub, mul_neg]
      field_simp
      rw [hsq]
      field_simp
      ring
    have := rate_of_farLength (b₀ := b) (u₀ := s * widthFst N) (hl α) (by simp) hx' (by simp [hb])
      (by linarith) hr
      (by simp [hs, hb]) (mul_pos hs0 hwF0) (hfar hx2)
    rw [mul_pow, widthFst_sq hN] at this
    have hbne : b ≠ 0 := by linarith
    rw [hG, hR, hM]
    linear_combination (norm := (field_simp; ring)) this
  have E2 : N ≠ 0 → β * P = K * Q := by
    intro hN2
    have hr : HasDerivAt (fun t => (2 - blend (x * (1 + t * α))) * widthSnd (N * (1 + t * β) ^ 2))
        (s * widthSnd N * (-(K / s) - 2 * N * β / (1 + 2 * N))) 0 := by
      refine (hs'.fun_mul hwS).congr_deriv ?_
      simp only [zero_mul, add_zero, one_pow, mul_one, ← hb, ← hs]
      field_simp
      ring
    have := rate_of_nearLength (u₀ := s * widthSnd N) (hl β) (by simp) hr (by simp [hs, hb])
      (mul_pos hs0 hwS0) hN'
      (by simp) (hnear hN2)
    rw [mul_pow, widthSnd_sq hN] at this
    rw [hP, hQ]
    linear_combination (norm := (field_simp; ring)) this
  rcases eq_or_ne x 0 with h0 | h0
  · refine ⟨hα h0, ?_⟩
    rcases eq_or_ne N 0 with hN2 | hN2
    · exact hβ hN2
    · have := E2 hN2
      rw [hK, hα h0] at this
      simpa [hP0.ne'] using this
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  have hβ' : β = α * (db * x * (Q / P)) ∨ β = 0 := by
    rcases eq_or_ne N 0 with hN2 | hN2
    · exact Or.inr (hβ hN2)
    · refine Or.inl ?_
      have := E2 hN2
      field_simp
      rw [hK] at this
      linear_combination this
  have h1 := E1 h0
  rcases hβ' with hβ' | hβ'
  · have hα0 : α * (1 + db * x * G + db * x * (Q / P) * R) = 0 := by
      rw [hK, hβ'] at h1
      linear_combination h1
    have hpos : 0 < 1 + db * x * G + db * x * (Q / P) * R := by positivity
    have := (mul_eq_zero.1 hα0).resolve_right hpos.ne'
    exact ⟨this, by rw [hβ', this, zero_mul]⟩
  · have hα0 : α * (1 + db * x * G) = 0 := by
      rw [hK, hβ'] at h1
      linear_combination h1
    have hpos : 0 < 1 + db * x * G := by positivity
    exact ⟨(mul_eq_zero.1 hα0).resolve_right hpos.ne', hβ'⟩

/-- **The differential of the handle map is bijective on the thickened handle.** -/
theorem bijective_fderiv_handleCoord {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) :
    Function.Bijective (fderiv ℝ handleCoord q) := by
  refine bijective_of_ker _ fun v hv => ?_
  obtain ⟨a, b⟩ := q
  set F := fun p : ℂ × ℂ => farFactor ‖p.1‖ (Complex.normSq p.2) with hF
  set G := fun p : ℂ × ℂ => nearFactor ‖p.1‖ (Complex.normSq p.2) with hG
  have hN : 0 ≤ Complex.normSq b := Complex.normSq_nonneg _
  have hF0 : 0 < F (a, b) := farFactor_pos hq hN
  have hG0 : 0 < G (a, b) := nearFactor_pos hq hN
  have hFd := ((contDiffAt_factors (q := (a, b)) hq).1.differentiableAt (by simp)).hasFDerivAt
  have hGd := ((contDiffAt_factors (q := (a, b)) hq).2.differentiableAt (by simp)).hasFDerivAt
  set DF := fderiv ℝ F (a, b)
  set DG := fderiv ℝ G (a, b)
  have hconj : HasFDerivAt (fun p : ℂ × ℂ => conj p.1)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (a, b) :=
    Complex.conjCLE.hasFDerivAt.comp _ hasFDerivAt_fst
  have h : HasFDerivAt handleCoord _ (a, b) :=
    (hFd.smul hconj).prodMk (hGd.smul hasFDerivAt_snd)
  have hv' := hv
  rw [h.fderiv] at hv'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
  set α : ℝ := if a = 0 then 0 else -(DF v / F (a, b)) with hα
  set β : ℝ := if b = 0 then 0 else -(DG v / G (a, b)) with hβ
  change F (a, b) • conj v.1 + DF v • conj a = 0 at h1
  change G (a, b) • v.2 + DG v • b = 0 at h2
  have hva : v.1 = α • a := by
    have e := congrArg (fun w : ℂ => (F (a, b))⁻¹ • w) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hF0.ne', one_smul, smul_zero] at e
    have e' := congrArg conj (eq_neg_of_add_eq_zero_left e)
    simp only [Complex.conj_conj, map_neg, Complex.real_smul, map_mul, Complex.conj_ofReal] at e'
    rw [e', hα]
    rcases eq_or_ne a 0 with ha | ha
    · simp [ha]
    · rw [if_neg ha, Complex.real_smul, div_eq_inv_mul]
      push_cast
      ring
  have hvb : v.2 = β • b := by
    have e := congrArg (fun w : ℂ => (G (a, b))⁻¹ • w) h2
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hG0.ne', one_smul, smul_zero] at e
    rw [eq_neg_of_add_eq_zero_left e, hβ]
    rcases eq_or_ne b 0 with hb | hb
    · simp [hb]
    · rw [if_neg hb, div_eq_inv_mul, neg_smul]
  have hline : HasDerivAt (fun t : ℝ => (((1 + t * α) • a, (1 + t * β) • b) : ℂ × ℂ)) v 0 := by
    have hl : ∀ c : ℝ, HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := fun c => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    exact (((hl α).smul_const a).prodMk ((hl β).smul_const b)).congr_deriv
      (Prod.ext hva.symm hvb.symm)
  have hcurve := ((contDiffAt_handleCoord (q := (a, b)) hq).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hv] at hcurve
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t * α := by
    refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
    simp
  have hmove : ∀ t, Complex.normSq ((1 + t * β) • b) = Complex.normSq b * (1 + t * β) ^ 2 :=
    fun t => by rw [Complex.real_smul, map_mul, Complex.normSq_ofReal]; ring
  suffices α = 0 ∧ β = 0 by
    rw [← Prod.mk.eta (p := v), hva, hvb, this.1, this.2, zero_smul, zero_smul, Prod.mk_zero_zero]
  refine rates_eq_zero (norm_nonneg a) hq hN (fun h => if_pos (norm_eq_zero.1 h))
    (fun h => if_pos (Complex.normSq_eq_zero.1 h)) (fun ha => ?_) fun hb => ?_
  · have ha' : conj a ≠ 0 := by simpa using ha
    have hfst : HasDerivAt (fun t : ℝ => (handleCoord ((1 + t * α) • a, (1 + t * β) • b)).1) 0 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcurve |>.congr_deriv (by simp)
    have hco : HasDerivAt (fun t : ℝ =>
        (((1 + t * α) * farFactor (‖a‖ * (1 + t * α)) (Complex.normSq b * (1 + t * β) ^ 2) :
          ℝ) : ℂ) * conj a) 0 0 := by
      refine hfst.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [handleCoord]
      simp only [hmove, norm_smul, Real.norm_of_nonneg ht.le, mul_comm (1 + t * α) ‖a‖]
      simp [Complex.real_smul]
      ring
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hco.div_const (conj a))
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
    simp [mul_div_cancel_right₀ _ ha']
  · have hb' : b ≠ 0 := fun h => hb (by simp [h])
    have hsnd : HasDerivAt (fun t : ℝ => (handleCoord ((1 + t * α) • a, (1 + t * β) • b)).2) 0 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcurve |>.congr_deriv (by simp)
    have hco : HasDerivAt (fun t : ℝ =>
        (((1 + t * β) * nearFactor (‖a‖ * (1 + t * α)) (Complex.normSq b * (1 + t * β) ^ 2) :
          ℝ) : ℂ) * b) 0 0 := by
      refine hsnd.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [handleCoord]
      simp only [hmove, norm_smul, Real.norm_of_nonneg ht.le, mul_comm (1 + t * α) ‖a‖]
      simp [Complex.real_smul]
      ring
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hco.div_const b)
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
    simp [mul_div_cancel_right₀ _ hb']

/-- The product of the height factor and the stretched first length falls with the height. -/
theorem strictAntiOn_farDenominator {N : ℝ} (hN : 0 ≤ N) :
    StrictAntiOn (fun k => k * stretchLength ((2 - k) * widthFst N)) (Icc (3 / 5) (5 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_id.mul
    (contDiff_stretchLength.continuous.comp
      ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn fun k hk => ?_
  rw [interior_Icc] at hk
  have hw := widthFst_pos hN
  set r := (2 - k) * widthFst N with hr
  have hr' : HasDerivAt (fun j : ℝ => (2 - j) * widthFst N) (-widthFst N) k := by
    simpa using ((hasDerivAt_id k).const_sub 2).mul_const (widthFst N)
  have hL : HasDerivAt stretchLength (exp (3 * r ^ 2) * (1 + 6 * r ^ 2)) r := by
    refine ((hasDerivAt_id' r).mul (((hasDerivAt_pow 2 r).const_mul (3 : ℝ)).exp)).congr_deriv ?_
    simp
    ring
  rw [show deriv (fun j => j * stretchLength ((2 - j) * widthFst N)) k = _ from
    ((hasDerivAt_id' k).fun_mul (HasDerivAt.comp (h₂ := stretchLength) k hL hr')).deriv]
  have hb := inv_lt_heightBound hk.1.le hk.2.le hN
  have hk0 : 0 < k := by linarith [hk.1]
  have hs0 : 0 < 2 - k := by linarith [hk.2]
  rw [← widthFst_sq hN] at hb
  have h1 : 1 < k * ((2 - k)⁻¹ + 6 * (2 - k) * widthFst N ^ 2) := by
    have := mul_lt_mul_of_pos_left hb hk0
    rwa [mul_inv_cancel₀ hk0.ne'] at this
  simp only [Function.comp_apply, one_mul, ← hr, stretchLength]
  have e : r * exp (3 * r ^ 2) + k * (exp (3 * r ^ 2) * (1 + 6 * r ^ 2) * -widthFst N) =
      r * exp (3 * r ^ 2) * (1 - k * ((2 - k)⁻¹ + 6 * (2 - k) * widthFst N ^ 2)) := by
    rw [hr]
    field_simp
    ring
  rw [e]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hs0 hw) (exp_pos _)) (by linarith)

/-- The first width falls as the second radius grows. -/
theorem widthFst_anti {N N' : ℝ} (hN : 0 ≤ N) (h : N ≤ N') : widthFst N' ≤ widthFst N := by
  refine sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The second width times the radius increases strictly. -/
theorem strictMonoOn_widthSnd_mul :
    StrictMonoOn (fun y => widthSnd (y ^ 2) * y) (Ici 0) := by
  intro y hy y' hy' h
  have h0 : (0 : ℝ) ≤ y := hy
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (widthSnd_pos (sq_nonneg _)).le hy') ?_
  rw [mul_pow, mul_pow, widthSnd_sq (sq_nonneg _), widthSnd_sq (sq_nonneg _),
    inv_mul_lt_iff₀ (by positivity), ← mul_assoc, mul_comm _ (1 + 2 * y' ^ 2)⁻¹, mul_assoc,
    lt_inv_mul_iff₀ (by positivity)]
  nlinarith

/-- **The handle map is injective on the thickened handle.** -/
theorem injOn_handleCoord : InjOn handleCoord {q | ‖q.1‖ < 5 / 4} := by
  intro q hq q' hq' h
  simp only [mem_ofPred_eq] at hq hq'
  have hlen1 := norm_handleCoord_fst hq
  have hlen2 := norm_handleCoord_snd hq
  rw [h, norm_handleCoord_fst hq'] at hlen1
  rw [h, norm_handleCoord_snd hq'] at hlen2
  have key : ∀ p p' : ℂ × ℂ, ‖p.1‖ < 5 / 4 → ‖p'.1‖ < 5 / 4 →
      farLength ‖p.1‖ ‖p.2‖ = farLength ‖p'.1‖ ‖p'.2‖ →
      nearLength ‖p.1‖ ‖p.2‖ = nearLength ‖p'.1‖ ‖p'.2‖ → ¬ ‖p.1‖ < ‖p'.1‖ := by
    intro p p' hp hp' h1 h2 hlt
    have hb := monotone_blend hlt.le
    have hs := height_pos hp'
    have hs2 := height_pos hp
    have h3 : (2 - blend ‖p.1‖) * (widthSnd (‖p.2‖ ^ 2) * ‖p.2‖) =
        (2 - blend ‖p'.1‖) * (widthSnd (‖p'.2‖ ^ 2) * ‖p'.2‖) :=
      strictMonoOn_stretchLength.injOn
        (mul_nonneg hs2.le (mul_nonneg (widthSnd_pos (sq_nonneg _)).le (norm_nonneg _)))
        (mul_nonneg hs.le (mul_nonneg (widthSnd_pos (sq_nonneg _)).le (norm_nonneg _))) h2
    have hy : ‖p.2‖ ≤ ‖p'.2‖ := by
      refine (strictMonoOn_widthSnd_mul.le_iff_le (norm_nonneg _) (norm_nonneg _)).1 ?_
      by_contra hgt
      push Not at hgt
      have := mul_lt_mul_of_pos_left hgt hs
      nlinarith [mul_nonneg (widthSnd_pos (sq_nonneg ‖p.2‖)).le (norm_nonneg p.2)]
    have hmem : ∀ r : ℂ × ℂ, ‖r.1‖ < 5 / 4 → blend ‖r.1‖ ∈ Icc (3 / 5 : ℝ) (5 / 4) := fun r hr =>
      ⟨le_blend _, (blend_le _).trans (max_le (by norm_num) hr.le)⟩
    have hd : blend ‖p'.1‖ * stretchLength ((2 - blend ‖p'.1‖) * widthFst (‖p'.2‖ ^ 2)) ≤
        blend ‖p.1‖ * stretchLength ((2 - blend ‖p.1‖) * widthFst (‖p.2‖ ^ 2)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith [le_blend ‖p'.1‖]))
        ((strictAntiOn_farDenominator (sq_nonneg ‖p.2‖)).antitoneOn (hmem p hp) (hmem p' hp') hb)
      refine strictMonoOn_stretchLength.monotoneOn
        (mul_nonneg hs.le (widthFst_pos (sq_nonneg _)).le)
        (mul_nonneg hs.le (widthFst_pos (sq_nonneg _)).le)
        (mul_le_mul_of_nonneg_left (widthFst_anti (sq_nonneg _) ?_) hs.le)
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    have hpos : 0 < blend ‖p'.1‖ *
        stretchLength ((2 - blend ‖p'.1‖) * widthFst (‖p'.2‖ ^ 2)) :=
      mul_pos (by linarith [le_blend ‖p'.1‖])
        (stretchLength_pos (mul_pos hs (widthFst_pos (sq_nonneg _))))
    have hlt' : farLength ‖p.1‖ ‖p.2‖ < farLength ‖p'.1‖ ‖p'.2‖ := by
      rw [farLength, farLength, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_lt_div₀ hlt hd (norm_nonneg _) hpos
    exact hlt'.ne h1
  have hx : ‖q.1‖ = ‖q'.1‖ := le_antisymm
    (not_lt.1 (key q' q hq' hq hlen1 hlen2)) (not_lt.1 (key q q' hq hq' hlen1.symm hlen2.symm))
  have hy : ‖q.2‖ = ‖q'.2‖ := by
    rw [hx] at hlen2
    have hs := height_pos hq'
    refine strictMonoOn_widthSnd_mul.injOn (norm_nonneg _) (norm_nonneg _)
      (mul_left_cancel₀ hs.ne' ?_)
    exact (strictMonoOn_stretchLength.injOn
      (mul_nonneg hs.le (mul_nonneg (widthSnd_pos (sq_nonneg _)).le (norm_nonneg _)))
      (mul_nonneg hs.le (mul_nonneg (widthSnd_pos (sq_nonneg _)).le (norm_nonneg _))) hlen2).symm
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [handleCoord] at h1 h2
  rw [hx, ← Complex.sq_norm q.2, hy, Complex.sq_norm] at h1 h2
  refine Prod.ext ((starRingEnd ℂ).injective
    (smul_right_injective ℂ (farFactor_pos hq' (Complex.normSq_nonneg _)).ne' h1)) ?_
  exact smul_right_injective ℂ (nearFactor_pos hq' (Complex.normSq_nonneg _)).ne' h2

/-- Coordinates of a scaled point. -/
theorem complexCoords_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    complexCoords (c • p) = c • complexCoords p :=
  map_smul complexCoords c p

/-- **On the collar the handle map is the stretched collar map**, the first coordinate
inverted. -/
theorem handleCoord_eq_collar {q : ℂ × ℂ} (h : 3 / 4 ≤ ‖q.1‖) (h' : ‖q.1‖ < 5 / 4) :
    (handleCoord q).1 ≠ 0 ∧
      stretchPair (complexCoords (Kirby.collarMap modelTube 0 q)) =
        ((handleCoord q).1⁻¹, (handleCoord q).2) ∧
      stretchPair (complexCoords (Kirby.collarMap modelTube 1 q)) =
        ((handleCoord q).2, (handleCoord q).1⁻¹) := by
  obtain ⟨a, b⟩ := q
  simp only at h h'
  have ha : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hN := Complex.normSq_nonneg b
  have hs : 0 < 2 - ‖a‖ := by linarith
  have hwF := widthFst_pos hN
  have hb : blend ‖a‖ = ‖a‖ := blend_eq_self h
  have hna : (‖a‖ : ℂ) ≠ 0 := by simpa using ha
  have hexp : Complex.exp (Complex.arg a * Complex.I) = (‖a‖ : ℂ)⁻¹ * a := by
    rw [eq_inv_mul_iff_mul_eq₀ hna]
    exact Complex.norm_mul_exp_arg_mul_I a
  have hne : (handleCoord (a, b)).1 ≠ 0 :=
    smul_ne_zero (farFactor_pos h' hN).ne' (by simpa using ha)
  have hnorm : ∀ t : ℝ, Complex.normSq (t • Complex.exp (Complex.arg a * Complex.I)) = t ^ 2 :=
    fun t => by
      rw [← Complex.sq_norm, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        sq_abs]
  have hnormb : ∀ t : ℝ, Complex.normSq (t • b) = t ^ 2 * Complex.normSq b := fun t => by
    rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]
  have hconj : ((‖a‖ : ℂ)⁻¹ * a) * conj a = (‖a‖ : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have e1 : stretchCoord (((2 - ‖a‖) * widthFst (Complex.normSq b)) •
      Complex.exp (Complex.arg a * Complex.I)) = (handleCoord (a, b)).1⁻¹ := by
    set t := (2 - ‖a‖) * widthFst (Complex.normSq b) with ht
    have ht0 : 0 < t := mul_pos hs hwF
    refine eq_inv_of_mul_eq_one_left ?_
    rw [handleCoord, farFactor, hb, stretchCoord, hnorm, ← ht, stretchLength, smul_smul,
      smul_mul_smul_comm, hexp, hconj, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, Complex.ofReal_inj]
    have hane : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    field_simp
  have e2 : stretchCoord (((2 - ‖a‖) * widthSnd (Complex.normSq b)) • b) =
      (handleCoord (a, b)).2 := by
    rw [handleCoord, nearFactor, hb, stretchCoord, hnormb, smul_smul, mul_comm]
  refine ⟨hne, ?_, ?_⟩
  · rw [Kirby.collarMap, complexCoords_smul, complexCoords_modelTube_zero, stretchPair]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_smul]
    rw [e1, e2]
  · rw [Kirby.collarMap, complexCoords_smul, complexCoords_modelTube_one, stretchPair]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_smul]
    rw [e1, e2]

end Lasagna.SphereSquare.Handlebody
