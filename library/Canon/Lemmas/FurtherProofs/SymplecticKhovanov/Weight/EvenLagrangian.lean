/-
Shifted resolutions and products with lines have even functions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenResolutions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FlowGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFlow

/-!
# Lagrangian submanifolds over planes with even functions

The two submanifolds of which we compare strips over planes are the product of a submanifold with
lines and a shifted resolution.  Both are graded, both consist of parts of rays far out in each
plane, and both have an even function.  The shift is the flow of a function of `x - y`.

## Main definitions

* `SymplecticKhovanov.IsEvenLagrangian Y η V e r`: the submanifold `V` over planes has an even
  function.
* `SymplecticKhovanov.scaledShift s t`: the shift of the planes, scaled by `s`.

## Main results

* `SymplecticKhovanov.exists_isLevelFlow_scaledShift`: the shift is a Hamiltonian flow.
* `SymplecticKhovanov.IsResolution.exists_isEvenLagrangian`: shifted resolutions.
* `SymplecticKhovanov.isEvenLagrangian_withLines`: products with lines.
-/

open EmbeddedKahler Filter Function SeidelSmith Set Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The closed graded Lagrangian submanifold `V` of the product of `Y` with the planes consists,
from the distance `r` on, of parts of rays with `e ζ ^ 2` real, and it has an even function. -/
structure IsEvenLagrangian (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (V : Set (PlaneSpace E N))
    (e : ℂ) (r : ℝ) : Prop where
  exists_isGradedLagrangian : ∃ θ, IsGradedLagrangian (overPlanes Y N) (planeVolume N η) V θ
  isClosed : IsClosed V
  isBounded : Bornology.IsBounded (WithLp.fst '' V)
  isConical : IsConical V r
  im_eq_zero : ∀ p ∈ V, ∀ k, r ≤ ‖p.snd k‖ → (e * (p.snd k) ^ 2).im = 0
  hasEvenFunction : HasEvenFunction V

/-- A larger distance will do, too. -/
theorem IsEvenLagrangian.mono {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {V : Set (PlaneSpace E N)}
    {e : ℂ} {r r' : ℝ} (h : IsEvenLagrangian Y η V e r) (hr : r ≤ r') :
    IsEvenLagrangian Y η V e r' where
  __ := h
  isConical p hp k hk c hc := h.isConical p hp k (hr.trans hk) c (hr.trans hc)
  im_eq_zero p hp k hk := h.im_eq_zero p hp k (hr.trans hk)

/-- The speed of the shift at the points `x + iy` of a plane with `x - y = u`. -/
def shiftSpeed (s u : ℝ) : ℝ := s * Real.smoothTransition (9 - (u / s) ^ 2)

/-- The shift of the planes along the diagonals, scaled by `s`. -/
def scaledShift (s t : ℝ) (p : PlaneSpace E N) : PlaneSpace E N :=
  planePoint p.fst fun k =>
    p.snd k - (t * shiftSpeed s ((p.snd k).re - (p.snd k).im) : ℝ) * (1 + Complex.I)

/-- The scaled shift on the product with scaled planes. -/
theorem planesEmbedding_shiftPlanes {M : Type*} {s : ℝ} (hs : s ≠ 0) (ι : M → E) (t : ℝ)
    (p : M × (Fin N → ℂ)) :
    planesEmbedding s N ι (shiftPlanes t p) = scaledShift s t (planesEmbedding s N ι p) := by
  refine congrArg (planePoint (ι p.1)) (funext fun k => ?_)
  change s • diagonalShift t (p.2 k) = s • p.2 k -
    (t * shiftSpeed s ((s • p.2 k).re - (s • p.2 k).im) : ℝ) * (1 + Complex.I)
  rw [diagonalShift, shiftSpeed, Complex.smul_re, Complex.smul_im, ← smul_sub, smul_eq_mul,
    mul_div_cancel_left₀ _ hs, smul_sub, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

variable [FiniteDimensional ℂ E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : E → W}

/-- **The shift is a Hamiltonian flow.** -/
theorem exists_isLevelFlow_scaledShift (hG : Differentiable ℂ G) (s : ℝ) (Y : Set E) :
    ∃ H, ContDiff ℝ ∞ H ∧ IsLevelFlow (fun p : PlaneSpace E N => G p.fst) (overPlanes Y N) H
      fun q => scaledShift s q.1 q.2 := by
  have hφ : ContDiff ℝ ∞ (shiftSpeed s) := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const s).pow 2)))
  have h1 (u : ℝ) : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, shiftSpeed s x) (shiftSpeed s u) u :=
    (hφ.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  let q : ℂ → ℝ := fun ζ => ∫ x in (0 : ℝ)..ζ.re - ζ.im, shiftSpeed s x
  have hq : ContDiff ℝ ∞ q := (contDiff_infty_iff_deriv.2 ⟨fun u => (h1 u).differentiableAt, by
    rwa [funext fun u => (h1 u).deriv]⟩ : ContDiff ℝ ∞ fun u => ∫ x in (0 : ℝ)..u, shiftSpeed s
      x).comp (Complex.reCLM - Complex.imCLM).contDiff
  have hq' (ζ v : ℂ) : fderiv ℝ q ζ v = shiftSpeed s (ζ.re - ζ.im) * (v.re - v.im) :=
    DFunLike.congr_fun ((h1 _).comp_hasFDerivAt ζ
      (Complex.reCLM - Complex.imCLM).hasFDerivAt).fderiv v
  let X : PlaneSpace E N → PlaneSpace E N := fun p =>
    planePoint 0 fun k => -(shiftSpeed s ((p.snd k).re - (p.snd k).im) : ℂ) * (1 + Complex.I)
  have hX (t : ℝ) (p : PlaneSpace E N) : scaledShift s t p = p + t • X p := by
    refine congrArg₂ planePoint (x := p.fst) (x' := p.fst + t • 0) (by simp)
      (y' := (p.snd : Fin N → ℂ) + t • fun k => -(shiftSpeed s ((p.snd k).re - (p.snd k).im) : ℂ) *
        (1 + Complex.I)) (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hc : ContDiff ℝ ∞ fun q : ℝ × PlaneSpace E N => scaledShift s q.1 q.2 := by
    have h2 (k : Fin N) : ContDiff ℝ ∞ fun q : ℝ × PlaneSpace E N => q.2.snd k :=
      (contDiff_pi.1 contDiff_planeSnd k).comp contDiff_snd
    exact contDiff_planePoint (contDiff_planeFst.comp contDiff_snd) (contDiff_pi.2 fun k =>
      (h2 k).sub ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (hφ.comp
        ((Complex.reCLM - Complex.imCLM).contDiff.comp (h2 k))))).mul contDiff_const))
  refine ⟨planeSum q, contDiff_planeSum hq, hc, fun p => by rw [hX, zero_smul, add_zero],
    fun t u p => ?_, fun _ _ => rfl, fun p _ => ?_⟩
  · have h2 : X (scaledShift s u p) = X p := by
      refine congrArg (planePoint 0) (funext fun k => ?_)
      have h2 : ((scaledShift s u p).snd k).re - ((scaledShift s u p).snd k).im =
          (p.snd k).re - (p.snd k).im := by
        change (p.snd k - _ * (1 + Complex.I)).re - (p.snd k - _ * (1 + Complex.I)).im = _
        simp
      rw [h2]
    rw [hX t, h2, hX u, hX, add_smul, add_assoc, add_comm (t • X p)]
  · have h2 := (hc.differentiable (by simp) (0, p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (X p)).const_add p
    rw [one_smul] at h3
    refine (h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => hX t p))).trans
      (eq_hamiltonianField ((fderiv_comp_fst hG _ _).trans (map_zero _)) fun w _ => ?_)
    rw [fderiv_planeSum (hq.differentiable (by simp)), WithLp.prod_inner_apply, PiLp.inner_apply,
      Complex.add_im, Complex.im_sum, show (X p).ofLp.1 = 0 from rfl, inner_zero_left,
      Complex.zero_im, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : (X p).snd k =
        -(shiftSpeed s ((p.snd k).re - (p.snd k).im) : ℂ) * (1 + Complex.I) := rfl
    simp [hq', h4]
    ring

variable [FiniteDimensional ℂ W] {M : Type*} {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {Y K T : Set E} {a g : E → ℝ} {L : (Fin N → Bool) → Set E} {b : (Fin N → Bool) → E → ℝ}
  {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}

/-- **Shifted resolutions** have even functions. -/
theorem IsResolution.exists_isEvenLagrangian (h : IsResolution (range ι) η K a L b V θ r)
    (hY : IsRegularFibre G (range ι)) (hd : Module.finrank ℂ E = d + Module.finrank ℂ W)
    (hη : IsVolumeFormOn (range ι) η) (hf : HasEvenFunction V) :
    ∃ r', IsEvenLagrangian (range ι) η (planesEmbedding (2 * r) N ι ''
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V))) 1 r' := by
  have hr := h.pos
  set s := 2 * r with hsr
  have hs0 : 0 < s := by positivity
  have hs : s ≠ 0 := hs0.ne'
  obtain ⟨H, hH, hΦ⟩ := exists_isLevelFlow_scaledShift (N := N) hY.differentiable s (range ι)
  have hV' : planesEmbedding s N ι '' (shiftPlanes 1 '' (planesEmbedding s N ι ⁻¹' V)) =
      scaledShift s 1 '' V := by
    simp_rw [image_image, planesEmbedding_shiftPlanes hs]
    rw [← image_image (scaledShift s 1) (planesEmbedding s N ι), image_preimage_eq_of_subset]
    rw [range_planesEmbedding hs]
    exact h.isGradedLagrangian.1
  have hinv (t : ℝ) (p : PlaneSpace E N) : scaledShift s (-t) (scaledShift s t p) = p := by
    have h1 := hΦ.add (-t) t p
    rw [neg_add_cancel, hΦ.zero] at h1
    exact h1.symm
  have hc (t : ℝ) : ContDiff ℝ ∞ (scaledShift s t : PlaneSpace E N → PlaneSpace E N) :=
    hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- far out the points do not move
  have h1 : ∀ q ∈ V, ∀ k, 3 * s ≤ ‖q.snd k‖ → (scaledShift s 1 q).snd k = q.snd k :=
    fun q hq k hk => by
      have h1 : 9 - (((q.snd k).re - (q.snd k).im) / s) ^ 2 ≤ 0 := by
        have h1 : ‖q.snd k‖ ^ 2 = ((q.snd k).re - (q.snd k).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          rcases h.mem_axes q hq k (by linarith) with h2 | h2 <;> rw [h2] <;> ring
        rw [div_pow, ← h1, sub_nonpos, le_div_iff₀ (by positivity)]
        exact (by ring : (9 : ℝ) * s ^ 2 = (3 * s) ^ 2).trans_le
          (pow_le_pow_left₀ (by positivity) hk 2)
      change q.snd k - (1 * shiftSpeed s ((q.snd k).re - (q.snd k).im) : ℝ) * (1 + Complex.I) = _
      rw [shiftSpeed, Real.smoothTransition.zero_of_nonpos h1]
      simp
  have h2 (q : PlaneSpace E N) (k) : ‖(scaledShift s 1 q).snd k‖ ≤ ‖q.snd k‖ + 2 * s := by
    refine (norm_sub_le (q.snd k) _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, one_mul, mul_comm]
    refine mul_le_mul ((norm_add_le _ _).trans_eq (by norm_num)) ?_ (norm_nonneg _) two_pos.le
    rw [shiftSpeed, norm_mul, Real.norm_of_nonneg hs0.le,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right hs0.le (Real.smoothTransition.le_one _)
  have h3 : ∀ q ∈ V, ∀ k, 5 * s ≤ ‖(scaledShift s 1 q).snd k‖ →
      3 * s ≤ ‖q.snd k‖ ∧ (scaledShift s 1 q).snd k = q.snd k := fun q hq k hk =>
    have h3 : 3 * s ≤ ‖q.snd k‖ := by linarith [h2 q k]
    ⟨h3, h1 q hq k h3⟩
  have h4 : ∀ q ∈ V, ∀ k, 3 * s ≤ ‖q.snd k‖ → ∀ c : ℝ, 3 * s ≤ ‖c * q.snd k‖ →
      planePoint q.fst (update q.snd k (c * q.snd k)) ∈ V ∧
      scaledShift s 1 (planePoint q.fst (update q.snd k (c * q.snd k))) =
        planePoint q.fst (update (scaledShift s 1 q).snd k (c * q.snd k)) :=
    fun q hq k hk c hck => by
      have h5 := h.update_mem q hq k (by linarith) c (by linarith)
      refine ⟨h5, congrArg (planePoint q.fst) (funext fun j => ?_)⟩
      rcases eq_or_ne j k with rfl | hj
      · have h6 : (planePoint q.fst (update q.snd j (c * q.snd j))).snd j = c * q.snd j :=
          update_self ..
        rw [update_self]
        exact (h1 _ h5 j (h6.symm ▸ hck)).trans h6
      · have h6 : (planePoint q.fst (update q.snd k (c * q.snd k))).snd j = q.snd j :=
          update_of_ne hj ..
        rw [h6, update_of_ne hj]
        rfl
  rw [hV']
  refine ⟨5 * s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : Module.finrank ℂ (PlaneSpace E N) = d + N + Module.finrank ℂ W := by
      rw [(WithLp.linearEquiv 2 ℂ (E × EuclideanSpace ℂ (Fin N))).finrank_eq, Module.finrank_prod,
        finrank_euclideanSpace_fin, hd, add_right_comm]
    obtain ⟨Θ, -, -, hΘ⟩ := hΦ.exists_isGradedLagrangian_image (hY.overPlanes N) h5 hH
      (isVolumeFormOn_planeVolume hη) h.isGradedLagrangian h.isClosed
    exact ⟨_, hΘ 1 (right_mem_Icc.2 zero_le_one)⟩
  · rw [image_eq_preimage_of_inverse (hinv 1) fun p => by simpa using hinv (-1) p]
    exact h.isClosed.preimage (hc (-1)).continuous
  · rw [image_image]
    exact h.isBounded
  · rintro _ ⟨q, hq, rfl⟩ k hk c hck
    obtain ⟨h5, h6⟩ := h3 q hq k hk
    rw [h6] at hck ⊢
    obtain ⟨h7, h8⟩ := h4 q hq k h5 c (by linarith)
    exact ⟨_, h7, h8⟩
  · rintro _ ⟨q, hq, rfl⟩ k hk
    obtain ⟨h5, h6⟩ := h3 q hq k hk
    rw [h6, one_mul, sq, Complex.mul_im]
    rcases h.mem_axes q hq k (by linarith) with h7 | h7 <;> rw [h7] <;> ring
  · obtain ⟨f, P, i, hf, r₁, C, hC⟩ := hf
    have h0 := hf.image (hc 1) (hc (-1)) fun y _ => hinv 1 y
    refine ⟨_, _, _, h0, 5 * s + |r₁|, C + N * (25 * s ^ 2) / 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rw [comp_apply, hinv]
      have h5 : |‖(scaledShift s 1 q).snd‖ ^ 2 - ‖q.snd‖ ^ 2| ≤ N * (25 * s ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (25 * s ^ 2)
          fun k _ => ?_).trans_eq (by simp))
        rcases le_total (3 * s) ‖q.snd k‖ with h5 | h5
        · rw [h1 q hq k h5, sub_self, abs_zero]
          positivity
        · have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
          have h7 := pow_le_pow_left₀ (norm_nonneg _) ((h2 q k).trans (add_le_add_left h5 _)) 2
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg ‖q.snd k‖, sq_nonneg ‖(scaledShift s 1 q).snd k‖]
      have h6 := abs_le.1 (hC q hq).1
      rw [abs_le] at h5 ⊢
      constructor <;> linarith
    · obtain ⟨h5, h6⟩ := h3 q hq k (by linarith [abs_nonneg r₁])
      refine (hasDerivAt_ray (h0.contDiff.differentiable (by simp) _) k).unique ?_
      rw [h6] at hk ⊢
      have h7 := hasDerivAt_ray (hf.contDiff.differentiable (by simp) q) k
      rw [(hC q hq).2 k (by linarith [le_abs_self r₁])] at h7
      refine h7.congr_of_eventuallyEq ?_
      have h8 : Tendsto (fun c : ℝ => ‖c * q.snd k‖) (𝓝 1) (𝓝 ‖q.snd k‖) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [h8.eventually_const_lt (show 3 * s < ‖q.snd k‖ by
        linarith [abs_nonneg r₁])] with c hck
      exact congrArg f ((congrArg (scaledShift s (-1)) (h4 q hq k h5 c hck.le).2.symm).trans
        (hinv 1 _))

/-- **Products with lines** have even functions. -/
theorem isEvenLagrangian_withLines {n : ℕ} (hT : IsGradedLagrangian Y η T g) (hTc : IsCompact T)
    (hS : IsSpherePower n T) : IsEvenLagrangian Y η (withLines N T) Complex.I 0 where
  exists_isGradedLagrangian := ⟨_, isGradedLagrangian_withLines hT⟩
  isClosed := (hTc.isClosed.preimage (by fun_prop)).inter
    (isClosed_antidiagonal.preimage (by fun_prop))
  isBounded := hTc.isBounded.subset (image_subset_iff.2 fun _ hp => hp.1)
  isConical p hp k _ c _ := ⟨hp.1, fun j => by
    change (update p.snd k (c * p.snd k) j).re + (update p.snd k (c * p.snd k) j).im = 0
    rcases eq_or_ne j k with rfl | h
    · rw [update_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add, hp.2 j, mul_zero]
    · rw [update_of_ne h, hp.2 j]⟩
  im_eq_zero p hp k _ := by
    have h : (p.snd k).re + (p.snd k).im = 0 := hp.2 k
    rw [Complex.I_mul_im, sq, Complex.mul_re]
    linear_combination ((p.snd k).re - (p.snd k).im) * h
  hasEvenFunction := hS.hasEvenFunction_withLines N

end SymplecticKhovanov
