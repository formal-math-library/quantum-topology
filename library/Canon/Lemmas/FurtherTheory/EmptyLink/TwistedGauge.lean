/-
A gauge in which a connection of Sobolev class is as regular as its curvature.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.TwiceDifferentiable
import Canon.Lemmas.FurtherTheory.EmptyLink.TwistedSystem

/-!
# The gauge of the eigenfunctions of the twisted Dirac operator

On a closed framed three-manifold let `b` be an imaginary quaternionic one-form of class `L²_k`,
`4 ≤ k`.  A finite sum of eigenfunctions of the Dirac operator twisted by `b` has no zeros, and its
normalised inverse is a gauge transformation in which `b` becomes smooth as soon as its curvature
keeps pace with its regularity.

* `FurtherTheory.EmptyLink.exists_gauge`: the gauge transformation.
-/

open Set MeasureTheory Module Manifold Manifold.FrameHodge InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {b : Form M} {k : ℕ}

/-- **Eigenfunctions of class `C²`** of the twisted Dirac operator whose sum has no zeros. -/
theorem exists_classical_eigenfunctions (hk : 4 ≤ k) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a))
    (hre : ∀ a x, (b a x).re = 0) (hbk : ∀ a, MemFrameL2Sobolev e.isFrame k (b a)) :
    ∃ (n : ℕ) (q : Fin n → M → ℍ[ℝ]) (μ : Fin n → ℝ),
      (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 (q a)) ∧
      (∀ a, MemFrameL2Sobolev e.isFrame (k + 1) (q a)) ∧
      (∀ a x, twistedDiracAt e.isFrame b x (q a x, fun i => e.deriv i (q a) x) = μ a • q a x) ∧
      ∀ x, ∑ a, q a x ≠ 0 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  obtain ⟨n, J, μ, f, hJ, hf, hf1⟩ := exists_eigenfunctions hE (by omega)
    (fun a => (hb a).continuous) hre hbk (ε := 1) one_pos
  have hJk : ∀ a, MemFrameL2Sobolev e.isFrame (k + 1) fun x => ((J a).1 x).1 := fun a =>
    memFrameL2Sobolev_succ_of_twistedDirac hE (by omega) hbk le_rfl (μ a) (J a)
      (memFrameL2Sobolev_zero e.isFrame k) ((hJ a).mono fun x hx => by rw [hx, zero_add])
  choose q hq hqe using fun a => exists_contMDiff_ae_eq_of_memFrameL2Sobolev e.isFrame 2
    (memFrameL2Sobolev_mono (show finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 2 ≤ k + 1 by omega)
      (hJk a))
  have hq2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 (q a) := hq
  have hqd := fun a i => (contMDiff_deriv_of_two (e := e) (hq2 a) i).continuous
  refine ⟨n, q, μ, hq2, fun a => (hJk a).congr_ae (hqe a), fun a => ?_, fun x h0 => ?_⟩
  · have hc : Continuous fun x =>
        twistedDiracAt e.isFrame b x (q a x, fun i => e.deriv i (q a) x) :=
      continuous_finsetSum _ fun i _ => (unitMul i).continuous.comp
        (((hqd a i).sub ((hq2 a).continuous.mul (hb i).continuous)).add
          (((continuous_frameDivergence e.isFrame i).div_const 2).smul (hq2 a).continuous))
    refine congrFun ((hc.ae_eq_iff_eq (frameVolume e.toFun)
      ((hq2 a).continuous.const_smul (μ a))).1 ?_)
    have hd : ∀ i, (fun x => ((J a).1 x).2 i) =ᵐ[frameVolume e.toFun] e.deriv i (q a) := fun i =>
      (((J a).2 i).congr (hqe a) (ae_eq_refl _)).ae_eq
        (isWeakFrameDeriv_frameDeriv e.isFrame i ((hq2 a).of_le (by norm_num)))
    filter_upwards [hJ a, hqe a, ae_all_iff.2 hd] with x h1 h2 h3
    rw [Pi.smul_apply, ← h2, ← h1]
    exact congrArg _ (Prod.ext rfl (funext fun i => (h3 i).symm))
  · have hs : ⇑f = fun x => ∑ a, q a x := (f.continuous.ae_eq_iff_eq (frameVolume e.toFun)
      (continuous_finsetSum _ fun a _ => (hq2 a).continuous)).1 (by
        filter_upwards [hf, ae_all_iff.2 hqe] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun a _ => h2 a)
    have h1 := hf1 x
    rw [congrFun hs x, h0, zero_sub, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1

variable {n : ℕ} {q : Fin n → M → ℍ[ℝ]} {μ : Fin n → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The quotients of the eigenfunctions by their sum are eigenfunctions for the transform of the
one-form by the inverse of the sum. -/
theorem twistedDiracAt_mul_inv (hq : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 (q a))
    (hμ : ∀ a x, twistedDiracAt e.isFrame b x (q a x, fun i => e.deriv i (q a) x) = μ a • q a x)
    {r : M → ℍ[ℝ]} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 r) (hr0 : ∀ x, r x ≠ 0) (a : Fin n) (x : M) :
    twistedDiracAt e.isFrame (gaugeTransform e r b) x
      (q a x * r x, fun i => e.deriv i (fun y => q a y * r y) x) = μ a • (q a x * r x) := by
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x := fun hf => (hf x).mdifferentiableAt two_ne_zero
  rw [← smul_mul_assoc, ← hμ a x, twistedDiracAt, twistedDiracAt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitMul_apply, unitMul_apply, mul_assoc (unit i)]
  refine congrArg (unit i * ·) ?_
  dsimp only
  rw [e.deriv_fun_mul i (hd (hq a)) (hd hr), gaugeTransform]
  simp only [mul_add, add_mul, sub_mul, mul_assoc, mul_inv_cancel_left₀ (hr0 x), smul_mul_assoc]
  abel

/-- Products of continuous functions of class `L²_l`. -/
theorem memFrameL2Sobolev_mul_of_continuous {l : ℕ} {f h : M → ℍ[ℝ]} (hfc : Continuous f)
    (hhc : Continuous h) (hf : MemFrameL2Sobolev e.isFrame l f)
    (hh : MemFrameL2Sobolev e.isFrame l h) : MemFrameL2Sobolev e.isFrame l fun x => f x * h x := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hhc.continuousOn
  exact memFrameL2Sobolev_bilin_of_bounds (by simp) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
    (ae_of_all _ fun x => hC x (mem_univ x)) hh (ae_of_all _ fun x => hC' x (mem_univ x))

/-- A function of class `C¹` is of class `L²_{l+1}` if its derivatives along the frame are of class
`L²_l` whenever it is itself. -/
theorem memFrameL2Sobolev_of_deriv {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 f) {m : ℕ}
    (h : ∀ l ≤ m, MemFrameL2Sobolev e.isFrame l f →
      ∀ i, MemFrameL2Sobolev e.isFrame l (e.deriv i f)) :
    MemFrameL2Sobolev e.isFrame (m + 1) f := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hf2 : MemLp f 2 (frameVolume e.toFun) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  suffices H : ∀ l ≤ m + 1, MemFrameL2Sobolev e.isFrame l f from H _ le_rfl
  intro l
  induction l with
  | zero => exact fun _ => hf2
  | succ l ih => exact fun hl => ⟨hf2, _, fun i => ⟨isWeakFrameDeriv_frameDeriv e.isFrame i hf,
      h l (by omega) (ih (by omega)) i⟩⟩

/-- The inverse of a function of class `C²` and `L²_{k+1}` without zeros. -/
theorem memFrameL2Sobolev_inv {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 q)
    (h0 : ∀ x, q x ≠ 0) (hqk : MemFrameL2Sobolev e.isFrame (k + 1) q) :
    MemFrameL2Sobolev e.isFrame (k + 1) fun x => (q x)⁻¹ := by
  have hq1 := hq.of_le (m := 1) (by norm_num)
  have hi := contMDiff_inv_of_ne_zero hq1 h0
  refine memFrameL2Sobolev_of_deriv hi fun l hl hil i => ?_
  have hd := (contMDiff_deriv_of_two (e := e) hq i).continuous
  have hdl : MemFrameL2Sobolev e.isFrame l (e.deriv i q) := memFrameL2Sobolev_mono hl
    (hqk.of_isWeakFrameDeriv (isWeakFrameDeriv_frameDeriv e.isFrame i hq1))
  exact ((memFrameL2Sobolev_mul_of_continuous (hi.continuous.mul hd) hi.continuous
    (memFrameL2Sobolev_mul_of_continuous hi.continuous hd hil hdl) hil).const_smul (-1)).congr_ae
    (ae_of_all _ fun x => by
      rw [deriv_inv_of_ne_zero hq1 h0, neg_mul]
      exact neg_one_smul ℝ _)

/-- The transform of a form of class `L²_k`. -/
theorem memFrameL2Sobolev_gaugeTransform {r : M → ℍ[ℝ]} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 r)
    (h0 : ∀ x, r x ≠ 0) (hrk : MemFrameL2Sobolev e.isFrame (k + 1) r)
    (hb : ∀ a, Continuous (b a)) (hbk : ∀ a, MemFrameL2Sobolev e.isFrame k (b a)) (i : Fin 3) :
    MemFrameL2Sobolev e.isFrame k (gaugeTransform e r b i) := by
  have hr1 := hr.of_le (m := 1) (by norm_num)
  have hi := (contMDiff_inv_of_ne_zero hr1 h0).continuous
  have hik := (memFrameL2Sobolev_inv hr h0 hrk).of_succ
  exact (memFrameL2Sobolev_mul_of_continuous (hi.mul (hb i)) hr.continuous
    (memFrameL2Sobolev_mul_of_continuous hi (hb i) hik (hbk i)) hrk.of_succ).add
    (memFrameL2Sobolev_mul_of_continuous hi (contMDiff_deriv_of_two (e := e) hr i).continuous hik
      (hrk.of_isWeakFrameDeriv (isWeakFrameDeriv_frameDeriv e.isFrame i hr1)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The transform of an imaginary form by a function to the unit quaternions is imaginary. -/
theorem re_gaugeTransform {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 g)
    (hg1 : ∀ x, ‖g x‖ = 1) (hre : ∀ a x, (b a x).re = 0) (i : Fin 3) (x : M) :
    (gaugeTransform e g b i x).re = 0 := by
  have hs : ∀ y, star (g y) * g y = 1 := fun y => by
    simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg1 y]
  have hi : (g x)⁻¹ = star (g x) := inv_eq_of_mul_eq_one_left (hs x)
  have hd := (hg x).mdifferentiableAt one_ne_zero
  have hsd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y)) x := by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    simp only [← hL]
    exact L.differentiableAt.mdifferentiableAt.comp x hd
  have h1 := e.deriv_fun_mul i hsd hd
  rw [funext hs, show e.deriv i (fun _ : M => (1 : ℍ[ℝ])) x = 0 from
    frameDeriv_fun_const e.toFun i 1 x, e.deriv_star i hd] at h1
  have h2 := congrArg QuaternionAlgebra.re h1
  have h3 : (star (e.deriv i g x) * g x).re = (star (g x) * e.deriv i g x).re := by
    rw [← Quaternion.re_star, star_mul, star_star]
  rw [Quaternion.re_zero, Quaternion.re_add, h3] at h2
  rw [gaugeTransform, hi, Quaternion.re_add, re_star_mul_mul (hs x), hre]
  linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The transforms by a function without zeros and by its normalisation differ by a real form. -/
theorem gaugeTransform_norm_inv_smul {r : M → ℍ[ℝ]} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 r)
    (h0 : ∀ x, r x ≠ 0) (i : Fin 3) (x : M) :
    ∃ s : ℝ, gaugeTransform e (fun y => ‖r y‖⁻¹ • r y) b i x = gaugeTransform e r b i x + s := by
  have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ‖r y‖⁻¹) x :=
    (((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).comp_contMDiffAt
      (hr x)).mdifferentiableAt one_ne_zero
  have hx := norm_ne_zero_iff.2 (h0 x)
  refine ⟨frameDeriv e.toFun i (fun y => ‖r y‖⁻¹) x * ‖r x‖, ?_⟩
  have hd : e.deriv i (fun y => ‖r y‖⁻¹ • r y) x =
      ‖r x‖⁻¹ • e.deriv i r x + frameDeriv e.toFun i (fun y => ‖r y‖⁻¹) x • r x :=
    frameDeriv_fun_smul e.toFun i hn ((hr x).mdifferentiableAt one_ne_zero)
  have h1 : ∀ t : ℝ, t • (1 : ℍ[ℝ]) = (t : ℍ[ℝ]) := fun t => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  rw [gaugeTransform, gaugeTransform, hd, smul_inv₀, inv_inv, ← h1]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, inv_mul_cancel₀ hx, one_smul,
    inv_mul_cancel₀ (h0 x), add_assoc]

/-- **A gauge adapted to the curvature.**  There is a gauge transformation of class `L²_{k+1}` which
makes the form `b` smooth, if the curvature of the transform is as regular as the transform. -/
theorem exists_gauge (hk : 4 ≤ k) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a))
    (hre : ∀ a x, (b a x).re = 0) (hbk : ∀ a, MemFrameL2Sobolev e.isFrame k (b a)) :
    ∃ g : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g ∧ (∀ x, ‖g x‖ = 1) ∧
      MemFrameL2Sobolev e.isFrame (k + 1) g ∧
      ((∀ m, k ≤ m → (∀ i, MemFrameL2Sobolev e.isFrame m (gaugeTransform e g b i)) →
        ∀ i, MemFrameL2Sobolev e.isFrame m (starCurvature e (gaugeTransform e g b) i)) →
        ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (gaugeTransform e g b i)) := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  obtain ⟨n, q, μ, hq, hqk, hμ, h0⟩ := exists_classical_eigenfunctions hk hb hre hbk
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 fun x => ∑ a, q a x := ContMDiff.sum fun a _ => hq a
  set r : M → ℍ[ℝ] := fun x => (∑ a, q a x)⁻¹
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 r := contMDiff_inv_of_ne_zero hs h0
  have hr0 : ∀ x, r x ≠ 0 := fun x => inv_ne_zero (h0 x)
  have hrk : MemFrameL2Sobolev e.isFrame (k + 1) r :=
    memFrameL2Sobolev_inv hs h0 (MemFrameL2Sobolev.sum _ fun a _ => hqk a)
  set g : M → ℍ[ℝ] := fun x => ‖r x‖⁻¹ • r x
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g := fun x => (((contDiffAt_norm ℝ (hr0 x)).inv
    (norm_ne_zero_iff.2 (hr0 x))).comp_contMDiffAt (hr x)).smul (hr x)
  have hg1 : ∀ x, ‖g x‖ = 1 := fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hr0 x))]
  have hg0 : ∀ x, g x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hg1 x])
  -- the transforms by `r` and by `g`
  set C := gaugeTransform e r b
  set A := gaugeTransform e g b
  have hCk := memFrameL2Sobolev_gaugeTransform hr hr0 hrk (fun a => (hb a).continuous) hbk
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.id ℝ ℍ[ℝ] - reCoord.smulRight (1 : ℍ[ℝ])
  have hAC : ∀ i, A i = fun x => L (C i x) := fun i => funext fun x => by
    obtain ⟨s, h1⟩ :=
      gaugeTransform_norm_inv_smul (e := e) (b := b) (hr.of_le (by norm_num)) hr0 i x
    have h2 := re_gaugeTransform (e := e) (hg.of_le (by norm_num)) hg1 hre i x
    have h3 : A i x = C i x + s := h1
    have h4 : (C i x).re = -s := by
      rw [show gaugeTransform e g b i x = A i x from rfl, h3, Quaternion.re_add,
        Quaternion.re_coe] at h2
      linarith
    simp [L, h3, reCoord_apply, h4, ← Quaternion.coe_mul_eq_smul]
  have hcurv : starCurvature e C = starCurvature e A := funext fun i => funext fun x => by
    rw [starCurvature_gaugeTransform_of_ne_zero hr hr0 hb,
      starCurvature_gaugeTransform_of_ne_zero hg hg0 hb]
    simp only [g]
    rw [smul_inv₀, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 (hr0 x))), one_smul]
  have hAm : ∀ m, (∀ i, MemFrameL2Sobolev e.isFrame m (C i)) →
      ∀ i, MemFrameL2Sobolev e.isFrame m (A i) := fun m h i => by
    rw [hAC]
    exact (h i).clm_comp L
  refine ⟨g, hg, hg1, ?_, fun hK i => ?_⟩
  · refine memFrameL2Sobolev_of_deriv (hg.of_le (by norm_num)) fun l hl hgl i => ?_
    have hAi := memFrameL2Sobolev_mono hl (hAm k hCk i)
    exact ((memFrameL2Sobolev_mul_of_continuous hg.continuous
      (contMDiff_gaugeTransform hg hg0 hb i).continuous hgl hAi).add
      ((memFrameL2Sobolev_mul_of_continuous (hb i).continuous hg.continuous
        (memFrameL2Sobolev_mono hl (hbk i)) hgl).const_smul (-1))).congr_ae (ae_of_all _ fun x => by
          show g x * gaugeTransform e g b i x + (-1 : ℝ) • (b i x * g x) = e.deriv i g x
          rw [gaugeTransform, mul_add, mul_assoc, mul_inv_cancel_left₀ (hg0 x),
            mul_inv_cancel_left₀ (hg0 x), neg_one_smul, add_neg_cancel_comm])
  · have h1 := memFrameL2Sobolev_of_system (by omega) (contMDiff_gaugeTransform hr hr0 hb)
      (fun a => (contMDiff_mul_quaternion (hq a) hr).of_le (by norm_num))
      (fun a x => twistedDiracAt_mul_inv hq hμ hr hr0 a x)
      (fun x => by rw [← Finset.sum_mul]; exact mul_inv_cancel₀ (h0 x)) hCk
      (fun a => memFrameL2Sobolev_mul_of_continuous (hq a).continuous hr.continuous (hqk a).of_succ
        hrk.of_succ) (fun m hm hC => by rw [hcurv]; exact hK m hm (hAm m hC))
    obtain ⟨f, hf, hfe⟩ := SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev
      e.isFrame fun m => hAm m (h1 m) i
    have : A i = f := ((contMDiff_gaugeTransform hg hg0 hb i).continuous.ae_eq_iff_eq
      (frameVolume e.toFun) hf.continuous).1 hfe
    change ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)
    rw [this]
    exact hf

end FurtherTheory.EmptyLink
