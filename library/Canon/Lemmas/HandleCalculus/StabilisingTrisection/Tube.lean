/-
A tube around the torus of the genus-one trisection of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Slice

/-!
# The tube around the torus

In `S⁴ ⊆ ℂ × ℂ × ℝ` let `Σ` be the torus of the points `(z, u, 0)` with `|u| = 1/4`.  A point near
`Σ` is given by the angles of `z` and `u` and by the complex number `transverse (u, h)`, the
Cayley transform of `|u| + i h`, which vanishes on the circle and has the angle of `bipolar`.

* `HandleCalculus.Stabilising.tubeDiffeo m m'`: these coordinates as a partial diffeomorphism.
-/

open Set Metric Complex
open scoped Real ContDiff Manifold Topology
open Trisection.SphereTrisection (S4)

noncomputable section

namespace HandleCalculus.Stabilising

/-- The squared distance of `|u| + i h` from `-1/4`. -/
def farDist (x : ℂ × ℝ) : ℝ := (‖x.1‖ + core) ^ 2 + x.2 ^ 2

/-- The coordinate transverse to the circle. -/
def transverse (x : ℂ × ℝ) : ℂ := (farDist x)⁻¹ • bipolar x

/-- The point of space with the angle `γ` around the circle and the transverse coordinate `W`. -/
def tubeSpace (γ : ℝ) (W : ℂ) : ℂ × ℝ :=
  ((core * (1 - normSq W) / normSq (1 - W)) • dirPoint γ, core * (2 * W.im) / normSq (1 - W))

/-- The point near the torus with the given coordinates. -/
def tubeVal (q : ℝ × ℝ × ℂ) : E5 :=
  assemble (√(1 - heightSq (tubeSpace q.2.1 q.2.2)) • dirPoint q.1) (tubeSpace q.2.1 q.2.2)

theorem farDist_pos (x : ℂ × ℝ) : 0 < farDist x := by
  have := core_pos
  unfold farDist
  positivity

theorem normSq_one_sub_pos {W : ℂ} (hW : ‖W‖ < 1) : 0 < normSq (1 - W) :=
  normSq_pos.2 (sub_ne_zero.2 fun h => by simp [← h] at hW)

theorem norm_tubeSpace_fst {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1) :
    ‖(tubeSpace γ W).1‖ = core * (1 - normSq W) / normSq (1 - W) := by
  rw [tubeSpace, norm_smul, norm_dirPoint, mul_one, Real.norm_of_nonneg]
  have h : normSq W < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg W]
  exact div_nonneg (mul_nonneg core_pos.le (by linarith)) (normSq_nonneg _)

theorem bipolar_tubeSpace {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1) :
    bipolar (tubeSpace γ W) = (4 * core ^ 2 / normSq (1 - W)) • W ∧
      farDist (tubeSpace γ W) = 4 * core ^ 2 / normSq (1 - W) := by
  have hN := (normSq_one_sub_pos hW).ne'
  have hn := norm_tubeSpace_fst (γ := γ) hW
  have e : normSq (1 - W) = (1 - W.re) ^ 2 + W.im ^ 2 := by simp [normSq_apply]; ring
  have e' : normSq W = W.re ^ 2 + W.im ^ 2 := by simp [normSq_apply]; ring
  refine ⟨Complex.ext ?_ ?_, ?_⟩
  · simp only [bipolar, heightSq, hn, Complex.smul_re, smul_eq_mul]
    simp only [tubeSpace, e, e'] at hN ⊢
    field_simp
    ring
  · simp only [bipolar, tubeSpace, Complex.smul_im, smul_eq_mul]
    field_simp
    ring
  · simp only [farDist, hn]
    simp only [tubeSpace, e, e'] at hN ⊢
    field_simp
    ring

theorem transverse_tubeSpace {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1) :
    transverse (tubeSpace γ W) = W := by
  obtain ⟨h1, h2⟩ := bipolar_tubeSpace (γ := γ) hW
  rw [transverse, h1, h2, smul_smul, inv_mul_cancel₀, one_smul]
  exact div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 core_ne_zero))
    (normSq_one_sub_pos hW).ne'

theorem heightSq_tubeSpace_lt {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1 / 2) :
    heightSq (tubeSpace γ W) < 1 := by
  have hN := normSq_one_sub_pos (W := W) (by linarith)
  have h := congrArg Complex.re (bipolar_tubeSpace (γ := γ) (W := W) (by linarith)).1
  simp only [bipolar, Complex.smul_re, smul_eq_mul] at h
  have h' : heightSq (tubeSpace γ W) =
      core ^ 2 * (normSq (1 - W) + 4 * W.re) / normSq (1 - W) := by
    field_simp at h ⊢
    linarith
  rw [h', div_lt_one hN]
  have h2 : W.re < 1 / 2 := W.re_le_norm.trans_lt hW
  have h3 : (1 - W.re) ^ 2 ≤ normSq (1 - W) := by simp [normSq_apply]; nlinarith
  simp only [core]
  nlinarith

theorem tubeSpace_transverse (γ : ℝ) (x : ℂ × ℝ)
    (hγ : ‖x.1‖ • dirPoint γ = x.1) : tubeSpace γ (transverse x) = x := by
  have hM := farDist_pos x
  have hsq := norm_bipolar_sq x
  have hb : normSq (bipolar x) = ‖bipolar x‖ ^ 2 := (Complex.sq_norm _).symm
  have e1 : 1 - normSq (transverse x) = 4 * core * ‖x.1‖ / farDist x := by
    rw [transverse, real_smul, map_mul, normSq_ofReal, hb, hsq]
    simp only [heightSq, farDist] at hM ⊢
    field_simp
    ring
  have e2 : normSq (1 - transverse x) = 4 * core ^ 2 / farDist x := by
    simp only [normSq_apply, transverse, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, bipolar, heightSq]
    simp only [farDist] at hM ⊢
    field_simp
    ring
  have hc := core_ne_zero
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [← hγ]
    rw [tubeSpace, e1, e2]
    field_simp
  · rw [tubeSpace, e2]
    simp only [transverse, bipolar, Complex.smul_im, smul_eq_mul]
    field_simp
    ring

theorem tubeVal_mem {q : ℝ × ℝ × ℂ} (hW : ‖q.2.2‖ < 1 / 2) : ‖tubeVal q‖ = 1 := by
  rw [tubeVal, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_assemble_sq, norm_smul,
    norm_dirPoint, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith [heightSq_tubeSpace_lt (γ := q.2.1) hW])]
  ring

/-- The point of the sphere with given coordinates near the torus. -/
def tubePoint (q : ℝ × ℝ × ℂ) : S4 := Schoenflies.sphereRetraction 4 (tubeVal q)

theorem coe_tubePoint {q : ℝ × ℝ × ℂ} (hW : ‖q.2.2‖ < 1 / 2) :
    (tubePoint q : E5) = tubeVal q := by
  have hn := tubeVal_mem hW
  rw [tubePoint, Schoenflies.coe_sphereRetraction (fun h => by simp [h] at hn), hn, inv_one,
    one_smul]

theorem spaceCoord_tubePoint {q : ℝ × ℝ × ℂ} (hW : ‖q.2.2‖ < 1 / 2) :
    spaceCoord (tubePoint q : E5) = tubeSpace q.2.1 q.2.2 := by
  rw [coe_tubePoint hW, tubeVal, spaceCoord_assemble]

theorem contDiffAt_transverse {x : ℂ × ℝ} (hx : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ transverse x :=
  ((((contDiffAt_norm ℝ hx).comp x contDiffAt_fst).add contDiffAt_const).pow 2 |>.add
    (contDiffAt_snd.pow 2)).inv (farDist_pos x).ne' |>.smul contDiff_bipolar.contDiffAt

/-- The coordinates near the torus. -/
def tubeDiffeo (m m' : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) (ℝ × ℝ × ℂ) S4 ∞ where
  toFun := tubePoint
  invFun p := (angle m (zCoord (p : E5)), angle m' (spaceCoord (p : E5)).1,
    transverse (spaceCoord (p : E5)))
  source := Ioo (m - π) (m + π) ×ˢ Ioo (m' - π) (m' + π) ×ˢ ball 0 (1 / 2)
  target := {p | zCoord (p : E5) ∈ branchDomain m ∧
    (spaceCoord (p : E5)).1 ∈ branchDomain m' ∧
    transverse (spaceCoord (p : E5)) ∈ ball 0 (1 / 2)}
  map_source' q hq := by
    obtain ⟨hα, hγ, hW⟩ := hq
    rw [mem_ball_zero_iff] at hW
    have hW1 : ‖q.2.2‖ < 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [coe_tubePoint hW, tubeVal, zCoord_assemble]
      exact smul_dirPoint_mem_branchDomain
        (Real.sqrt_pos.2 (by linarith [heightSq_tubeSpace_lt (γ := q.2.1) hW])) hα
    · rw [spaceCoord_tubePoint hW]
      refine smul_dirPoint_mem_branchDomain (div_pos (mul_pos core_pos ?_)
        (normSq_one_sub_pos hW1)) hγ
      rw [sub_pos, ← Complex.sq_norm]
      nlinarith [norm_nonneg q.2.2]
    · rw [spaceCoord_tubePoint hW, transverse_tubeSpace hW1, mem_ball_zero_iff]
      exact hW
  map_target' p hp := ⟨angle_mem_Ioo hp.1, angle_mem_Ioo hp.2.1, hp.2.2⟩
  left_inv' q hq := by
    obtain ⟨hα, hγ, hW⟩ := hq
    rw [mem_ball_zero_iff] at hW
    have hW1 : ‖q.2.2‖ < 1 := by linarith
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [coe_tubePoint hW, tubeVal, zCoord_assemble]
      exact angle_smul_dirPoint
        (Real.sqrt_pos.2 (by linarith [heightSq_tubeSpace_lt (γ := q.2.1) hW]))
        (Ioo_subset_Ioc_self hα)
    · rw [spaceCoord_tubePoint hW]
      refine angle_smul_dirPoint (div_pos (mul_pos core_pos ?_)
        (normSq_one_sub_pos hW1)) (Ioo_subset_Ioc_self hγ)
      rw [sub_pos, ← Complex.sq_norm]
      nlinarith [norm_nonneg q.2.2]
    · rw [spaceCoord_tubePoint hW, transverse_tubeSpace hW1]
  right_inv' p hp := by
    have hW := mem_ball_zero_iff.1 hp.2.2
    have hs := tubeSpace_transverse (angle m' (spaceCoord (p : E5)).1) (spaceCoord (p : E5))
      (norm_smul_dirPoint_angle _ _)
    refine Subtype.ext ?_
    rw [coe_tubePoint hW, tubeVal]
    dsimp only
    rw [hs, ← norm_zCoord_sq p, Real.sqrt_sq (norm_nonneg _), norm_smul_dirPoint_angle,
      assemble_eta]
  open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_ball)
  open_target := by
    have hs : Continuous fun p : S4 => spaceCoord (p : E5) :=
      contDiff_spaceCoord.continuous.comp continuous_subtype_val
    refine ((isOpen_branchDomain m).preimage
      (contDiff_zCoord.continuous.comp continuous_subtype_val)).inter
      (((isOpen_branchDomain m').preimage (continuous_fst.comp hs)).inter ?_)
    refine isOpen_ball.preimage (Continuous.comp (g := transverse) ?_ hs)
    exact ((show Continuous farDist by unfold farDist; fun_prop).inv₀
      fun x => (farDist_pos x).ne').smul contDiff_bipolar.continuous
  contMDiffOn_toFun q hq := by
    have hW := mem_ball_zero_iff.1 hq.2.2
    have hN : normSq (1 - q.2.2) ≠ 0 := (normSq_one_sub_pos (by linarith)).ne'
    have hsp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => tubeSpace q.2.1 q.2.2) q := by
      have hW' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 := contDiff_snd.snd
      have hn : ContDiff ℝ ∞ fun w : ℂ => normSq w := by
        have : (fun w : ℂ => normSq w) = fun w => ‖w‖ ^ 2 :=
          funext fun w => (Complex.sq_norm w).symm
        rw [this]
        exact contDiff_norm_sq ℝ
      have hN' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => normSq (1 - q.2.2)) q :=
        (hn.comp (contDiff_const.sub hW')).contDiffAt
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => dirPoint q.2.1) q :=
        (contDiff_dirPoint.comp contDiff_snd.fst).contDiffAt
      have hr : ContDiffAt ℝ ∞
          (fun q : ℝ × ℝ × ℂ => core * (1 - normSq q.2.2) / normSq (1 - q.2.2)) q :=
        (contDiffAt_const.mul (contDiffAt_const.sub (hn.comp hW').contDiffAt)).div hN' hN
      refine ContDiffAt.prodMk (hr.smul hd) ?_
      exact (contDiff_const.mul (contDiff_const.mul
        (imCLM.contDiff.comp hW'))).contDiffAt.div hN' hN
    have hv : ContDiffAt ℝ ∞ tubeVal q := by
      refine contDiff_assemble.contDiffAt.comp q (ContDiffAt.prodMk ?_ hsp)
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => dirPoint q.1) q :=
        (contDiff_dirPoint.comp contDiff_fst).contDiffAt
      refine ContDiffAt.smul (ContDiffAt.sqrt (contDiffAt_const.sub
        (contDiff_heightSq.contDiffAt.comp q hsp)) ?_) hd
      exact (by linarith [heightSq_tubeSpace_lt (γ := q.2.1) hW] :
        0 < 1 - heightSq (tubeSpace q.2.1 q.2.2)).ne'
    have hn := tubeVal_mem hW
    exact ((Manifold.contMDiffAt_sphereRetraction (fun h => by simp [h] at hn)).comp q
      hv.contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun p hp := by
    have hz : ContMDiffAt (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) p := contMDiff_coe_sphere p
    have hu : (spaceCoord (p : E5)).1 ≠ 0 := ne_zero_of_mem_branchDomain hp.2.1
    exact ((((contDiffAt_angle hp.1).comp (p : E5) contDiff_zCoord.contDiffAt).prodMk
      (((contDiffAt_angle hp.2.1).comp (p : E5) (contDiff_spaceCoord.fst).contDiffAt).prodMk
        ((contDiffAt_transverse hu).comp (p : E5) contDiff_spaceCoord.contDiffAt))).contMDiffAt.comp
      p hz).contMDiffWithinAt

end HandleCalculus.Stabilising

end
