/-
The map whose fibre is the sheet of necks in a layer.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelClip
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelCount

/-!
# The map of a layer sheet

The sheet of necks in a layer is the set of points at which the staircase at the angle of the first
sheet is a given function of the level.  Near the crossings of the two sheets it is transversal to
the levels and the edge, whatever that function is.

## Main definitions

* `FurtherTheorems.ZeroSurgery.layerMap`

## Main results

* `FurtherTheorems.ZeroSurgery.layerMap_eq_one_iff`
* `FurtherTheorems.ZeroSurgery.mfderiv_im_layerMap`
* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_forall_transverse`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} {w : ℝ} {c : ℝ → ℝ} {φ ψ : N → ℂ} {U : N → ℝ} {x : N}

/-- The direction of `φ` turned so that its angle becomes the staircase at it less `c` of the level
`U`. -/
def layerMap (w : ℝ) (c : ℝ → ℝ) (φ : N → ℂ) (U : N → ℝ) (x : N) : ℂ :=
  φ x * (Circle.exp (2 * π * (periodicTurn (stairOff w) (φ x) - c (U x))) : ℂ)

theorem norm_layerMap : ‖layerMap w c φ U x‖ = ‖φ x‖ := by
  rw [layerMap, norm_mul, Circle.norm_coe, mul_one]

theorem layerMap_eq (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hx : 1 / 2 ≤ Complex.normSq (φ x)) :
    layerMap w c φ U x =
      ‖φ x‖ * (Circle.exp (2 * π * (riseWindow w (turn (φ x)) - c (U x))) : ℂ) := by
  obtain ⟨h1, h2⟩ := turn_mem_Ioc (φ x)
  rw [layerMap, periodicTurn_eq (periodic_stairOff w) hx (norm_mul_exp_turn _), stairOff,
    stair_eq hw hw4 0 (by rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith)]
  nth_rw 1 [← norm_mul_exp_turn (φ x)]
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Int.cast_zero, sub_zero, zero_add]
  ring_nf

/-- Where `c` is between zero and one, the map is one just if the rise of the first sheet is `c`. -/
theorem layerMap_eq_one_iff (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hx : ‖φ x‖ = 1)
    (hc : c (U x) ∈ Ioo (0 : ℝ) 1) :
    layerMap w c φ U x = 1 ↔ riseWindow w (turn (φ x)) = c (U x) := by
  rw [layerMap_eq hw hw4 (by rw [Complex.normSq_eq_norm_sq, hx]; norm_num), hx, Complex.ofReal_one,
    one_mul, Circle.coe_eq_one]
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, mul_zero, Circle.exp_zero]⟩
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (t := 0) (h.trans (by rw [mul_zero, Circle.exp_zero]))
  obtain ⟨h1, h2⟩ := riseWindow_mem_Icc (w := w) (turn (φ x))
  have hn1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hc.2]
  have hn2 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hc.1]
  rw [Int.cast_lt] at hn1 hn2
  obtain rfl : n = 0 := by omega
  simpa [sub_eq_zero] using hn

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem contMDiff_layerMap (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hc : ContDiff ℝ ∞ c) (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (layerMap w c φ U) := by
  have hE := contDiff_periodicTurn (periodic_stairOff w) ((contDiff_stair hw hw4).sub contDiff_id)
  have hK : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
      p.1 * (Circle.exp (2 * π * (periodicTurn (stairOff w) p.1 - c p.2)) : ℂ) := by
    simp only [Circle.coe_exp]
    exact contDiff_fst.mul ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((hE.comp contDiff_fst).sub (hc.comp contDiff_snd)))).mul contDiff_const)).cexp)
  exact hK.contMDiff.comp (hφ.prodMk_space hU)

theorem mem_slitPlane_of_abs_turn_lt {z : ℂ} (hz : z ≠ 0) (h : |Canon.turn z| < 1 / 2) :
    z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, hz⟩
  rw [Canon.turn, harg, show π / (2 * π) = 1 / 2 by field_simp, abs_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

theorem deriv_riseWindow_pos (hw : 0 < w) (hw4 : w ≤ 1 / 4) {t : ℝ} (ht : |t| < w) :
    0 < deriv (riseWindow w) t := by
  have h := deriv_stair_pos hw hw4 (θ := t) 0 (by simpa using ht)
  rwa [deriv_stair hw hw4 0 (by simpa using ht.trans_le (by linarith)), Int.cast_zero,
    sub_zero] at h

/-- The differential of the rise of a sheet. -/
theorem hasMFDerivAt_riseWindow_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hx : φ x ≠ 0)
    (h : |turn (φ x)| < 1 / 2) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => riseWindow w (turn (φ y))) x
      (deriv (riseWindow w) (turn (φ x)) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x) := by
  have h1 := ((contDiff_riseWindow (w := w)).differentiable (by simp) (turn (φ x))).hasDerivAt
  have h2 := ((contDiffAt_turn (mem_slitPlane_of_abs_turn_lt hx h)).contMDiffAt.comp x
    (hφ x)).mdifferentiableAt (by simp)
  refine (h1.hasFDerivAt.hasMFDerivAt.comp x h2.hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.ext fun u => ?_)
  exact mul_comm (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u) _

/-- **The differential of the map.** Where it is one and the first sheet is in its window, its
imaginary part moves as the rise of the sheet less `c` of the level. -/
theorem mfderiv_im_layerMap (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hc : ContDiff ℝ ∞ c) (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U)
    (hx : ‖φ x‖ = 1) (hxw : |turn (φ x)| < w) (h1 : layerMap w c φ U x = 1)
    (u : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (layerMap w c φ U y).im) x u) =
      2 * π * (deriv (riseWindow w) (turn (φ x)) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u) -
          deriv c (U x) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x u)) := by
  have hx0 : φ x ≠ 0 := fun h => by simp [h] at hx
  have hsq : 1 / 2 < Complex.normSq (φ x) := by rw [Complex.normSq_eq_norm_sq, hx]; norm_num
  set g : N → ℝ := fun y => 2 * π * (riseWindow w (turn (φ y)) - c (U y)) with hg
  have he : (fun y => (layerMap w c φ U y).im) =ᶠ[𝓝 x] fun y => ‖φ y‖ * Real.sin (g y) := by
    filter_upwards [(Complex.continuous_normSq.comp hφ.continuous).continuousAt.eventually
      (lt_mem_nhds hsq)] with y hy
    rw [layerMap_eq hw hw4 hy.le, Complex.im_ofReal_mul]
    congr 1
    exact Complex.exp_ofReal_mul_I_im _
  have hr := hasMFDerivAt_riseWindow_turn (w := w) hφ hx0 (by linarith)
  have hcU := ((hc.differentiable (by simp) (U x)).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp x
    ((hU x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := (hr.sub hcU).const_smul (2 * π)
  have hexp : Complex.exp (g x * Complex.I) = 1 := by
    rwa [layerMap_eq hw hw4 hsq.le, hx, Complex.ofReal_one, one_mul, Circle.coe_exp] at h1
  have hsin : Real.sin (g x) = 0 := by rw [← Complex.exp_ofReal_mul_I_im, hexp, Complex.one_im]
  have hcos : Real.cos (g x) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, hexp, Complex.one_re]
  have hn := (((contDiffAt_norm ℝ hx0 (n := ∞)).contMDiffAt.comp x (hφ x)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hs := ((Real.hasDerivAt_sin (g x)).hasFDerivAt.hasMFDerivAt).comp x hd
  have hL := ((hn.mul hs).congr_of_eventuallyEq he).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L u) hL).trans ?_
  set a : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u
  set b : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x u
  set d : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (norm ∘ φ) x u
  show ‖φ x‖ * ((2 * π * (deriv (riseWindow w) (turn (φ x)) * a - b * deriv c (U x))) *
    Real.cos (g x)) + Real.sin (g x) * d = _
  rw [hx, hsin, hcos]
  ring

variable {P : Piece N} {v : N → ℝ} {V : Set N}

/-- Where both sheets are in their windows the level moves as the difference of the rises. -/
theorem mfderiv_levelFun_of_abs_lt (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    (hx : x ∈ P.side) (h1 : |turn (φ x)| < w) (h2 : |turn (ψ x)| < w)
    (u : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ ψ) x u) =
      deriv (riseWindow w) (turn (φ x)) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u) -
      deriv (riseWindow w) (turn (ψ x)) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x u) := by
  have hne : ∀ {χ : N → ℂ}, P.IsSheet χ → χ x ≠ 0 := fun hχ h => by
    simpa [h] using hχ.norm_eq_one x hx
  have hr := (hasMFDerivAt_riseWindow_turn (w := w) hd.isSheet_left.contMDiff
    (hne hd.isSheet_left) (by linarith)).sub (hasMFDerivAt_riseWindow_turn (w := w)
      hd.isSheet_right.contMDiff (hne hd.isSheet_right) (by linarith))
  set g : N → ℝ := fun y => riseWindow w (turn (φ y)) - riseWindow w (turn (ψ y))
  have hU := (hd.contMDiff_levelFun hw hw4).continuous
  obtain ⟨k, hk⟩ := hd.exists_levelFun_eq hw hw4 (hd.side_subset hx)
  have hg : ContinuousAt g x := hr.continuousAt
  have he : levelFun w v φ ψ =ᶠ[𝓝 x] fun y => k + g y := by
    have hlt : ∀ᶠ y in 𝓝 x, |levelFun w v φ ψ y - g y - k| < 1 := by
      refine ((hU.continuousAt.sub hg).sub continuousAt_const).abs.eventually_lt
        continuousAt_const ?_
      show |levelFun w v φ ψ x - g x - k| < 1
      rw [hk, add_sub_cancel_right, sub_self, abs_zero]
      exact one_pos
    filter_upwards [hlt, hd.isOpen.mem_nhds (hd.side_subset hx)] with y hy hyV
    obtain ⟨m, hm⟩ := hd.exists_levelFun_eq hw hw4 hyV
    change levelFun w v φ ψ y = m + g y at hm
    rw [hm, add_sub_cancel_right] at hy
    have : m - k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hy)
    rw [hm, show m = k by omega]
  exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L u)
    ((((hasMFDerivAt_const (k : ℝ) x).add hr).congr_of_eventuallyEq he).mfderiv.trans (zero_add _))

/-- Near the crossings the map is transversal to the levels, on the edge within it. -/
theorem exists_forall_surjective_layerMap [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀, ∀ U, U = levelFun w v φ ψ → ∀ c : ℝ → ℝ,
      ContDiff ℝ ∞ c → ∀ x ∈ P.crossBox φ ψ w, layerMap w c φ U x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (U y, (layerMap w c φ U y).im)) x) ∧
      (P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, U y, (layerMap w c φ U y).im)) x)) := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  refine ⟨r, hr, hr4, fun w ⟨hw, hwr⟩ U hUeq c hc x hx h1 => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  have hφ := hp.isSheet_left.contMDiff
  have hψ := hp.isSheet_right.contMDiff
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hUeq ▸ hd.contMDiff_levelFun hw hw4
  have hσ := Complex.imCLM.contDiff.contMDiff.comp (contMDiff_layerMap hw hw4 hφ hc hU)
  obtain ⟨hx0, hx1, hx2⟩ := hx
  have hA := deriv_riseWindow_pos hw hw4 hx1
  have hB := deriv_riseWindow_pos hw hw4 hx2
  set A := deriv (riseWindow w) (turn (φ x))
  set B := deriv (riseWindow w) (turn (ψ x))
  have hne : ∀ {χ : N → ℂ}, P.IsSheet χ → χ x ≠ 0 := fun hχ h => by
    simpa [h] using hχ.norm_eq_one x hx0
  have ht : ∀ {χ : N → ℂ}, P.IsSheet χ → |turn (χ x)| < w →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x := fun hχ h =>
    ((contDiffAt_turn (mem_slitPlane_of_abs_turn_lt (hne hχ) (by linarith))).contMDiffAt.comp x
      (hχ.contMDiff x)).mdifferentiableAt (by simp)
  have hα := ht hp.isSheet_left hx1
  have hβ := ht hp.isSheet_right hx2
  have hdU : ∀ u : TangentSpace (𝓡 3) x, _ := fun u =>
    mfderiv_levelFun_of_abs_lt hd hw hw4 hx0 hx1 hx2 u
  have hdσ : ∀ u : TangentSpace (𝓡 3) x, _ := fun u =>
    mfderiv_im_layerMap hw hw4 hφ hc hU (hp.isSheet_left.norm_eq_one x hx0) hx1 h1 u
  -- the two turns with given changes of the level and the map
  have key : ∀ (p q : ℝ) (u : TangentSpace (𝓡 3) x),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u) =
        (q / (2 * π) + deriv c (U x) * p) / A →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x u) =
        (q / (2 * π) + deriv c (U x) * p - p) / B →
      (show ℝ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (U y, (layerMap w c φ U y).im)) x u) =
        (p, q) := fun p q u h1 h2 => by
    have e1 := hdU u
    have e2 := hdσ u
    rw [← hUeq, h1, h2, mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne', sub_sub_cancel] at e1
    rw [h1, e1, mul_div_cancel₀ _ hA.ne', add_sub_cancel_right,
      mul_div_cancel₀ _ Real.two_pi_pos.ne'] at e2
    exact (mfderiv_pair_apply ((hU x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) u).trans (Prod.ext e1 e2)
  obtain ⟨hs, hs'⟩ := (hbox w ⟨hw, hwr.le⟩).1 x ⟨hx0, hx1, hx2⟩
  refine ⟨fun ⟨p, q⟩ => ?_, fun h0 ⟨s, p, q⟩ => ?_⟩
  · obtain ⟨u, hu⟩ := hs ((q / (2 * π) + deriv c (U x) * p) / A,
      (q / (2 * π) + deriv c (U x) * p - p) / B)
    have hu' := (mfderiv_pair_apply hα hβ u).symm.trans hu
    exact ⟨u, key p q u (congrArg Prod.fst hu') (congrArg Prod.snd hu')⟩
  · obtain ⟨u, hu⟩ := hs' h0 (((q / (2 * π) + deriv c (U x) * p) / A,
      (q / (2 * π) + deriv c (U x) * p - p) / B), s)
    have hh := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
    have hu' := (mfderiv_pair_apply (hα.prodMk_space hβ) hh u).symm.trans hu
    have hu'' := (mfderiv_pair_apply hα hβ u).symm.trans (congrArg Prod.fst hu')
    refine ⟨u, (mfderiv_pair_apply hh (((hU x).mdifferentiableAt (by simp)).prodMk_space
      ((hσ x).mdifferentiableAt (by simp))) u).trans (Prod.ext (congrArg Prod.snd hu') ?_)⟩
    exact key p q u (congrArg Prod.fst hu'') (congrArg Prod.snd hu'')

variable {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ : N → ℂ}

/-- The sheets of a tight pair do not meet on the sutures. -/
theorem IsTightPair.sign_ne_zero (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hx : x ∈ P.rim φ ∩ P.rim ψ) : P.sign x ≠ 0 := by
  intro hs
  have hδ := h.isCountPair.left.isBanded.pos
  obtain ⟨y, hy, hyx, ho, hf⟩ := h.isCountPair.exists_fibre_rim h.isTurnedEdge hx.1
    (by rw [hs, abs_zero]; exact hδ.le)
  have hv := (hf 0 ⟨by linarith, hδ.le⟩).2.1
  rw [hs] at hyx
  rw [hyx] at hv
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v x = n := by
    have he := h.isLiftedPair.eq x (h.isLiftedPair.side_subset hx.1.1.ge)
    rw [hx.1.2, hx.2.2, norm_one, Complex.ofReal_one, mul_one, one_mul] at he
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (s := v x) (t := 0) (by
      rw [mul_zero, Circle.exp_zero]
      exact Circle.coe_eq_one.1 he.symm)
    exact ⟨n, by rw [hn, zero_add]⟩
  have hη := h.shift_mem
  have hm := edgeLift_mem_Ioo hδ h.turn_mem hη k l
    (show o y ∈ Icc (0 : ℝ) 1 by rcases ho with h | h <;> simp [h]) 0
  rw [← hv, hn] at hm
  have hshift (η' : ℝ) : edgeLift δ ζ η k l (o y) 0 = edgeLift δ ζ η' k l (o y) 0 + (η - η') := by
    simp only [edgeLift]
    ring
  have h1 : ((-1 : ℤ) : ℝ) < n := by exact_mod_cast hm.1
  have h2 : (n : ℝ) < (k + l + 1 : ℤ) := by exact_mod_cast hm.2
  rw [Int.cast_lt] at h1 h2
  rcases ho with ho | ho
  · have := edgeLift_nonpos hδ h.turn_mem.1.le (le_refl (ζ * bandStep 1 (1 / 32))) k l (.inl ho)
      (t := 0) (by simp [ho])
    have h3 : (n : ℝ) < 0 := by
      rw [← hn, hv, hshift (ζ * bandStep 1 (1 / 32))]
      linarith [hη.2]
    have : n < 0 := by exact_mod_cast h3
    omega
  · have := le_edgeLift hδ h.turn_mem.1.le le_rfl k l (.inr ho) (t := 0) (by simp [ho])
    have h3 : ((k + l : ℤ) : ℝ) < n := by
      rw [← hn, hv, hshift 0]
      push_cast
      linarith [hη.1]
    have : (k + l : ℤ) < n := by exact_mod_cast h3
    omega

/-- **The layer sheets near the crossings.** There the map is transversal to the edge and to the
clipped levels, and the edge is off the sutures. -/
theorem IsTightPair.exists_forall_transverse [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → ∀ W σ,
      W = (fun y => levelClip (k + l) (levelFun w v φ ψ y)) →
      σ = layerMap w c φ (levelFun w v φ ψ) → ∀ x ∈ P.crossBox φ ψ w, σ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (σ y).im) x ≠ 0 ∧
      (P.height x = 0 → P.sign x ≠ 0 ∧
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (σ y).im)) x)) ∧
      ∀ i : ℤ, |W x - i| = 1 / 2 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (W y, (σ y).im)) x) ∧
        (P.height x = 0 → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, W y, (σ y).im)) x)) := by
  obtain ⟨w₁, hw₁, hw₁4, hall⟩ :=
    exists_forall_surjective_layerMap h.isLiftedPair h.isTransversePair
  have hφ := h.isLiftedPair.isSheet_left
  have hψ := h.isLiftedPair.isSheet_right
  obtain ⟨w₂, hw₂, hoff⟩ := exists_turn_of_disjoint hφ hψ P.isCompact_sutures
    (fun x hx => hx.1.ge) fun x hx h1 h2 =>
      h.sign_ne_zero ⟨⟨hx.1, h1⟩, hx.1, h2⟩ hx.2
  refine ⟨min w₁ w₂, lt_min hw₁ hw₂, (min_le_left _ _).trans hw₁4, ?_⟩
  rintro w ⟨hw, hw'⟩ c hc W σ hW rfl x hx h1
  obtain ⟨hww₁, hww₂⟩ := lt_min_iff.1 hw'
  have hw4 := hww₁.le.trans hw₁4
  have hU := h.isLiftedPair.contMDiff_levelFun hw hw4
  set U := levelFun w v φ ψ with hUeq
  obtain ⟨h2, h3⟩ := hall w ⟨hw, hww₁⟩ U hUeq c hc x hx h1
  have hUd := (hU x).mdifferentiableAt (n := ∞) (by simp)
  have hσd := ((Complex.imCLM.contDiff.contMDiff.comp
    (contMDiff_layerMap hw hw4 hφ.contMDiff hc hU)) x).mdifferentiableAt (n := ∞) (by simp)
  have hhd := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  refine ⟨mfderiv_ne_zero_of_surjective_pair hUd hσd h2, fun h0 => ⟨fun hs => ?_, fun ⟨a, b⟩ => ?_⟩,
    fun i hi => ?_⟩
  · exact hoff w ⟨hw, hww₂⟩ x ⟨h0, hs⟩ hx.2.1 hx.2.2
  · obtain ⟨u, hu⟩ := h3 h0 (a, 0, b)
    have hu' := (mfderiv_pair_apply hhd (hUd.prodMk_space hσd) u).symm.trans hu
    have hu'' := (mfderiv_pair_apply hUd hσd u).symm.trans (congrArg Prod.snd hu')
    have e1 := congrArg Prod.fst hu'
    have e2 := congrArg Prod.snd hu''
    exact ⟨u, (mfderiv_pair_apply hhd hσd u).trans (Prod.ext e1 e2)⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, levelClip (k + l) (U x) = j + 1 / 2 := by
    rcases (abs_eq (by norm_num)).1 (hW ▸ hi) with h | h
    exacts [⟨i, by linarith⟩, ⟨i - 1, by push_cast; linarith⟩]
  have he := eventuallyEq_levelClip hU.continuous.continuousAt hj
  rw [← hW] at he
  refine ⟨?_, fun h0 => ?_⟩
  · rw [(he.prodMk EventuallyEq.rfl).mfderiv_eq]
    exact h2
  · rw [(EventuallyEq.rfl.prodMk (he.prodMk EventuallyEq.rfl)).mfderiv_eq]
    exact h3 h0

end FurtherTheorems.ZeroSurgery

end
