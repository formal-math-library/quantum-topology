/-
Untwisting a twist while a cap of upward directions stays upward.
-/
import Canon.Lemmas.Lasagna.GlTwo.Twist.Exists
import Canon.Lemmas.Manifold.SphereCone

/-!
# Untwisting

A twist that reads a cap about the pole below the equator is deformed, through moving paths of
diffeomorphisms that start at the identity, to the constant path, in such a way that the last
stages always carry the cap to upward directions of bounded slope: first the cap is drawn to the
pole by a dilation, then the path is turned back along the curve of the images of the pole, then
the dilation is undone.

## Main results

* `Lasagna.GlTwo.Twist.exists_fits_cap`: twists that fit a cap.
* `Lasagna.GlTwo.Twist.exists_untwist`: the deformation.
-/

open Set Filter Metric Function Real Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Lasagna.GlTwo.Twist

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **A constant twist fits a given cap about the pole.** -/
theorem exists_fits_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Twist ℝ, ∀ u (x : S3), δ ≤ (x : E4) 3 → (T.gamma u x : E4) 3 < 0 := by
  set c : R3 := EuclideanSpace.single 0 1
  set C : Set S3 := {x | δ ≤ (x : E4) 3}
  have hC : IsCompact C :=
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)).isCompact
  have hc : (turnedPole c : E4) 3 = 0 := by simp [turnedPole, c]
  obtain ⟨e, he, h⟩ := exists_scale_le_fits (P := ℝ) ((isCompact_singleton (x := (0 : ℝ))).prod hC)
    (c := fun _ => c) continuous_const fun q hq e => by
      have := hq.2
      simp only [C, mem_ofPred_eq, e, hc] at this
      linarith
  refine ⟨const c e he, fun u x hx => ?_⟩
  have h0 := h (const c e he) (0, x) ⟨rfl, hx⟩ rfl le_rfl
  exact h0

/-! ### The pieces -/

/-- The slope of an upward direction. -/
private def slopeOf (ξ : S3) : R3 := Knot.mirrorMap (((ξ : E4) 3)⁻¹ • (spaceTime (ξ : E4)).1)

/-- The third coordinate of a dilation about the origin of space. -/
private theorem simSphere_zero_three {s : ℝ} (hs : 0 < s) (x : S3) :
    (simSphere 0 hs x : E4) 3 = (s ^ 2 * (1 + (x : E4) 3) - (1 - (x : E4) 3)) /
      (s ^ 2 * (1 + (x : E4) 3) + (1 - (x : E4) 3)) := by
  simp [simSphere, simMap, simDenom, simWeight]
  ring

private theorem abs_three_le (x : S3) : |(x : E4) 3| ≤ 1 :=
  (PiLp.norm_apply_le (x : E4) 3).trans_eq (norm_eq_of_mem_sphere x)

/-- A dilation by a factor at least `1` raises the directions. -/
private theorem le_simSphere_zero_three {s : ℝ} (hs : 1 ≤ s) (x : S3) (hx : 0 ≤ (x : E4) 3) :
    (x : E4) 3 ≤ (simSphere 0 (zero_lt_one.trans_le hs) x : E4) 3 := by
  have h1 := abs_le.1 (abs_three_le x)
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  rw [simSphere_zero_three, le_div_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hs2) (mul_nonneg (sub_nonneg.2 h1.2) (by linarith : (0 : ℝ) ≤
    1 + (x : E4) 3))]

/-- A large dilation takes the upper half near the pole. -/
private theorem simSphere_zero_three_ge {s : ℝ} (hs : 0 < s) (x : S3) (hx : 0 ≤ (x : E4) 3) :
    (s ^ 2 - 1) / (s ^ 2 + 1) ≤ (simSphere 0 hs x : E4) 3 := by
  have h1 := abs_le.1 (abs_three_le x)
  have hs2 : 0 < s ^ 2 := by positivity
  rw [simSphere_zero_three, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg hs2.le hx]

variable (T : Twist ℝ)

/-- The image of the pole along the twist. -/
private def poleAt (q : ℝ × ℝ) : S3 := T.toDiffeo q.1 q.2 Pole.pole

private theorem contMDiff_poleAt : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ T.poleAt :=
  (T.contMDiff_toDiffeo.comp (contMDiff_id.prodMk contMDiff_const)).congr fun _ => rfl

private theorem poleAt_zero (u : ℝ) : T.poleAt (u, 0) = Pole.pole :=
  T.toDiffeo_of_nonpos u le_rfl _

/-- The share of the turning back at a parameter. -/
private def back (u : ℝ) : ℝ := smoothTransition (4 * u - 2)

/-- The share of the dilation at a parameter. -/
private def drawn (u : ℝ) : ℝ := smoothTransition (4 * u - 1) * smoothTransition (4 - 4 * u)

/-- The vector whose direction is where the pole is sent. -/
private def aimVec (e : E4) (q : ℝ × ℝ) : E4 :=
  (1 - back q.1) • (T.poleAt q : E4) + back q.1 • (Pole.pole : E4) +
    (q.2 * (back q.1 * (1 - back q.1))) • e

private theorem contDiff_aimVec (e : E4) : ContDiff ℝ ∞ (T.aimVec e) := by
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => back q.1 :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => (T.poleAt q : E4) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp T.contMDiff_poleAt)
  exact (((contDiff_const.sub hb).smul hx).add (hb.smul contDiff_const)).add
    ((contDiff_snd.mul (hb.mul (contDiff_const.sub hb))).smul contDiff_const)

private theorem exists_aimVec_ne_zero :
    ∃ e : E4, 0 < e 3 ∧ ∀ q, T.aimVec e q ≠ 0 := by
  set k : ℝ × ℝ → ℝ := fun q => q.2 * (back q.1 * (1 - back q.1))
  set f : ℝ × ℝ → E4 := fun q =>
    -((k q)⁻¹ • ((1 - back q.1) • (T.poleAt q : E4) + back q.1 • (Pole.pole : E4)))
  have hd : Dense (f '' {q | k q ≠ 0})ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2 (show 2 < finrank ℝ E4 by simp))
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq
        ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by simp [Module.finrank_prod])))
    have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => back q.1 :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => (T.poleAt q : E4) :=
      contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp T.contMDiff_poleAt)
    have h2 : ContDiffAt ℝ 1 f q :=
      ((((contDiff_snd.mul (hb.mul (contDiff_const.sub hb))).contDiffAt.inv hq).smul
        (((contDiff_const.sub hb).smul hx).add (hb.smul contDiff_const)).contDiffAt).neg).of_le
          (by simp)
    obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨e, he, he3⟩ := hd.inter_open_nonempty {e : E4 | 0 < e 3}
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 3))
    ⟨EuclideanSpace.single 3 1, by simp⟩
  refine ⟨e, he, fun q h0 => ?_⟩
  by_cases hk : k q = 0
  · have h1 : (1 - back q.1) • (T.poleAt q : E4) + back q.1 • (Pole.pole : E4) = 0 := by
      simpa [aimVec, show q.2 * (back q.1 * (1 - back q.1)) = 0 from hk] using h0
    rcases mul_eq_zero.1 hk with h | h
    · rw [show q = (q.1, 0) from Prod.ext rfl h, poleAt_zero, ← add_smul, sub_add_cancel,
        one_smul] at h1
      exact ne_zero_of_mem_unit_sphere _ h1
    rcases mul_eq_zero.1 h with h | h
    · rw [h, sub_zero, one_smul, zero_smul, add_zero] at h1
      exact ne_zero_of_mem_unit_sphere _ h1
    · rw [h, zero_smul, zero_add, show back q.1 = 1 by linarith, one_smul] at h1
      exact ne_zero_of_mem_unit_sphere _ h1
  · refine he3 ⟨q, hk, ?_⟩
    have h1 : (1 - back q.1) • (T.poleAt q : E4) + back q.1 • (Pole.pole : E4) = -(k q • e) :=
      eq_neg_of_add_eq_zero_left h0
    simp only [f, h1, smul_neg, neg_neg, inv_smul_smul₀ hk]

/-- Where the pole is sent. -/
private def aimPoint (e : E4) (q : ℝ × ℝ) : S3 :=
  Manifold.SphereCone.radial Pole.pole (T.aimVec e q)

/-- The twist turned back along the curve of the images of the pole. -/
private def turnedBack (e : E4) (q : ℝ × ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  ((T.toDiffeo q.1 (q.2 * (1 - back q.1))).trans
    (Pole.sphereTurn (T.poleAt (q.1, q.2 * (1 - back q.1))))).trans
      (Pole.sphereTurn (T.aimPoint e q)).symm

private theorem contDiff_backTime :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 * (1 - back q.1)) :=
  contDiff_fst.prodMk (contDiff_snd.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const))))

variable {T} {e : E4} (hw : ∀ q, T.aimVec e q ≠ 0)

include hw in
private theorem contMDiff_aimPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (T.aimPoint e) :=
  (Manifold.SphereCone.contMDiffOn_radial Pole.pole).comp_contMDiff
    (T.contDiff_aimVec e).contMDiff hw

include hw in
private theorem contMDiff_turnedBack :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => T.turnedBack e q.1 q.2 := by
  have h1 := T.contMDiff_toDiffeo.comp
    ((contDiff_backTime.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h2 := Pole.contMDiff_sphereTurn.comp
    ((T.contMDiff_poleAt.comp (contDiff_backTime.contMDiff.comp contMDiff_fst)).prodMk h1)
  exact (Pole.contMDiff_sphereTurn_symm.comp
    (((contMDiff_aimPoint hw).comp contMDiff_fst).prodMk h2)).congr fun _ => rfl

include hw in
private theorem contMDiff_turnedBack_symm :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => (T.turnedBack e q.1).symm q.2 := by
  have h1 := Pole.contMDiff_sphereTurn.comp
    (((contMDiff_aimPoint hw).comp contMDiff_fst).prodMk contMDiff_snd)
  have h2 := Pole.contMDiff_sphereTurn_symm.comp
    ((T.contMDiff_poleAt.comp (contDiff_backTime.contMDiff.comp contMDiff_fst)).prodMk h1)
  exact (T.contMDiff_toDiffeo_symm.comp
    ((contDiff_backTime.contMDiff.comp contMDiff_fst).prodMk h2)).congr fun _ => rfl

private theorem turnedBack_of_back_zero {u : ℝ} (h : back u = 0) (τ : ℝ) (x : S3) :
    T.turnedBack e (u, τ) x = T.toDiffeo u τ x := by
  have e1 : T.aimPoint e (u, τ) = T.poleAt (u, τ) := by
    simp [aimPoint, aimVec, h, Manifold.SphereCone.radial_coe]
  show (Pole.sphereTurn (T.aimPoint e (u, τ))).symm
    (Pole.sphereTurn (T.poleAt (u, τ * (1 - back u))) (T.toDiffeo u (τ * (1 - back u)) x)) = _
  rw [e1, h, sub_zero, mul_one, Diffeomorph.symm_apply_apply]

private theorem turnedBack_of_back_one {u : ℝ} (h : back u = 1) (τ : ℝ) (x : S3) :
    T.turnedBack e (u, τ) x = x := by
  have e1 : T.aimPoint e (u, τ) = Pole.pole := by
    simp [aimPoint, aimVec, h, Manifold.SphereCone.radial_coe]
  show (Pole.sphereTurn (T.aimPoint e (u, τ))).symm
    (Pole.sphereTurn (T.poleAt (u, τ * (1 - back u))) (T.toDiffeo u (τ * (1 - back u)) x)) = _
  rw [e1, h, sub_self, mul_zero, poleAt_zero, Diffeomorph.symm_apply_apply,
    T.toDiffeo_of_nonpos u le_rfl]

private theorem turnedBack_zero (u : ℝ) (x : S3) : T.turnedBack e (u, 0) x = x := by
  have e1 : T.aimPoint e (u, 0) = Pole.pole := by
    simp only [aimPoint, aimVec, poleAt_zero, zero_mul, zero_smul, add_zero, ← add_smul,
      sub_add_cancel, one_smul, Manifold.SphereCone.radial_coe]
  show (Pole.sphereTurn (T.aimPoint e (u, 0))).symm
    (Pole.sphereTurn (T.poleAt (u, 0 * (1 - back u))) (T.toDiffeo u (0 * (1 - back u)) x)) = _
  rw [e1, zero_mul, poleAt_zero, Diffeomorph.symm_apply_apply, T.toDiffeo_of_nonpos u le_rfl]

private theorem turnedBack_pole (u : ℝ) :
    T.turnedBack e (u, 1) Pole.pole = T.aimPoint e (u, 1) := by
  show (Pole.sphereTurn (T.aimPoint e (u, 1))).symm
    (Pole.sphereTurn (T.poleAt (u, 1 * (1 - back u))) (T.poleAt (u, 1 * (1 - back u)))) = _
  rw [Pole.sphereTurn_self, ← Pole.sphereTurn_self (T.aimPoint e (u, 1)),
    Diffeomorph.symm_apply_apply]

/-- Near the pole a continuous family is upward over a segment where it is so at the pole. -/
private theorem eventually_pos {f : ℝ × ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hf : Continuous fun q : (ℝ × ℝ) × S3 => f q.1 q.2)
    (h : ∀ u, 0 < (f (u, 1) Pole.pole : E4) 3) :
    ∀ᶠ x : S3 in 𝓝 Pole.pole, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (f (u, 1) x : E4) 3 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
  have hp : Continuous fun q : S3 × ℝ => (((q.2, (1 : ℝ)), q.1) : (ℝ × ℝ) × S3) :=
    (continuous_snd.prodMk continuous_const).prodMk continuous_fst
  have hg : Continuous fun q : S3 × ℝ => f (q.2, 1) q.1 := (hf.comp hp :)
  have hc : Continuous fun q : S3 × ℝ => (f (q.2, 1) q.1 : E4) 3 :=
    (PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp hg)
  exact (isOpen_lt continuous_const hc).mem_nhds
    (show (Pole.pole, u) ∈ {q : S3 × ℝ | 0 < (f (q.2, 1) q.1 : E4) 3} from h u)

include hw in
/-- Near the pole the last stages point upwards, where the aimed points do. -/
private theorem eventually_turnedBack_pos (h : ∀ u, 0 < (T.aimPoint e (u, 1) : E4) 3) :
    ∀ᶠ x : S3 in 𝓝 Pole.pole, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (T.turnedBack e (u, 1) x : E4) 3 :=
  eventually_pos (f := T.turnedBack e) (contMDiff_turnedBack hw).continuous
    fun u => (turnedBack_pole (T := T) (e := e) u).symm ▸ h u

include hw in
/-- Where the pole is sent stays upward at the last stage. -/
private theorem aimPoint_pos (he : 0 ≤ e 3) (u : ℝ) (hN : 0 < (T.poleAt (u, 1) : E4) 3) :
    0 < (T.aimPoint e (u, 1) : E4) 3 := by
  have hv : 0 < T.aimVec e (u, 1) 3 := by
    have h1 : back u ≤ 1 := smoothTransition.le_one _
    have h0 : 0 ≤ back u := smoothTransition.nonneg _
    simp only [aimVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
      show (Pole.pole : E4) 3 = 1 by simp [Pole.pole], mul_one]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using hN
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) hN.le, mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) he]
  have e' := congrArg (fun z : E4 => z 3)
    (Manifold.SphereCone.norm_smul_radial Pole.pole (hw (u, 1)))
  simp only [PiLp.smul_apply, smul_eq_mul] at e'
  rw [← e'] at hv
  exact pos_of_mul_pos_right hv (norm_nonneg _)

/-- An upward direction lies over its slope. -/
private theorem upPoint_slopeOf {ξ : S3} (h3 : 0 < (ξ : E4) 3) : upPoint (slopeOf ξ) = ξ := by
  refine Subtype.ext ?_
  have h := inv_norm_smul_spaceTime_symm (spaceTime (ξ : E4)).1 h3
  rw [show ((spaceTime (ξ : E4)).1, (ξ : E4) 3) = spaceTime (ξ : E4) from rfl,
    ContinuousLinearEquiv.symm_apply_apply, norm_eq_of_mem_sphere, inv_one, one_smul] at h
  exact h.symm

/-- A large dilation takes the cap near the pole. -/
private theorem dist_simSphere_zero_lt {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (x : S3)
    (hx : 0 ≤ (x : E4) 3) (h : 3 ≤ s * ε) : dist (simSphere 0 hs x) Pole.pole < ε := by
  have hb := simSphere_zero_three_ge hs x hx
  set z := simSphere 0 hs x
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, Pole.pole,
    EuclideanSpace.inner_single_right]
  rw [div_le_iff₀ (by positivity)] at hb
  have h9 : 9 ≤ s ^ 2 * ε ^ 2 := by nlinarith
  simp
  nlinarith [mul_pos (mul_pos hs hs) (mul_pos hε hε)]

/-- The factor of the dilation. -/
private def factor (Λ : ℝ) (q : ℝ × ℝ) : ℝ :=
  1 + smoothTransition q.2 * (drawn q.1 * (Λ - 1))

private theorem one_le_factor {Λ : ℝ} (hΛ : 1 ≤ Λ) (q : ℝ × ℝ) : 1 ≤ factor Λ q :=
  le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (mul_nonneg
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (sub_nonneg.2 hΛ)))

private theorem contDiff_factor (Λ : ℝ) : ContDiff ℝ ∞ (factor Λ) :=
  contDiff_const.add ((smoothTransition.contDiff.comp contDiff_snd).mul
    (((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst)))).mul
        contDiff_const))

variable (T) in
/-- The deformed paths. -/
private def untwist (e : E4) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u τ : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (similarity 0 (factor Λ (u, τ)) (zero_lt_one.trans_le (one_le_factor hΛ _))).trans
    (T.turnedBack e (u, τ))

variable {Λ : ℝ} (hΛ : 1 ≤ Λ)

private theorem untwist_apply (u τ : ℝ) (x : S3) : T.untwist e hΛ u τ x = T.turnedBack e (u, τ)
    (simSphere 0 (zero_lt_one.trans_le (one_le_factor hΛ (u, τ))) x) := rfl

include hw in
private theorem contMDiff_untwist :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => T.untwist e hΛ q.1.1 q.1.2 q.2 :=
  (ContMDiff.comp (g := fun q : (ℝ × ℝ) × S3 => T.turnedBack e q.1 q.2)
    (f := fun q : (ℝ × ℝ) × S3 =>
      (q.1, simSphere 0 (zero_lt_one.trans_le (one_le_factor hΛ q.1)) q.2))
    (contMDiff_turnedBack hw) (contMDiff_fst.prodMk (contMDiff_simSphere_zero
      (s := fun q : (ℝ × ℝ) × S3 => factor Λ q.1)
      ((contDiff_factor Λ).contMDiff.comp contMDiff_fst)
      (fun q => zero_lt_one.trans_le (one_le_factor hΛ q.1)) contMDiff_snd)) :)

include hw in
private theorem contMDiff_untwist_symm :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × S3 => (T.untwist e hΛ q.1.1 q.1.2).symm q.2 := by
  have h0 : ∀ q, 0 < factor Λ q := fun q => zero_lt_one.trans_le (one_le_factor hΛ q)
  refine ((contMDiff_simSphere_zero (s := fun q : (ℝ × ℝ) × S3 => (factor Λ q.1)⁻¹)
    (((contDiff_factor Λ).inv fun q => (h0 q).ne').contMDiff.comp contMDiff_fst)
    (fun q => inv_pos.2 (h0 q.1)) (contMDiff_turnedBack_symm hw))).congr fun q => ?_
  show simSphere (-(factor Λ q.1 • 0)) (inv_pos.2 (h0 q.1)) _ = _
  simp only [smul_zero, neg_zero]
  rfl

private theorem untwist_of_le {u : ℝ} (hu : u ≤ 1 / 4) (τ : ℝ) (x : S3) :
    T.untwist e hΛ u τ x = T.toDiffeo u τ x := by
  rw [untwist_apply, simSphere_zero_one x _ (by
    simp [factor, drawn, smoothTransition.zero_of_nonpos (show 4 * u - 1 ≤ 0 by linarith)])]
  exact turnedBack_of_back_zero (smoothTransition.zero_of_nonpos (by linarith)) τ x

private theorem untwist_of_one_le {u : ℝ} (hu : 1 ≤ u) (τ : ℝ) (x : S3) :
    T.untwist e hΛ u τ x = x := by
  rw [untwist_apply, simSphere_zero_one x _ (by
    simp [factor, drawn, smoothTransition.zero_of_nonpos (show 4 - 4 * u ≤ 0 by linarith)])]
  exact turnedBack_of_back_one (smoothTransition.one_of_one_le (by linarith)) τ x

private theorem untwist_zero (u : ℝ) (x : S3) : T.untwist e hΛ u 0 x = x := by
  rw [untwist_apply, simSphere_zero_one x _ (by simp [factor])]
  exact turnedBack_zero u x

/-- With a large dilation the last stages keep the cap upward. -/
private theorem untwist_one_pos {δ ε : ℝ} (hδ : 0 < δ)
    (hfit : ∀ u (x : S3), δ ≤ (x : E4) 3 → (T.gamma u x : E4) 3 < 0) (hε : 0 < ε)
    (hball : ∀ x : S3, dist x Pole.pole < ε → ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (T.turnedBack e (u, 1) x : E4) 3)
    (hεΛ : 3 ≤ Λ * ε) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : S3} (hx : δ ≤ (x : E4) 3) :
    0 < (T.untwist e hΛ u 1 x : E4) 3 := by
  have hx0 : 0 ≤ (x : E4) 3 := hδ.le.trans hx
  have hz := le_simSphere_zero_three (one_le_factor hΛ (u, 1)) x hx0
  rw [untwist_apply]
  rcases le_or_gt u (1 / 2) with h2 | h2
  · rw [turnedBack_of_back_zero (u := u) (smoothTransition.zero_of_nonpos (by linarith))]
    obtain ⟨y, -, -, e'⟩ := Fits.toDiffeo_apply (C := {x : S3 | δ ≤ (x : E4) 3})
      (fun w hw => hfit u w hw) (hx.trans hz)
    rw [e']
    exact upPoint_apply_three_pos y
  rcases le_or_gt (3 / 4) u with h3 | h3
  · rw [turnedBack_of_back_one (u := u) (smoothTransition.one_of_one_le (by linarith))]
    exact hδ.trans_le (hx.trans hz)
  · have el : factor Λ (u, 1) = Λ := by
      simp only [factor, drawn, smoothTransition.one_of_one_le le_rfl,
        smoothTransition.one_of_one_le (show 1 ≤ 4 * u - 1 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 - 4 * u by linarith)]
      ring
    exact hball _ (dist_simSphere_zero_lt hε _ x hx0 (by rw [el]; exact hεΛ)) u hu

variable (T)

/-! ### The deformation -/

/-- **The untwisting**: moving paths of diffeomorphisms that are the twist up to the parameter
`1/4`, constant from `1` on, with last stages that keep a cap upward of bounded slope. -/
theorem exists_untwist {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfit : ∀ u (x : S3), δ ≤ (x : E4) 3 → (T.gamma u x : E4) 3 < 0) :
    ∃ (Q : ℝ → ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (R : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : (ℝ × ℝ) × S3 => Q q.1.1 q.1.2 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × S3 => (Q q.1.1 q.1.2).symm q.2) ∧
      (∀ u τ x, u ≤ 1 / 4 → Q u τ x = T.toDiffeo u τ x) ∧ (∀ u x, Q u 0 x = x) ∧
      (∀ u τ x, 1 ≤ u → Q u τ x = x) ∧
      ContDiff ℝ ∞ R ∧ (∀ u, 1 ≤ R u) ∧ (∀ u ≤ 0, R u = 1) ∧
      ∀ u (x : S3), δ ≤ (x : E4) 3 → ∃ y : R3, ‖y‖ < R u ∧ Q u 1 x = upPoint y := by
  obtain ⟨e, he3, hw⟩ := T.exists_aimVec_ne_zero
  have hN : ∀ u, 0 < (T.poleAt (u, 1) : E4) 3 := fun u => by
    obtain ⟨y, -, -, e'⟩ := Fits.toDiffeo_apply (C := {x : S3 | δ ≤ (x : E4) 3})
      (fun x hx => hfit u x hx) (x := Pole.pole) (by simpa [Pole.pole] using hδ1)
    rw [show T.poleAt (u, 1) = upPoint y from e']
    exact upPoint_apply_three_pos y
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (eventually_turnedBack_pos hw fun u => aimPoint_pos hw he3.le u (hN u))
  have hΛ : 1 ≤ max 1 (3 / ε) := le_max_left _ _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.untwist e hΛ := ⟨_, rfl⟩
  have hup : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : S3, δ ≤ (x : E4) 3 → 0 < (Q u 1 x : E4) 3 :=
    fun u hu x hx => by
      rw [hQ]
      exact untwist_one_pos hΛ hδ hfit hε
        (fun x hx => hball (mem_ball.2 hx)) ((div_le_iff₀ hε).1 (le_max_right _ _)) hu hx
  have hQs := contMDiff_untwist hw hΛ
  have hQs' := contMDiff_untwist_symm hw hΛ
  have hle4 : ∀ {u : ℝ}, u ≤ 1 / 4 → ∀ τ x, T.untwist e hΛ u τ x = T.toDiffeo u τ x :=
    untwist_of_le hΛ
  have hge1 : ∀ {u : ℝ}, 1 ≤ u → ∀ τ x, T.untwist e hΛ u τ x = x := untwist_of_one_le hΛ
  have hz : ∀ u x, T.untwist e hΛ u 0 x = x := untwist_zero hΛ
  rw [← hQ] at hQs hQs' hle4 hge1 hz
  have hQc : Continuous fun q : (ℝ × ℝ) × S3 => Q q.1.1 q.1.2 q.2 := hQs.continuous
  have hp : Continuous fun q : ℝ × S3 => (((q.1, (1 : ℝ)), q.2) : (ℝ × ℝ) × S3) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hg : Continuous fun q : ℝ × S3 => Q q.1 1 q.2 := (hQc.comp hp :)
  have hc : Continuous fun q : ℝ × S3 => (Q q.1 1 q.2 : E4) := continuous_subtype_val.comp hg
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isClosed_le continuous_const
    ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)).isCompact :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ {x : S3 | δ ≤ (x : E4) 3})).exists_bound_of_continuousOn
    (f := fun q : ℝ × S3 => slopeOf (Q q.1 1 q.2)) fun q hq =>
      (Knot.mirrorMap.continuous.continuousAt.comp
        ((((PiLp.continuous_apply 2 _ 3).comp hc).continuousAt.inv₀ (hup q.1 hq.1 q.2 hq.2).ne').smul
          (continuous_fst.comp (spaceTime.continuous.comp hc)).continuousAt)).continuousWithinAt
  refine ⟨Q, fun u => 1 + smoothTransition (4 * u) * (|M| + 1), hQs,
    hQs', fun u τ x hu => hle4 hu τ x, hz, fun u τ x hu => hge1 hu τ x,
    contDiff_const.add ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const),
    fun u => le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (by positivity)),
    fun u hu => by simp [smoothTransition.zero_of_nonpos (show 4 * u ≤ 0 by linarith)],
    fun u x hx => ?_⟩
  rcases le_or_gt u (1 / 4) with hu | hu
  · obtain ⟨y, hy, -, e'⟩ := Fits.toDiffeo_apply (C := {x : S3 | δ ≤ (x : E4) 3})
      (fun w hw => hfit u w hw) (x := x) hx
    exact ⟨y, hy.trans_le (le_add_of_nonneg_right
      (mul_nonneg (smoothTransition.nonneg _) (by positivity))),
      (hle4 hu 1 x).trans e'⟩
  · set v := min u 1
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ev : Q u 1 x = Q v 1 x := by
      rcases le_total u 1 with h | h
      · simp only [v, min_eq_left h]
      · simp only [v, min_eq_right h]
        exact (hge1 h 1 x).trans (hge1 le_rfl 1 x).symm
    have hle : ‖slopeOf (Q v 1 x)‖ ≤ M := hM (v, x) (mk_mem_prod hv hx)
    refine ⟨slopeOf (Q v 1 x), hle.trans_lt ?_,
      ev.trans (upPoint_slopeOf (hup v hv x hx)).symm⟩
    simp [smoothTransition.one_of_one_le (show 1 ≤ 4 * u by linarith)]
    linarith [le_abs_self M]

end Lasagna.GlTwo.Twist

end
