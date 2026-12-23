/-
Quaternions over rotations: nearness to one, local continuous lifts and bounds of lifts.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ScaledBounds
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitLift
import Canon.Lemmas.Gauge.RadialGauge.Conjugation

/-!
# Lifts of rotations to unit quaternions

A lift of a path of rotations near one that starts at one stays near one, linearly.  A field of
rotations has continuous lifts near each point, and smooth lifts of a bounded family of fields of
rotations are bounded of the same order, as are quotients of differences by scalars.

## Main results

* `GaugeAnalysis.exists_norm_sub_one_le_of_path`: lifts along paths.
* `GaugeAnalysis.liftNear`, `GaugeAnalysis.liftsRotation_liftNear`: local lifts.
* `GaugeAnalysis.isBoundedFamily_lift`, `GaugeAnalysis.isBoundedFamily_lift_sub`: the bounds.
-/

open scoped ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

/-- The quaternion part is linear up to a constant: its difference from that of one. -/
theorem exists_norm_quaternionPart_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ S : End3, ‖quaternionPart S - 1‖ ≤ C * ‖S - 1‖ := by
  have e : ∀ S : End3, quaternionPart S - 1 =
      (((S - 1) (EuclideanSpace.single 0 1) 0 + (S - 1) (EuclideanSpace.single 1 1) 1 +
          (S - 1) (EuclideanSpace.single 2 1) 2) / 4) • (1 : ℍ[ℝ]) +
        (((S - 1) (EuclideanSpace.single 1 1) 2 - (S - 1) (EuclideanSpace.single 2 1) 1) / 4) •
          imQuaternion (EuclideanSpace.single 0 1) +
        (((S - 1) (EuclideanSpace.single 2 1) 0 - (S - 1) (EuclideanSpace.single 0 1) 2) / 4) •
          imQuaternion (EuclideanSpace.single 1 1) +
        (((S - 1) (EuclideanSpace.single 0 1) 1 - (S - 1) (EuclideanSpace.single 1 1) 0) / 4) •
          imQuaternion (EuclideanSpace.single 2 1) := fun S => by
    ext <;> simp [quaternionPart, im_re, im_imI, im_imJ, im_imK]
    all_goals ring
  refine ⟨3, by norm_num, fun S => ?_⟩
  have hk : ∀ k l : Fin 3, |(S - 1) (EuclideanSpace.single k (1 : ℝ)) l| ≤ ‖S - 1‖ := fun k l => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ l).trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq
      (by rw [PiLp.norm_single, norm_one, mul_one]))
  have hn : ∀ l : Fin 3, ‖imQuaternion (EuclideanSpace.single l (1 : ℝ))‖ = 1 := fun l => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    fin_cases l <;> simp [im_re, im_imI, im_imJ, im_imK]
  rw [e]
  refine (norm_add₄_le.trans (add_le_add (add_le_add (add_le_add (le_of_eq (norm_smul _ _))
    (le_of_eq (norm_smul _ _))) (le_of_eq (norm_smul _ _))) (le_of_eq (norm_smul _ _)))).trans ?_
  simp only [norm_one, hn, mul_one, Real.norm_eq_abs]
  have h : ∀ k l, -‖S - 1‖ ≤ (S - 1) (EuclideanSpace.single k (1 : ℝ)) l ∧
      (S - 1) (EuclideanSpace.single k (1 : ℝ)) l ≤ ‖S - 1‖ := fun k l => abs_le.1 (hk k l)
  generalize hx : (S - 1 : End3) = X at h
  generalize hM : ‖X‖ = M at h
  rw [← add_halves (3 * M)]
  have b1 : ∀ a b c : ℝ, (-M ≤ a ∧ a ≤ M) → (-M ≤ b ∧ b ≤ M) → (-M ≤ c ∧ c ≤ M) →
      |(a + b + c) / 4| ≤ 3 * M / 4 := fun a b c ha hb hc => abs_le.2 ⟨by linarith, by linarith⟩
  have b2 : ∀ a b : ℝ, (-M ≤ a ∧ a ≤ M) → (-M ≤ b ∧ b ≤ M) → |(a - b) / 4| ≤ M / 2 :=
    fun a b ha hb => abs_le.2 ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := hM ▸ norm_nonneg X
  linarith [b1 _ _ _ (h 0 0) (h 1 1) (h 2 2), b2 _ _ (h 1 2) (h 2 1), b2 _ _ (h 2 0) (h 0 2),
    b2 _ _ (h 0 1) (h 1 0)]

/-- A lift with non-negative real part is near one where the rotation is, linearly. -/
theorem exists_norm_sub_one_le_of_re_nonneg : ∃ C, 0 ≤ C ∧ ∀ (q : ℍ[ℝ]) (S : End3),
    LiftsRotation q S → 0 ≤ q.re → ‖q - 1‖ ≤ C * ‖S - 1‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_quaternionPart_sub_le
  refine ⟨C + 2 * (C + 1), by positivity, fun q S h hre => ?_⟩
  have h1 := hC S
  rw [quaternionPart_eq h] at h1
  have hn : ‖q‖ = 1 := h.1
  have hr1 : q.re ≤ 1 := by
    have := Quaternion.normSq_def' (a := q)
    rw [Quaternion.normSq_eq_norm_mul_self, hn] at this
    nlinarith
  have h2 : |q.re - 1| ≤ C * ‖S - 1‖ := by
    have h3 : |‖q.re • q‖ - ‖(1 : ℍ[ℝ])‖| ≤ C * ‖S - 1‖ := (abs_norm_sub_norm_le _ _).trans h1
    rwa [norm_smul, hn, mul_one, norm_one, Real.norm_of_nonneg hre] at h3
  have e : q - 1 = (q.re • q - 1) + (1 - q.re) • q := by
    rw [sub_smul, one_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_sub_comm]
  nlinarith [norm_nonneg (S - 1)]

/-- **Lifts along paths.**  A continuous lift on a connected set of rotations within `ε` of one
that is one somewhere is within a multiple of `ε` of one. -/
theorem exists_norm_sub_one_le_of_path : ∃ C, 0 ≤ C ∧ ∀ (N : Set ℝ), IsPreconnected N →
    ∀ (ζ : ℝ → ℍ[ℝ]) (S : ℝ → End3), ContinuousOn ζ N → (∀ t ∈ N, LiftsRotation (ζ t) (S t)) →
      ∀ t₀ ∈ N, ζ t₀ = 1 → ∀ ε : ℝ, (∀ t ∈ N, ‖S t - 1‖ ≤ ε) → ∀ t ∈ N, ‖ζ t - 1‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_one_le_of_re_nonneg
  refine ⟨C + 2, by positivity, fun N hN ζ S hζ hl t₀ ht₀ h0 ε hε t ht => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε t₀ ht₀)
  rcases le_or_gt ε 1 with hε1 | hε1
  · have hone : LiftsRotation (1 : ℍ[ℝ]) (1 : End3) := ⟨norm_one, fun v => by simp⟩
    refine ((hC _ _ (hl t ht) (le_of_not_gt fun hneg => ?_)).trans
      (mul_le_mul_of_nonneg_left (hε t ht) hC0)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hε0)
    obtain ⟨r, hr, hr0⟩ := hN.intermediate_value ht ht₀ (Quaternion.continuous_re.comp_continuousOn hζ)
      (show (0 : ℝ) ∈ Icc (ζ t).re (ζ t₀).re from
        ⟨hneg.le, by rw [h0, Quaternion.re_one]; exact zero_le_one⟩)
    have h2 := one_sub_re_sq_le_of_lifts hone (hl r hr)
    rw [star_one, mul_one, show (ζ r).re = 0 from hr0] at h2
    linarith [hε r hr]
  · refine ((norm_sub_le _ _).trans ?_).trans (mul_le_mul (by linarith : (2 : ℝ) ≤ C + 2) hε1.le
      zero_le_one (by positivity))
    rw [(hl t ht).1, norm_one]
    norm_num

/-- The lift near `q₀` of a rotation near `S₀`. -/
def liftNear (q₀ : ℍ[ℝ]) (S₀ S : End3) : ℍ[ℝ] :=
  q₀ * (‖quaternionPart (star S₀ * S)‖⁻¹ • quaternionPart (star S₀ * S))

/-- The lift near `q₀` is that lift at `S₀` itself. -/
theorem liftNear_self {q₀ : ℍ[ℝ]} {S₀ : End3} (h : LiftsRotation q₀ S₀) :
    liftNear q₀ S₀ S₀ = q₀ := by
  simp only [liftNear, ParallelFrame.star_mul_self_of_lifts h]
  rw [quaternionPart_eq (q := 1) ⟨norm_one, fun v => by simp⟩, Quaternion.re_one, one_smul,
    norm_one, inv_one, one_smul, mul_one]

/-- Rotations at distance less than one have nowhere vanishing quaternion parts. -/
theorem quaternionPart_ne_zero {q₀ q : ℍ[ℝ]} {S₀ S : End3} (hq₀ : LiftsRotation q₀ S₀)
    (hq : LiftsRotation q S) (hd : ‖S - S₀‖ < 1) : quaternionPart (star S₀ * S) ≠ 0 := by
  have he := ParallelFrame.lifts_mul (ParallelFrame.lifts_star hq₀).1 hq
  have h1 := one_sub_re_sq_le_of_lifts hq₀ hq
  rw [quaternionPart_eq he]
  refine smul_ne_zero (fun hre => ?_) (norm_ne_zero_iff.1 (he.1.trans_ne one_ne_zero))
  rw [show (q * star q₀).re = (star q₀ * q).re by simp only [Quaternion.re_mul]; ring, hre] at h1
  linarith

/-- The lift near `q₀` lifts the rotation. -/
theorem liftsRotation_liftNear {q₀ q : ℍ[ℝ]} {S₀ S : End3} (hq₀ : LiftsRotation q₀ S₀)
    (hq : LiftsRotation q S) (hd : ‖S - S₀‖ < 1) : LiftsRotation (liftNear q₀ S₀ S) S := by
  have he := ParallelFrame.lifts_mul (ParallelFrame.lifts_star hq₀).1 hq
  have hne := quaternionPart_ne_zero hq₀ hq hd
  set e := star q₀ * q
  have hQe : quaternionPart (star S₀ * S) = e.re • e := quaternionPart_eq he
  have hre : e.re ≠ 0 := fun h => hne (by rw [hQe, h, zero_smul])
  have hsgn : ‖e.re • e‖⁻¹ * e.re = 1 ∨ ‖e.re • e‖⁻¹ * e.re = -1 := by
    rw [norm_smul, he.1, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hre with h | h
    · right; rw [abs_of_neg h]; field_simp
    · left; rw [abs_of_pos h, inv_mul_cancel₀ hre]
  have hl : LiftsRotation (‖e.re • e‖⁻¹ • (e.re • e)) (star S₀ * S) := by
    rw [smul_smul]
    rcases hsgn with h | h <;> rw [h]
    · simpa using he
    · exact ⟨by simp [he.1], fun v => by simpa using he.2 v⟩
  have h' := ParallelFrame.lifts_mul hq₀ hl
  rw [← mul_assoc, (ParallelFrame.lifts_star hq₀).2, one_mul, ← hQe] at h'
  exact h'

/-- The lift near `q₀` is continuous near `S₀`. -/
theorem continuousOn_liftNear {Z : Type*} [TopologicalSpace Z] {S : Z → End3} {N : Set Z}
    {q₀ : ℍ[ℝ]} {S₀ : End3} (h₀ : LiftsRotation q₀ S₀) (hS : ContinuousOn S N)
    (hrot : ∀ z ∈ N, ∃ q, LiftsRotation q (S z)) (hd : ∀ z ∈ N, ‖S z - S₀‖ < 1) :
    ContinuousOn (fun z => liftNear q₀ S₀ (S z)) N := by
  have hcl : Continuous fun S : End3 => quaternionPart S := by
    unfold quaternionPart
    fun_prop
  have hQ := hcl.comp_continuousOn (continuousOn_const (c := star S₀).mul hS)
  exact continuousOn_const.mul ((hQ.norm.inv₀ fun z hz =>
    norm_ne_zero_iff.2
      (quaternionPart_ne_zero h₀ (hrot z hz).choose_spec (hd z hz))).smul hQ)

variable {ι : Type*} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Set Z} {g g' : ι → Z → ℍ[ℝ]} {R R' : ι → Z → End3} {k : ℕ}

omit [FiniteDimensional ℝ Z] in
/-- The derivative of smooth lifts of rotations. -/
theorem fderiv_lift (hU : IsOpen U) {g : Z → ℍ[ℝ]} {R : Z → End3} (hR : ContDiffOn ℝ ∞ R U)
    (hg : ContinuousOn g U) (hl : ∀ x ∈ U, LiftsRotation (g x) (R x)) {x : Z} (hx : x ∈ U)
    (v : Z) : fderiv ℝ g x v = g x * spinValue (star (R x) * fderiv ℝ R x v) := by
  have hRd : DifferentiableAt ℝ R x := (hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : ∀ᶠ r in 𝓝 x, LiftsRotation (g r) (R r) := eventually_of_mem (hU.mem_nhds hx) hl
  have hgd : DifferentiableAt ℝ g x := (contDiffAt_of_liftsRotation
    (hg.continuousAt (hU.mem_nhds hx)) (hR.contDiffAt (hU.mem_nhds hx)) hev).differentiableAt
      (by simp)
  obtain ⟨hs, hRR⟩ := ParallelFrame.lifts_star (hl x hx)
  have hone : (fun y => star (R y) * R y) =ᶠ[𝓝 x] fun _ => (1 : End3) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => ParallelFrame.star_mul_self_of_lifts (hl y hy)
  have h := Gauge.RadialGauge.fderiv_mul_apply hRd.star hRd v
  rw [hone.fderiv_eq, fderiv_const_apply, zero_apply] at h
  have hskew : star (star (R x) * fderiv ℝ R x v) = -(star (R x) * fderiv ℝ R x v) := by
    rw [star_mul, star_star]
    rw [fderiv_star] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [fderiv_of_liftsRotation hgd hRd hev hskew (b := 0) (by simp)
    (by rw [← mul_assoc, hRR, one_mul, zero_mul, sub_zero])]
  rw [show spinValue (0 : End3) = 0 from map_zero ParallelFrame.spinCLM, zero_mul, sub_zero]

variable (hR : IsBoundedFamily (k + 1) R U) (hg : ∀ t, ContinuousOn (g t) U)
  (hl : ∀ t, ∀ x ∈ U, LiftsRotation (g t x) (R t x))

include hR hg hl

omit [FiniteDimensional ℝ Z] in
/-- Continuous lifts of smooth rotations are smooth. -/
theorem contDiffOn_lift (t : ι) : ContDiffOn ℝ ∞ (g t) U := fun _ hx =>
  (contDiffAt_of_liftsRotation ((hg t).continuousAt (hR.isOpen.mem_nhds hx)) (hR.contDiffAt t hx)
    (eventually_of_mem (hR.isOpen.mem_nhds hx) (hl t))).contDiffWithinAt

/-- **Lifts of bounded rotations are bounded.** -/
theorem isBoundedFamily_lift : IsBoundedFamily (k + 1) g U := by
  have h0 : ∀ t, ∀ x ∈ U, ‖g t x‖ ≤ 1 := fun t x hx => (hl t x hx).1.le
  have key : ∀ j ≤ k, IsBoundedFamily j g U → IsBoundedFamily (j + 1) g U := fun j hj hgj =>
    .of_fderiv_apply (Module.finBasis ℝ Z) hR.isOpen (contDiffOn_lift hR hg hl) h0 fun e =>
      (hgj.mul ((((hR.of_le (by omega)).clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).mul
        ((hR.fderiv_apply _).of_le hj)).clm ParallelFrame.spinCLM)).congr fun t x hx =>
          fderiv_lift hR.isOpen (hR.contDiffOn t) (hg t) (hl t) hx _
  have hall : ∀ j, j ≤ k + 1 → IsBoundedFamily j g U := fun j => by
    induction j with
    | zero => exact fun _ => .of_norm_le hR.isOpen (contDiffOn_lift hR hg hl) h0
    | succ j ih => exact fun hj => key j (by omega) (ih (by omega))
  exact hall (k + 1) le_rfl

/-- **Quotients of differences of lifts.** -/
theorem isBoundedFamily_lift_sub (hR' : IsBoundedFamily (k + 1) R' U)
    (hg' : ∀ t, ContinuousOn (g' t) U) (hl' : ∀ t, ∀ x ∈ U, LiftsRotation (g' t x) (R' t x))
    (c : ι → ℝ) (hd : IsBoundedFamily (k + 1) (fun t x => c t • (R' t x - R t x)) U)
    (h0 : IsBoundedFamily 0 (fun t x => c t • (g' t x - g t x)) U) :
    IsBoundedFamily (k + 1) (fun t x => c t • (g' t x - g t x)) U := by
  obtain ⟨C, -, hC⟩ := h0.exists_norm_le
  have hgb := isBoundedFamily_lift hR hg hl
  have key : ∀ j ≤ k, IsBoundedFamily j (fun t x => c t • (g' t x - g t x)) U →
      IsBoundedFamily (j + 1) (fun t x => c t • (g' t x - g t x)) U := fun j hj hj' => by
    refine .of_fderiv_apply (Module.finBasis ℝ Z) hR.isOpen h0.contDiffOn hC fun e => ?_
    have hS := (hR.of_le (show j ≤ k + 1 by omega)).clm
      (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap
    have hdS : IsBoundedFamily j (fun t x => c t • (star (R' t x) - star (R t x))) U :=
      ((hd.of_le (show j ≤ k + 1 by omega)).clm
        (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).congr fun t x _ => by
          show _ = star (c t • (R' t x - R t x))
          rw [star_smul, star_trivial (c t), star_sub]
    have hdD : IsBoundedFamily j (fun t x => c t •
        (fderiv ℝ (R' t) x (Module.finBasis ℝ Z e) - fderiv ℝ (R t) x (Module.finBasis ℝ Z e))) U :=
      ((hd.fderiv_apply (Module.finBasis ℝ Z e)).of_le hj).congr fun t x hx => by
        beta_reduce
        have h1 : DifferentiableAt ℝ (R t) x := (hR.contDiffAt t hx).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (R' t) x := (hR'.contDiffAt t hx).differentiableAt (by simp)
        rw [fderiv_fun_const_smul (h2.fun_sub h1), fderiv_fun_sub h2 h1]
        simp
    have hdir' := (hR'.fderiv_apply (Module.finBasis ℝ Z e)).of_le hj
    have hprod := (hS.mul_sub hdir' c hdS hdD).clm ParallelFrame.spinCLM
    refine ((hgb.of_le (show j ≤ k + 1 by omega)).mul_sub
      (g := fun t x => ParallelFrame.spinCLM
        (star (R t x) * fderiv ℝ (R t) x (Module.finBasis ℝ Z e)))
      ((((hR'.of_le (show j ≤ k + 1 by omega)).clm
        (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).mul hdir').clm ParallelFrame.spinCLM)
      c hj' (hprod.congr fun t x _ => ?_)).congr fun t x hx => ?_
    · simp [map_sub, map_smul]
    · have hd1 : DifferentiableAt ℝ (g t) x := (hgb.contDiffAt t hx).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (g' t) x :=
        ((contDiffOn_lift hR' hg' hl' t).contDiffAt (hR.isOpen.mem_nhds hx)).differentiableAt
          (by simp)
      beta_reduce
      rw [fderiv_fun_const_smul (hd2.fun_sub hd1), fderiv_fun_sub hd2 hd1]
      simp only [_root_.smul_apply, _root_.sub_apply,
        fderiv_lift hR.isOpen (hR.contDiffOn t) (hg t) (hl t) hx,
        fderiv_lift hR.isOpen (hR'.contDiffOn t) (hg' t) (hl' t) hx]
      rfl
  have hall : ∀ j, j ≤ k + 1 → IsBoundedFamily j (fun t x => c t • (g' t x - g t x)) U := fun j => by
    induction j with
    | zero => exact fun _ => h0
    | succ j ih => exact fun hj => key j (by omega) (ih (by omega))
  exact hall (k + 1) le_rfl

end GaugeAnalysis

end
