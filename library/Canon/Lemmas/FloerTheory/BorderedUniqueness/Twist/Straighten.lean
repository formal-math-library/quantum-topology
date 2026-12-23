/-
Straightening the upper circles in a collar of the first annulus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Sides
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Straight

/-!
# Straightened collars

About each crossing of the loop of the vertical axis the collar is reparametrised so that the
upper circle through it is the fibre there, without moving the loop, the boundary or the other
annulus.  A narrow enough collar then meets the upper circles in these fibres only.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isStraight`: a straight collar from any collar.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
open BorderedFloer.GeometricTwist FloerTheory.BorderedUniqueness.CodeSquare
open scoped Real

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {M : Type*} [TopologicalSpace M] {bd C U : Set M} {φ : ℝ × ℝ → M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {w : M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {δ : ℝ}

/-- The heights keep a distance from each other, going round. -/
theorem exists_heightGap {θ : ℕ → ℝ} (hmono : StrictMonoOn θ (Iic (n + 1))) (h0 : θ 0 = 0)
    (h1 : θ (n + 1) = 1) : ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 8 ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ k', k' ≤ n + 1 → k' ≠ k → 2 * R ≤ |θ k' - θ k| ∧
        (1 ≤ k' → k' ≤ n → |θ k' - θ k| ≤ 1 - 2 * R) := by
  obtain ⟨R, hR, hRle⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i ≤ n, R ≤ θ (i + 1) - θ i := by
    obtain ⟨i₀, hi₀n, hi₀⟩ := Finset.exists_min_image (Finset.range (n + 1)) (fun i => θ (i + 1) - θ i)
      ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    refine ⟨θ (i₀ + 1) - θ i₀, sub_pos.2 (hmono ?_ ?_ (Nat.lt_succ_self i₀)), fun i hi =>
      hi₀ i (Finset.mem_range.2 (by omega))⟩ <;> simp only [mem_Iic] <;>
      have := Finset.mem_range.1 hi₀n <;> omega
  have hstep : ∀ i j, i < j → j ≤ n + 1 → R ≤ θ j - θ i := fun i j hij hj => by
    have := hmono.monotoneOn (mem_Iic.2 (show i + 1 ≤ n + 1 by omega)) (mem_Iic.2 hj)
      (show i + 1 ≤ j by omega)
    linarith [hRle i (by omega)]
  refine ⟨min (R / 2) (1 / 8), by positivity, min_le_right _ _, fun k hk1 hk2 k' hk' hne => ?_⟩
  have hm : 2 * min (R / 2) (1 / 8) ≤ R := by linarith [min_le_left (R / 2) (1 / 8 : ℝ)]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e := hstep k' k hlt (by omega)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine ⟨by linarith, fun h1' _ => ?_⟩
    have e1 := hstep 0 k' h1' (by omega)
    have e2 := hstep k (n + 1) (by omega) le_rfl
    rw [h0] at e1
    rw [h1] at e2
    linarith
  · have e := hstep k k' hgt hk'
    rw [abs_of_nonneg (by linarith)]
    refine ⟨by linarith, fun _ h2' => ?_⟩
    have e1 := hstep 0 k hk1 (by omega)
    have e2 := hstep k' (n + 1) (by omega) le_rfl
    rw [h0] at e1
    rw [h1] at e2
    linarith

/-- Plane homeomorphisms supported in small squares act on the collar about separate angles at
once. -/
theorem exists_commonHomeomorph {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 8) {θ : ℕ → ℝ}
    (hgap : ∀ k, 1 ≤ k → k ≤ n → ∀ k', k' ≤ n + 1 → k' ≠ k → 2 * R ≤ |θ k' - θ k| ∧
      (1 ≤ k' → k' ≤ n → |θ k' - θ k| ≤ 1 - 2 * R))
    (h0 : θ 0 = 0) (h1 : θ (n + 1) = 1) (hI : ∀ k, 1 ≤ k → k ≤ n → θ k ∈ Icc (0 : ℝ) 1)
    (ψ : ℕ → (ℂ ≃ₜ ℂ))
    (hfix : ∀ k, ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ k z = z) :
    ∀ j ≤ n, ∃ Ψ : CollarDomain ≃ₜ CollarDomain, (∀ p, (Ψ p).2.2 = p.2.2) ∧
      (∀ p, (p.2.1 : ℝ) = 0 ∨ |(p.2.1 : ℝ)| = 1 ∨ (p.2.2 : ℝ) = 1 ∨ p.1 = 1 → Ψ p = p) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ z : ℂ, |z.re| < R → |z.im| < R →
        Ψ (collarPoint (θ k) z) = collarPoint (θ k) (if k ≤ j then ψ k z else z) := by
  intro j
  induction j with
  | zero =>
    exact fun _ => ⟨Homeomorph.refl _, fun p => rfl, fun p _ => rfl, fun k hk _ z _ _ => by
      rw [if_neg (by omega)]; rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨Ψ, hr, hΨfix, hΨ⟩ := ih (by omega)
    obtain ⟨Φ, hΦr, hΦfix, hΦfar, hΦ⟩ :=
      exists_collarHomeomorph (ψ (j + 1)) (R := R) (by linarith) (hfix (j + 1)) (θ (j + 1))
    have hone : R ≤ |relAngle (θ (j + 1)) 1| := by
      by_contra hcon
      rw [not_le, abs_lt] at hcon
      set t := relAngle (θ (j + 1)) 1
      have e : Circle.exp (2 * π * (θ (j + 1) + t)) = Circle.exp (2 * π * 0) := by
        rw [exp_add_relAngle, mul_zero, Circle.exp_zero]
      obtain ⟨h0', -⟩ := hgap (j + 1) (by omega) hj 0 (by omega) (by omega)
      obtain ⟨h1', -⟩ := hgap (j + 1) (by omega) hj (n + 1) le_rfl (by omega)
      obtain ⟨hlo, hhi⟩ := hI (j + 1) (by omega) hj
      rw [h0, zero_sub, abs_neg, abs_of_nonneg hlo] at h0'
      rw [h1, abs_of_nonneg (by linarith)] at h1'
      linarith [eq_of_turn_eq e (by linarith) (by linarith)]
    refine ⟨Φ.trans Ψ, fun p => by rw [Homeomorph.trans_apply, hr, hΦr], fun p hp => ?_,
      fun k hk1 hk2 z hre him => ?_⟩
    · have : Φ p = p := by
        rcases hp with e | e | e | e
        exacts [hΦfix p (Or.inl e), hΦfix p (Or.inr (Or.inl (by rw [e]; linarith))),
          hΦfix p (Or.inr (Or.inr e)), hΦfar p (by rw [e]; exact hone)]
      rw [Homeomorph.trans_apply, this, hΨfix p hp]
    rw [Homeomorph.trans_apply]
    by_cases hk : k = j + 1
    · subst hk
      obtain ⟨hre', him'⟩ := mem_square_of_inverse (A := ψ (j + 1)) (A' := (ψ (j + 1)).symm)
        (ψ (j + 1)).symm_apply_apply (fun y hy => by rw [Homeomorph.symm_apply_eq, hfix _ y hy])
        ⟨hre, him⟩
      rw [hΦ z hre him, hΨ _ hk1 hk2 _ hre' him', if_neg (by omega), if_pos le_rfl]
    · have hfar : Φ (collarPoint (θ k) z) = collarPoint (θ k) z := by
        refine hΦfar _ ?_
        by_contra hcon
        rw [not_le, abs_lt] at hcon
        set t := relAngle (θ (j + 1)) (collarPoint (θ k) z).1
        have e : Circle.exp (2 * π * (θ (j + 1) + t)) = Circle.exp (2 * π * (θ k + z.re)) :=
          exp_add_relAngle _ _
        obtain ⟨hg, hg'⟩ := hgap k hk1 hk2 (j + 1) (by omega) (by omega)
        have hg' := hg' (by omega) hj
        rw [abs_lt] at hre
        have hd1 := le_abs_self (θ (j + 1) - θ k)
        have hd2 := neg_abs_le (θ (j + 1) - θ k)
        have he := eq_of_turn_eq e (by linarith) (by linarith)
        have : |θ (j + 1) - θ k| < 2 * R := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      rw [hfar, hΨ k hk1 hk2 z hre him]
      congr 1
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, if_pos (by omega)]
      · rw [if_neg hkj, if_neg (by omega)]

variable [T2Space M] (W : AnnulusCollar bd φ C U D G δ) (hGl : ∀ s u, G s (u, 0) = l s u)
  (hd : IsBorderedDiagramOf bd φ g C U a b l)
  (h : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w)

omit [T2Space M] in
include hGl h in
/-- The straightening about one crossing. -/
theorem exists_localStraightening {q : Fin m} (hq : q ≠ p₀) {x : ℝ} (hx : pt q = loopPoint l x)
    {j : ZMod 4} (hj0 : j = 0 ∨ j = 2) (hj : IsForward l c q x j) (hL : IsLeft W c q j x)
    {R : ℝ} (hR : 0 < R) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (W.toFun (collarPoint x (ψ z)) ∈ ⋃ i, range (b i) ↔ z.re = 0) ∧
        (z.re = 0 → 0 < z.im → ∃ r ∈ Ioo (0 : ℝ) 1,
          W.toFun (collarPoint x (ψ z)) = radiusPoint c (q, j + 1) r) := by
  obtain ⟨ε, hε, hsrc, hc, hi, h0, hreal⟩ := exists_ball_sideGerm W hGl h hx hj
  set f := sideGerm W c q j x with hf
  obtain ⟨η, hη, hηL⟩ := Metric.eventually_nhds_iff.1 hL
  obtain ⟨ν, hν, hνf⟩ := Metric.mem_nhds_iff.1
    ((hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε.1))).preimage_mem_nhds
      (show Metric.ball (0 : ℂ) R ∈ 𝓝 (f 0) by rw [h0]; exact Metric.ball_mem_nhds _ hR))
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min (lt_min hε.1 hη) (lt_min hν hR))
  simp only [lt_min_iff] at hr
  have hball : ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) r →
      z ∈ Metric.ball (0 : ℂ) ε ∧ z ∈ Metric.ball (0 : ℂ) ν ∧ dist z 0 < η := fun hz => by
    rw [Metric.mem_closedBall] at hz
    exact ⟨Metric.mem_ball.2 (hz.trans_lt hr.1.1), Metric.mem_ball.2 (hz.trans_lt hr.2.1),
      hz.trans_lt hr.1.2⟩
  obtain ⟨⟨v, hv, ev⟩, v', hv', ev'⟩ := hreal r ⟨hr0, hr.1.1⟩
  obtain ⟨ψ, hline, hout, hψ⟩ := exists_axisStraightening hr0 hr.2.2
    (hc.mono fun z hz => (hball hz).1) (hi.mono fun z hz => (hball hz).1) h0
    (fun z hz => ((hηL (hball hz).2.2).2.1).1) (fun z hz => ((hηL (hball hz).2.2).2.2).1)
    (fun z hz hz0 => le_antisymm (not_lt.1 fun w' => (hz0 ▸ (hηL (hball hz).2.2).2.1.2 w').false)
      (not_lt.1 fun w' => (hz0 ▸ (hηL (hball hz).2.2).2.2.2 w').false))
    (fun z hz => hνf (hball hz).2.1) (by
      rw [ev, ev']
      simp only [Complex.neg_re, Complex.ofReal_re]
      linarith [hv.1, hv'.1])
  have hψfix : ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z := fun z hz =>
    hz.elim (hline z) (hout z)
  refine ⟨ψ, hψfix, ?_⟩
  have hψ0 : Tendsto ψ (𝓝 0) (𝓝 0) := by
    simpa [hline 0 Complex.zero_im] using ψ.continuous.tendsto 0
  filter_upwards [hψ, hψ0.eventually (Metric.ball_mem_nhds 0 hε.1)] with z hz hzε
  set v := c q (sideS W x (ψ z)) with hv_def
  have hpt : W.toFun (collarPoint x (ψ z)) = (((c q).symm v : ↥(C ∩ U)) : M) := by
    rw [hv_def, (c q).left_inv (hsrc _ hzε)]
    rfl
  have hvb : v ∈ Metric.ball (0 : ℂ) 1 := (h.2.2.1 q).1 ▸ (c q).map_source (hsrc _ hzε)
  have hfv : f (ψ z) = v * (-Complex.I) ^ j.val := rfl
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h21 : ((2 : ZMod 4) + 1).val = 3 := rfl
  have hB := ((h.2.2.1 q).2.2 v hvb).2.1
  rw [if_neg hq, ← hpt] at hB
  have hre : v.re = 0 ↔ (f (ψ z)).re = 0 := by
    rw [hfv]
    rcases hj0 with rfl | rfl <;> simp [h2, pow_two]
  refine ⟨hB.trans (hre.trans hz.2), fun hz0 hzp => ?_⟩
  have hfz : f (ψ z) = (z.im : ℂ) * Complex.I :=
    Complex.ext (by simp [hz.2.2 hz0]) (by simp [hz.1])
  have hvz : v = (z.im : ℂ) * Complex.I ^ (j + 1).val := by
    rw [hfv] at hfz
    rcases hj0 with rfl | rfl
    · simpa [h1] using hfz
    · simp [h2, pow_two] at hfz
      rw [h21, show v = -((z.im : ℂ) * Complex.I) by linear_combination -hfz]
      simp [pow_succ]
  refine ⟨z.im, ⟨hzp, ?_⟩, by rw [hpt, hvz]; rfl⟩
  rw [hvz, Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_I, one_pow,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzp] at hvb
  exact hvb

include W hGl hd h in
/-- **A straight collar.** -/
theorem exists_isStraight (s : TwistSite p₀ edge low P n) {θ : ℕ → ℝ}
    (hmono : StrictMonoOn θ (Iic (n + 1))) (h0 : θ 0 = 0) (h1 : θ (n + 1) = 1)
    (hpt : ∀ k ≤ n + 1, pt (s.pt k) = loopPoint l (θ k))
    (hall : ∀ t, loopPoint l t ∈ range pt → ∃ k ≤ n, ∃ i : ℤ, t = θ k + i)
    (hfwd : ∀ k ≤ n, IsForward l c (s.pt k) (θ k) (s.dir k)) :
    ∃ (δ' : ℝ) (W' : AnnulusCollar bd φ C U D G δ'), IsStraight W' b pt c s θ := by
  classical
  obtain ⟨R, hR, hR8, hgap⟩ := exists_heightGap hmono h0 h1
  have hI : ∀ k, 1 ≤ k → k ≤ n → θ k ∈ Icc (0 : ℝ) 1 := fun k hk1 hk2 =>
    ⟨h0 ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 (by omega)) (Nat.zero_le k),
      h1 ▸ hmono.monotoneOn (mem_Iic.2 (by omega : k ≤ n + 1)) (mem_Iic.2 le_rfl) (by omega)⟩
  have hL := isLeft_of_collar W hGl hd h s h0 hpt hfwd
  have hloc : ∀ k, ∃ ψ : ℂ ≃ₜ ℂ, (∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z) ∧
      (1 ≤ k → k ≤ n → ∀ᶠ z in 𝓝 (0 : ℂ),
        (W.toFun (collarPoint (θ k) (ψ z)) ∈ ⋃ i, range (b i) ↔ z.re = 0) ∧
          (z.re = 0 → 0 < z.im → ∃ r ∈ Ioo (0 : ℝ) 1, W.toFun (collarPoint (θ k) (ψ z)) =
            radiusPoint c (s.pt k, s.dir k + 1) r)) := fun k => by
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · obtain ⟨ψ, hψ, hψe⟩ := exists_localStraightening W hGl h (s.pt_ne hk.1 hk.2)
        (hpt k (by omega)) (s.dir_eq k hk.2) (hfwd k hk.2) (hL k hk.2) hR
      exact ⟨ψ, hψ, fun _ _ => hψe⟩
    · exact ⟨Homeomorph.refl ℂ, fun z _ => rfl, fun w1 w2 => absurd ⟨w1, w2⟩ hk⟩
  choose ψ hψfix hψ using hloc
  obtain ⟨Ψ, hΨr, hΨfix, hΨ⟩ := exists_commonHomeomorph hR hR8 hgap h0 h1 hI ψ hψfix n le_rfl
  set W₁ := W.reparam Ψ hΨr hΨfix with hW₁
  have hnear : ∀ k, 1 ≤ k → k ≤ n → ∀ᶠ z in 𝓝 (0 : ℂ),
      (W₁.toFun (collarPoint (θ k) z) ∈ ⋃ i, range (b i) ↔ z.re = 0) ∧
        (z.re = 0 → 0 < z.im → ∃ r ∈ Ioo (0 : ℝ) 1, W₁.toFun (collarPoint (θ k) z) =
          radiusPoint c (s.pt k, s.dir k + 1) r) := fun k hk1 hk2 => by
    filter_upwards [hψ k hk1 hk2, Metric.ball_mem_nhds (0 : ℂ) hR] with z hz hzR
    rw [Metric.mem_ball, dist_zero_right] at hzR
    have e : W₁.toFun (collarPoint (θ k) z) = W.toFun (collarPoint (θ k) (ψ k z)) := by
      show W.toFun (Ψ (collarPoint (θ k) z)) = _
      rw [hΨ k hk1 hk2 z ((Complex.abs_re_le_norm z).trans_lt hzR)
        ((Complex.abs_im_le_norm z).trans_lt hzR), if_pos hk2]
    rwa [e]
  choose ρ hρ hρz using fun k => show ∃ ρ > (0 : ℝ), 1 ≤ k → k ≤ n → ∀ z : ℂ, ‖z‖ < ρ →
      (W₁.toFun (collarPoint (θ k) z) ∈ ⋃ i, range (b i) ↔ z.re = 0) ∧
        (z.re = 0 → 0 < z.im → ∃ r ∈ Ioo (0 : ℝ) 1, W₁.toFun (collarPoint (θ k) z) =
          radiusPoint c (s.pt k, s.dir k + 1) r) by
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · obtain ⟨ρ, hρ, he⟩ := Metric.eventually_nhds_iff.1 (hnear k hk.1 hk.2)
      exact ⟨ρ, hρ, fun _ _ z hz => he (by rwa [dist_zero_right])⟩
    · exact ⟨1, one_pos, fun w1 w2 => absurd ⟨w1, w2⟩ hk⟩
  set box : ℕ → Set CollarDomain :=
    fun k => interior (collarCoord (θ k) ⁻¹' Metric.ball 0 (ρ k))
  set K : Set CollarDomain := {p | (p.2.2 : ℝ) = 0 ∧ W₁.toFun p ∈ ⋃ i, range (b i)} \
    ⋃ k ∈ Finset.Icc 1 n, box k
  have hK : IsCompact K := by
    refine (IsClosed.sdiff ?_ (isOpen_biUnion fun k _ => isOpen_interior)).isCompact
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hd.upper_isEmbedding i).1.continuous).isClosed).preimage
          W₁.isEmbedding.continuous)
  have hKx : ∀ p ∈ K, (p.2.1 : ℝ) ≠ 0 := by
    rintro ⟨u, x, r⟩ ⟨⟨hr, hB⟩, hnb⟩ hx
    obtain rfl : x = midWidth := Subtype.ext hx
    obtain rfl : r = 0 := Subtype.ext hr
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    have hu : u = Circle.exp (2 * π * (t / (2 * π))) := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]
    have hWl : W₁.toFun (u, midWidth, 0) = loopPoint l (t / (2 * π)) := by
      rw [hu]; exact (W₁.apply_zero _ 0).trans (hGl 0 _)
    rw [hWl] at hB
    obtain ⟨k, hk, i, hki⟩ := hall _ ((h.1.2.2.2 _).2 (Or.inr
      ⟨Or.inr (mem_iUnion.2 ⟨0, mem_range_self _⟩), hB⟩))
    rw [hki, loopPoint_add_intCast] at hB
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun e => h.1.2.2.1 (by
      rw [← s.pt_zero, hpt 0 (Nat.zero_le _)]
      rwa [e] at hB)
    refine hnb (mem_biUnion (Finset.mem_Icc.2 ⟨hk1, hk⟩) ?_)
    rw [show u = Circle.exp (2 * π * θ k) by
      rw [hu, hki]; exact Circle.exp_eq_exp.2 ⟨i, by ring⟩]
    exact mem_interior_iff_mem_nhds.2
      (tendsto_collarCoord (θ k) (Metric.ball_mem_nhds 0 (hρ k)))
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > (0 : ℝ), ∀ p ∈ K, μ ≤ |(p.2.1 : ℝ)| := by
    rcases K.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (by rw [e]; exact notMem_empty p)⟩
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
        (f := fun p : CollarDomain => |(p.2.1 : ℝ)|) (by fun_prop)
      exact ⟨_, abs_pos.2 (hKx q hq), fun p hp => hmin hp⟩
  obtain ⟨η, hη, hηle⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ η < μ ∧ ∀ k, 1 ≤ k → k ≤ n → η < ρ k := by
    have hne : (insert 1 (insert μ ((Finset.Icc 1 n).image ρ))).Nonempty := Finset.insert_nonempty _ _
    refine ⟨(insert 1 (insert μ ((Finset.Icc 1 n).image ρ))).min' hne / 2, half_pos ?_, ?_, ?_, ?_⟩
    · refine (Finset.lt_min'_iff _ hne).2 fun y hy => ?_
      simp only [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | rfl | ⟨k, -, rfl⟩
      exacts [one_pos, hμ, hρ k]
    · linarith [Finset.min'_le _ (1 : ℝ) (Finset.mem_insert_self _ (insert μ ((Finset.Icc 1 n).image ρ)))]
    · have := Finset.min'_le (insert (1 : ℝ) (insert μ ((Finset.Icc 1 n).image ρ))) μ (by simp)
      linarith
    · intro k hk1 hk2
      have := Finset.min'_le (insert (1 : ℝ) (insert μ ((Finset.Icc 1 n).image ρ))) (ρ k)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem ρ (Finset.mem_Icc.2 ⟨hk1, hk2⟩))))
      linarith [hρ k]
  refine ⟨_, W₁.narrow ⟨hη, hηle.1⟩, ?_⟩
  have hfib : ∀ k, 1 ≤ k → k ≤ n → ∀ x : Icc (-1 : ℝ) 1,
      AnnulusCollar.scaleWidth ⟨hη, hηle.1⟩ (Circle.exp (2 * π * θ k), x, 0) =
        collarPoint (θ k) ⟨0, η * x⟩ ∧ ‖(⟨0, η * x⟩ : ℂ)‖ < ρ k := fun k hk1 hk2 x => by
    have hx : |η * (x : ℝ)| ≤ η := by
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 x.2)
    refine ⟨?_, ?_⟩
    · simp [AnnulusCollar.scaleWidth, collarPoint,
        projIcc_of_mem (show (-1 : ℝ) ≤ 1 by norm_num)
          (show η * (x : ℝ) ∈ Icc (-1 : ℝ) 1 from abs_le.1 (hx.trans hηle.1))]
    · exact ((Complex.norm_le_abs_re_add_abs_im _).trans (by simpa using hx)).trans_lt
        (hηle.2.2 k hk1 hk2)
  refine ⟨hmono, h0, h1, fun k hk => ?_, fun u x => ⟨fun hu => ?_, ?_⟩, fun k hk => ?_,
    fun k hk1 hk2 => ?_⟩
  · rw [hpt k (by omega)]
    exact ((W₁.narrow ⟨hη, hηle.1⟩).apply_zero _ 0).trans (hGl 0 _)
  · set p := AnnulusCollar.scaleWidth ⟨hη, hηle.1⟩ (u, x, 0)
    have hpx : |(p.2.1 : ℝ)| ≤ η := by
      show |η * (x : ℝ)| ≤ η
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 x.2)
    have hnot : p ∉ K := fun hp => by linarith [hμK p hp, hηle.2.1]
    obtain ⟨k, hk, hbox⟩ : ∃ k ∈ Finset.Icc 1 n, p ∈ box k := by
      by_contra hno
      push Not at hno
      exact hnot ⟨⟨rfl, hu⟩, fun hm => by
        obtain ⟨k, hk, hb⟩ := mem_iUnion₂.1 hm
        exact hno k hk hb⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    refine ⟨k, hk1, hk2, ?_⟩
    have hz : collarCoord (θ k) p ∈ Metric.ball (0 : ℂ) (ρ k) :=
      interior_subset (s := collarCoord (θ k) ⁻¹' Metric.ball 0 (ρ k)) hbox
    have hre := ((hρz k hk1 hk2 _ (by simpa using hz)).1.1
      (by rw [collarPoint_collarCoord (θ k) (show (p.2.2 : ℝ) = 0 from rfl)]; exact hu))
    have := exp_add_relAngle (θ k) p.1
    rw [show relAngle (θ k) p.1 = 0 from hre, add_zero] at this
    exact this.symm
  · rintro ⟨k, hk1, hk2, rfl⟩
    show W₁.toFun _ ∈ _
    rw [(hfib k hk1 hk2 x).1]
    exact (hρz k hk1 hk2 _ (hfib k hk1 hk2 x).2).1.2 rfl
  · obtain ⟨ε, hε, he⟩ := hfwd k hk
    refine ⟨ε, hε, fun t ht => ?_⟩
    obtain ⟨r, hr, e⟩ := (he t ht).1
    exact ⟨r, hr, ((W₁.narrow ⟨hη, hηle.1⟩).apply_zero _ 0).trans ((hGl 0 _).trans e)⟩
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    show ∃ r ∈ Ioo (0 : ℝ) 1, W₁.toFun _ = _
    rw [(hfib k hk1 hk2 x).1]
    exact (hρz k hk1 hk2 _ (hfib k hk1 hk2 x).2).2 rfl (mul_pos hη hx.1)

end FloerTheory.BorderedUniqueness
