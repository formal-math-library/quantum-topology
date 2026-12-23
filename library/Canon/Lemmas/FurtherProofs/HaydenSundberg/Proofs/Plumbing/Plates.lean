/-
Two parallel plates pushed into the four-ball form a split cap.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SplitCap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Attach
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Stretch
import Canon.Lemmas.Topology.CubeDisc
import Canon.Lemmas.Topology.ProductEnd

/-!
# Parallel plates

Two parallel squares in space, pushed into the ball, can be made flat discs: the squares become
round, then they are bent to the two polar caps of the unit sphere, and at last the depths are
adjusted.

## Main results

* `FurtherProofs.HaydenSundberg.IsSplitCap.of_homeomorph`.
* `FurtherProofs.HaydenSundberg.Plumbing.isSplitCap_plates`.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Homeomorphisms of the ball keep split caps. -/
theorem IsSplitCap.of_homeomorph {T T' : Set E4} (h : IsSplitCap T') (H : B4 ≃ₜ B4)
    (hT : T ⊆ closedBall 0 1) (hH : ∀ x : B4, (x : E4) ∈ T ↔ (H x : E4) ∈ T') : IsSplitCap T := by
  obtain ⟨-, f, M, M', hM, hM', hf⟩ := h
  refine ⟨hT, H.trans f, M, M', hM, hM', ?_⟩
  rw [← hf]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨H x, (hH x).1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨H.symm x, (hH _).2 (by rwa [H.apply_symm_apply]), by simp⟩

namespace Plumbing

section Levels

variable {X : Type*} [TopologicalSpace X] {a b : ℝ}

/-- The level `1 - a` goes to the level `1 - b`. -/
private def levelFun (h : IsStretch a b) (t : unitInterval) : unitInterval :=
  ⟨1 - bend (-1) 1 (-a) a (-b) b (1 - t), by
    have h0 : bend (-1) 1 (-a) a (-b) b 0 = 0 := by
      have h1 := h.slopes.2.1
      have h2 := h.le
      rw [h.apply_middle (by linarith) (by linarith)]
      linarith
    have h1 := h.monotone (sub_nonneg.2 t.2.2)
    have h2 := (h.monotone (sub_le_self 1 t.2.1)).trans_eq (h.apply_of_ge le_rfl)
    exact ⟨by linarith, by linarith⟩⟩

private theorem levelFun_eq_iff (h : IsStretch a b) {t : unitInterval} :
    (levelFun h t : ℝ) = 1 - b ↔ (t : ℝ) = 1 - a := by
  show 1 - bend (-1) 1 (-a) a (-b) b (1 - t) = _ ↔ _
  rw [sub_right_inj, h.eq_snd_iff, sub_eq_iff_eq_add, eq_sub_iff_add_eq', eq_comm]

private theorem levelFun_eq_zero_iff (h : IsStretch a b) {t : unitInterval} :
    levelFun h t = 0 ↔ t = 0 := by
  have h1 := h.apply_of_ge le_rfl
  have h2 : levelFun h 0 = 0 := Subtype.ext (by simp [levelFun, h1])
  refine ⟨fun h3 => Subtype.ext ?_, fun h3 => h3 ▸ h2⟩
  have h4 : 1 - bend (-1) 1 (-a) a (-b) b (1 - t) = 0 := congrArg Subtype.val h3
  have := h.strictMono.injective ((sub_eq_zero.1 h4).symm.trans h1.symm)
  show (t : ℝ) = 0
  linarith

private theorem levelFun_of_eq (h : IsStretch a b) (hab : b = a) (t : unitInterval) :
    levelFun h t = t := by
  subst hab
  exact Subtype.ext (by simp [levelFun, h.bend_self])

/-- Levels over a space. -/
private def levelMap {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, IsStretch (a x) (b x)) : X × unitInterval ≃ₜ X × unitInterval where
  toFun p := (p.1, levelFun (h p.1) p.2)
  invFun p := (p.1, levelFun (h p.1).symm p.2)
  left_inv p := Prod.ext rfl (Subtype.ext (by simp [levelFun, (h p.1).bend_bend]))
  right_inv p := Prod.ext rfl (Subtype.ext (by simp [levelFun, (h p.1).symm.bend_bend]))
  continuous_toFun := continuous_fst.prodMk <| continuous_induced_rng.2 <|
    continuous_const.sub <| continuous_bend (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) fun p => h p.1
  continuous_invFun := continuous_fst.prodMk <| continuous_induced_rng.2 <|
    continuous_const.sub <| continuous_bend (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) fun p => (h p.1).symm

end Levels

section Dome

/-- The height of the unit sphere over a point, with the unit disc as shadow of the polar cap. -/
private def domeHeight (w : ℂ) : ℝ := Real.sqrt (1 - 3 / 4 * min (‖w‖ ^ 2) 1)

private theorem domeHeight_sq (w : ℂ) : domeHeight w ^ 2 = 1 - 3 / 4 * min (‖w‖ ^ 2) 1 :=
  Real.sq_sqrt (by linarith [min_le_right (‖w‖ ^ 2) 1])

private theorem half_le_domeHeight (w : ℂ) : 1 / 2 ≤ domeHeight w :=
  Real.le_sqrt_of_sq_le (by linarith [min_le_right (‖w‖ ^ 2) 1])

private theorem continuous_domeHeight : Continuous domeHeight := by
  unfold domeHeight
  fun_prop

/-- The radius of the polar caps. -/
private def rim : ℝ := Real.sqrt (3 / 4)

private theorem rim_pos : 0 < rim := Real.sqrt_pos.2 (by norm_num)

private theorem rim_sq : rim ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)

/-- The planes at the heights `± 1` are bent over the unit sphere. -/
private def dome : ℝ × ℂ ≃ₜ E3 where
  toFun p := !₂[rim * p.2.re, rim * p.2.im, p.1 * domeHeight p.2]
  invFun z := (z 2 / domeHeight ⟨z 0 / rim, z 1 / rim⟩, ⟨z 0 / rim, z 1 / rim⟩)
  left_inv p := by
    have h2 : domeHeight p.2 ≠ 0 := by linarith [half_le_domeHeight p.2]
    simp [rim_pos.ne', h2]
  right_inv z := by
    have h2 : ∀ w, domeHeight w ≠ 0 := fun w => by linarith [half_le_domeHeight w]
    ext i
    fin_cases i
    · exact mul_div_cancel₀ _ rim_pos.ne'
    · exact mul_div_cancel₀ _ rim_pos.ne'
    · exact div_mul_cancel₀ _ (h2 _)
  continuous_toFun := by
    have := continuous_domeHeight
    fun_prop
  continuous_invFun := by
    have h1 := continuous_domeHeight
    have h2 : Continuous fun z : E3 => (⟨z 0 / rim, z 1 / rim⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun z : E3 => (z 0 / rim, z 1 / rim)) (by fun_prop)
    refine (Continuous.div (by fun_prop) (h1.comp h2) fun z => ?_).prodMk h2
    exact (one_half_pos.trans_le (half_le_domeHeight _)).ne'

/-- The two discs at the heights `± 1` go to the polar caps, at the height `domeHeight`. -/
private theorem dome_iff {c : ℝ} {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖dome (c, w)‖ = 1 ∧ |r * dome (c, w) 2| = 1 / 2 ↔
      |c| = 1 ∧ ‖w‖ ≤ 1 ∧ r = 1 / (2 * domeHeight w) := by
  have h0 := half_le_domeHeight w
  have h1 := domeHeight_sq w
  have hw := norm_nonneg w
  have h2 : ‖dome (c, w)‖ ^ 2 = 3 / 4 * ‖w‖ ^ 2 + (|c| * domeHeight w) ^ 2 := by
    rw [norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply, ← rim_sq, mul_pow, sq_abs]
    show (rim * w.re) ^ 2 + (rim * w.im) ^ 2 + (c * domeHeight w) ^ 2 = _
    ring
  have h3 : |r * dome (c, w) 2| = r * (|c| * domeHeight w) := by
    show |r * (c * domeHeight w)| = _
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ domeHeight w)]
  have hd : 0 ≤ |c| * domeHeight w := mul_nonneg (abs_nonneg c) (by linarith)
  rw [h3]
  constructor
  · rintro ⟨h4, h5⟩
    rw [h4] at h2
    have h6 : 1 / 2 ≤ |c| * domeHeight w := by nlinarith
    have h7 : ‖w‖ ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_left h7] at h1
    have h8 : |c| = 1 := by
      have : (|c| * domeHeight w) ^ 2 = domeHeight w ^ 2 := by linarith
      have := (sq_eq_sq₀ hd (by linarith)).1 this
      exact mul_right_cancel₀ (by linarith : domeHeight w ≠ 0) (this.trans (one_mul _).symm)
    refine ⟨h8, (sq_le_one_iff₀ hw).1 h7, ?_⟩
    rw [h8, one_mul] at h5
    rw [eq_div_iff (by linarith)]
    linarith
  · rintro ⟨h4, h5, h6⟩
    rw [min_eq_left ((sq_le_one_iff₀ hw).2 h5)] at h1
    rw [h4, one_mul] at h2 ⊢
    refine ⟨?_, ?_⟩
    · have h7 : ‖dome (c, w)‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7
    · rw [h6]
      field_simp

end Dome

/-- The two parallel flat discs with the last two coordinates exchanged. -/
private theorem isSplitCap_turned : IsSplitCap {x | ‖x‖ ≤ 1 ∧ |x 2| = 1 / 2 ∧ x 3 = 0} := by
  let e : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 2 3)
  refine isSplitCap_flat.of_homeomorph (e.toHomeomorph.subtype fun x => by simp)
    (fun x hx => mem_closedBall_zero_iff.2 hx.1) fun x => ?_
  show _ ↔ ‖e x‖ ≤ 1 ∧ ((x : E4) 2 = -1 / 2 ∨ (x : E4) 2 = 1 / 2) ∧ (x : E4) 3 = 0
  rw [e.norm_map, or_comm, neg_div, ← abs_eq (by norm_num)]
  rfl

/-- A point of the ball on one of these discs. -/
private theorem rayPoint_flat_iff {z : E3} {t : unitInterval} :
    |(rayPoint (stereoInv z, t) : E4) 2| = 1 / 2 ∧ (rayPoint (stereoInv z, t) : E4) 3 = 0 ↔
      ‖z‖ = 1 ∧ |(t : ℝ) * z 2| = 1 / 2 := by
  have h2 : (rayPoint (stereoInv z, t) : E4) 2 = t * (2 * z 2 / (‖z‖ ^ 2 + 1)) :=
    congrArg ((t : ℝ) * ·) (by rw [stereoInv_apply]; rfl)
  have h3 : (rayPoint (stereoInv z, t) : E4) 3 = t * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) :=
    congrArg ((t : ℝ) * ·) (by rw [stereoInv_apply]; rfl)
  have hn : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [h2, h3]
  constructor
  · rintro ⟨h, h'⟩
    have ht : (t : ℝ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul, abs_zero] at h
      norm_num at h
    have h4 : ‖z‖ ^ 2 = 1 := by
      have := (div_eq_zero_iff.1 ((mul_eq_zero.1 h').resolve_left ht)).resolve_right hn
      linarith
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4, ?_⟩
    rw [← h, h4]
    congr 2
    ring
  · rintro ⟨h, h'⟩
    rw [h]
    refine ⟨?_, by norm_num⟩
    rw [← h']
    congr 2
    ring

/-- **Parallel plates.**  Two parallel squares in space, pushed into the ball, are a split cap. -/
theorem isSplitCap_plates (χ : E3 ≃ₜ ℝ × ℝ × ℝ) {D : E3 → ℝ} (hD : Continuous D)
    (h : ∀ y, 0 < D y ↔ ‖(χ y).2‖ < 1) (h' : ∀ y, 0 ≤ D y ↔ ‖(χ y).2‖ ≤ 1) :
    IsSplitCap ((fun y => (2 / (2 + D y)) • (stereoInv y : E4)) ''
      {y | |(χ y).1| = 1 ∧ 0 ≤ D y}) := by
  obtain ⟨w, hw⟩ : ∃ w : E3 ≃ₜ ℝ × ℂ, ∀ y, (w y).1 = (χ y).1 ∧ ‖(w y).2‖ = ‖(χ y).2‖ := by
    refine ⟨χ.trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.finTwoArrow.symm.trans
      Canon.CubeBall.cubeToDisc)), fun y => ⟨rfl, ?_⟩⟩
    refine (Canon.CubeBall.norm_cubeToDisc _).trans (le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
      (max_le (norm_le_pi_norm (Homeomorph.finTwoArrow.symm (χ y).2) 0)
        (norm_le_pi_norm (Homeomorph.finTwoArrow.symm (χ y).2) 1)))
    fin_cases i
    exacts [norm_fst_le _, norm_snd_le _]
  -- the two depths
  let a : E3 → ℝ := fun y => (1 - 2 / (2 + max (D y) 0)) * cutoff 1 2 (χ y).1
  let b : E3 → ℝ := fun y => (1 - 1 / (2 * domeHeight (w y).2)) * cutoff 1 2 (χ y).1
  have hc : Continuous fun y => cutoff 1 2 (χ y).1 :=
    (continuous_cutoff 1 2).comp χ.continuous.fst
  have ha : Continuous a := (continuous_const.sub (Continuous.div continuous_const (by fun_prop)
    fun y => by positivity)).mul hc
  have hb : Continuous b := (continuous_const.sub (Continuous.div continuous_const
    (continuous_const.mul (continuous_domeHeight.comp w.continuous.snd))
    fun y => (mul_pos two_pos (one_half_pos.trans_le (half_le_domeHeight (w y).2))).ne')).mul hc
  have hab : ∀ y, IsStretch (a y) (b y) := fun y => by
    have h1 := half_le_domeHeight (w y).2
    have h2 := domeHeight_sq (w y).2
    have h3 := le_max_right (D y) 0
    obtain ⟨h4, h5⟩ := cutoff_mem 1 2 (χ y).1
    have h6 : 2 / (2 + max (D y) 0) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h7 : 1 / (2 * domeHeight (w y).2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h8 : 0 < 2 / (2 + max (D y) 0) := by positivity
    have h9 : 0 < 1 / (2 * domeHeight (w y).2) := by positivity
    refine isStretch_of_mem_Ico ⟨mul_nonneg (by linarith) h4,
      (mul_le_of_le_one_right (by linarith) h5).trans_lt (by linarith)⟩
      ⟨mul_nonneg (by linarith) h4,
        (mul_le_of_le_one_right (by linarith) h5).trans_lt (by linarith)⟩ ?_
    rw [mul_eq_zero, mul_eq_zero]
    refine or_congr_left ?_
    rw [sub_eq_zero, eq_div_iff (by linarith), sub_eq_zero, eq_div_iff (by linarith), one_mul,
      one_mul, add_eq_left, max_eq_right_iff, ← not_lt, h, ← (hw y).2, not_lt]
    constructor
    · intro h10
      rw [min_eq_right (one_le_pow₀ h10)] at h2
      nlinarith
    · intro h10
      by_contra! h11
      have : ‖(w y).2‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w y).2]
      rw [min_eq_left this.le] at h2
      nlinarith
  -- the plates are bent and get the depths of the flat discs
  obtain ⟨Ψ, hΨ, hΨ'⟩ := ProductEnd.exists_conjugate
    (isOpenEmbedding_stereoInv.prodMap (.id : IsOpenEmbedding (id : unitInterval → _)))
    (levelMap ha hb hab) (S := (χ.symm '' (Icc (-2) 2 ×ˢ closedBall 0 1)) ×ˢ univ)
    (((isCompact_Icc.prod (isCompact_closedBall 0 1)).image χ.symm.continuous).prod isCompact_univ)
    (by
      rintro ⟨y, t⟩ hy
      refine Prod.ext rfl (levelFun_of_eq (hab y) ?_ t)
      have h1 := (hab y).eq_iff
      rw [neg_eq_self, neg_eq_self] at h1
      suffices h0 : a y = 0 by rw [h1.1 h0, h0]
      by_contra h0
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h0
      refine hy ⟨⟨χ y, ⟨abs_le.1 (not_lt.1 fun h4 => h3 (cutoff_eq_zero one_lt_two h4.le)), ?_⟩,
        χ.symm_apply_apply y⟩, mem_univ _⟩
      refine mem_closedBall_zero_iff.2 ((h' y).1 (not_lt.1 fun h4 => h2 ?_))
      rw [max_eq_right h4.le]
      norm_num)
  obtain ⟨β, hβ, hβ'⟩ := exists_homeomorph_sphere_stereoInv (w.trans dome)
  have hΨy : ∀ y t, Ψ (stereoInv y, t) = (stereoInv y, levelFun (hab y) t) := fun y t => hΨ (y, t)
  have hΨp : ∀ t, Ψ (spherePole, t) = (spherePole, t) := fun t => hΨ' _ (by
    rintro ⟨p, hp⟩
    have := mem_range_self (f := stereoInv) p.1
    rw [range_stereoInv_eq_compl_pole] at this
    exact this (congrArg Prod.fst hp))
  have hu : ∀ u : S3, u = spherePole ∨ ∃ y, u = stereoInv y := fun u => by
    by_cases h1 : u = spherePole
    · exact .inl h1
    · have : u ∈ range stereoInv := by rwa [range_stereoInv_eq_compl_pole]
      exact .inr (this.imp fun _ h => h.symm)
  obtain ⟨R, hR⟩ := exists_rayMap (Ψ.trans (β.prodCongr (Homeomorph.refl _))) fun ⟨u, t⟩ => by
    show (Ψ (u, t)).2 = 0 ↔ t = 0
    rcases hu u with rfl | ⟨y, rfl⟩
    · rw [hΨp]
    · rw [hΨy]
      exact levelFun_eq_zero_iff (hab y)
  have hT : ∀ y, 0 ≤ D y → ‖(2 / (2 + D y)) • (stereoInv y : E4)‖ = 2 / (2 + D y) := fun y hy => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv y).2, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hR1 : ∀ x : B4, (R x : E4) ∈ {x : E4 | ‖x‖ ≤ 1 ∧ |x 2| = 1 / 2 ∧ x 3 = 0} ↔
      |(R x : E4) 2| = 1 / 2 ∧ (R x : E4) 3 = 0 := fun x =>
    and_iff_right (mem_closedBall_zero_iff.1 (R x).2)
  refine isSplitCap_turned.of_homeomorph R ?_ fun x => ?_
  · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    rw [mem_closedBall_zero_iff, hT y hy]
    exact (div_le_one (by linarith)).2 (by linarith)
  obtain ⟨⟨u, t⟩, rfl⟩ := surjective_rayPoint x
  have hmem : (rayPoint (u, t) : E4) ∈ (fun y => (2 / (2 + D y)) • (stereoInv y : E4)) ''
      {y | |(χ y).1| = 1 ∧ 0 ≤ D y} ↔
        ∃ y, u = stereoInv y ∧ |(χ y).1| = 1 ∧ 0 ≤ D y ∧ (t : ℝ) = 2 / (2 + D y) := by
    constructor
    · rintro ⟨y, ⟨hy1, hy⟩, he⟩
      have h1 : (t : ℝ) = 2 / (2 + D y) := by rw [← hT y hy, ← norm_rayPoint (u, t), ← he]
      have h2 : (t : ℝ) ≠ 0 := by rw [h1]; positivity
      exact ⟨y, Subtype.ext (smul_right_injective E4 h2 (he.symm.trans
        (congrArg (· • (stereoInv y : E4)) h1.symm))), hy1, hy, h1⟩
    · rintro ⟨y, rfl, hy1, hy, h1⟩
      exact ⟨y, ⟨hy1, hy⟩, congrArg (· • (stereoInv y : E4)) h1.symm⟩
  rw [hmem, hR1, hR]
  rcases hu u with rfl | ⟨y, rfl⟩
  · refine iff_of_false (fun ⟨y, hy, _⟩ => ?_) fun h1 => ?_
    · have := mem_range_self (f := stereoInv) y
      rw [range_stereoInv_eq_compl_pole] at this
      exact this hy.symm
    · have h2 : |(rayPoint (β (Ψ (spherePole, t)).1, (Ψ (spherePole, t)).2) : E4) 2| = 1 / 2 := h1.1
      rw [hΨp, hβ'] at h2
      simp [rayPoint, spherePole] at h2
  · show _ ↔ |(rayPoint (β (Ψ (stereoInv y, t)).1, (Ψ (stereoInv y, t)).2) : E4) 2| = 1 / 2 ∧
      (rayPoint (β (Ψ (stereoInv y, t)).1, (Ψ (stereoInv y, t)).2) : E4) 3 = 0
    rw [hΨy, hβ, rayPoint_flat_iff]
    refine Iff.trans ?_ (dome_iff (c := (w y).1) (w := (w y).2) (levelFun (hab y) t).2.1
      (levelFun (hab y) t).2.2).symm
    rw [(hw y).1, (hw y).2, ← h']
    have h2 : |(χ y).1| = 1 → 0 ≤ D y →
        ((t : ℝ) = 2 / (2 + D y) ↔ levelFun (hab y) t = 1 / (2 * domeHeight (w y).2)) := by
      intro h2 h3
      have h4 : 1 - a y = 2 / (2 + D y) := by
        simp only [a, cutoff_eq_one one_lt_two h2.le, mul_one, sub_sub_cancel, max_eq_left h3]
      have h5 : 1 - b y = 1 / (2 * domeHeight (w y).2) := by
        simp only [b, cutoff_eq_one one_lt_two h2.le, mul_one, sub_sub_cancel]
      rw [← h4, ← h5, levelFun_eq_iff]
    constructor
    · rintro ⟨z, hz, h3, h4, h5⟩
      obtain rfl := stereoInv_injective hz
      exact ⟨h3, h4, (h2 h3 h4).1 h5⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨y, rfl, h3, h4, (h2 h3 h4).2 h5⟩

end Plumbing

end FurtherProofs.HaydenSundberg
