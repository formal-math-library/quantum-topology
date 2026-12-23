/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.PictureRemoval
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# Arcs that turn back in front of a wall

Let a web show in a half-ball at a wall only an arc with both ends on the wall, which moves in one
direction along the wall and turns back once.  The arc is isotopic to the standard one, so it can be
removed from the web, with a factor that is zero unless the states of its ends are conjugate.

## Main results

* `FurtherTheorems.SLnInjective.exists_smul_of_hasPicture_arc`: the removal of the arc.
-/

open scoped Manifold ContDiff
open Set Real Skein Skein.WallTangle Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-! ### Curves that turn back once -/

/-- The velocity `(x, y)` at the time `t` of a curve that moves in the direction `σ` along the wall
and leaves the wall before the time `0` and approaches it afterwards where it does not move along
it. -/
def IsTurning (σ t x y : ℝ) : Prop :=
  0 ≤ σ * y ∧ (y = 0 → t * x < 0)

variable {σ t x y x' y' r : ℝ}

/-- Curves that turn back once can be interpolated. -/
theorem IsTurning.interpolate (hσ : σ ≠ 0) (h : IsTurning σ t x y) (h' : IsTurning σ t x' y')
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsTurning σ t ((1 - r) * x + r * x') ((1 - r) * y + r * y') := by
  have h1 := mul_nonneg (sub_nonneg.2 hr.2) h.1
  have h2 := mul_nonneg hr.1 h'.1
  refine ⟨by linarith, fun h0 => ?_⟩
  have h3 : (1 - r) * (σ * y) + r * (σ * y') = 0 := by linear_combination σ * h0
  have h4 : (1 - r) * (σ * y) = 0 := by linarith
  have h5 : r * (σ * y') = 0 := by linarith
  rcases hr.1.eq_or_lt with rfl | h0
  · simpa using h.2 (by simpa [hσ] using h4)
  · have h6 := h'.2 (by simpa [hσ, h0.ne'] using h5)
    rcases hr.2.eq_or_lt with rfl | h1
    · simpa using h6
    · have h7 := h.2 (by simpa [hσ, (sub_pos.2 h1).ne'] using h4)
      nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 h7), mul_pos h0 (neg_pos.2 h6)]

/-- A curve that turns back once passes every point once. -/
theorem injOn_of_isTurning (hσ : σ ≠ 0) {g g' : ℝ → ModelVec} (hd : ∀ t, HasDerivAt g (g' t) t)
    {J : Set ℝ} (hJ : Convex ℝ J) (h : ∀ t ∈ J, IsTurning σ t ((g' t).1 0) ((g' t).1 1)) :
    InjOn g J := by
  have hc : ∀ (l : Fin 2) t, HasDerivAt (fun t => (g t).1 l) ((g' t).1 l) t := fun l t =>
    ((EuclideanSpace.proj l).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt t (hd t)
  suffices key : ∀ p ∈ J, ∀ q ∈ J, p < q → g p ≠ g q by
    intro p hp q hq he
    rcases lt_trichotomy p q with hpq | hpq | hpq
    exacts [(key p hp q hq hpq he).elim, hpq, (key q hq p hp hpq he.symm).elim]
  intro p hp q hq hpq he
  have hsub : Icc p q ⊆ J := hJ.ordConnected.out hp hq
  -- the curve does not move along the wall
  have hmono : MonotoneOn (fun t => σ * (g t).1 1) (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun t _ => ((hc 1 t).const_mul σ).continuousAt.continuousWithinAt)
      (fun t _ => ((hc 1 t).const_mul σ).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [((hc 1 t).const_mul σ).deriv]
    exact (h t (hsub (interior_subset ht))).1
  have hconst : ∀ t ∈ Icc p q, (g t).1 1 = (g p).1 1 := fun t ht => by
    have h1 := hmono (left_mem_Icc.2 hpq.le) ht ht.1
    have h2 := hmono ht (right_mem_Icc.2 hpq.le) ht.2
    simp only [← he] at h2
    exact mul_left_cancel₀ hσ (le_antisymm h2 h1)
  have hzero : ∀ t ∈ Ioo p q, t * (g' t).1 0 < 0 := fun t ht => by
    refine (h t (hsub (Ioo_subset_Icc_self ht))).2 ?_
    refine (hc 1 t).unique ((hasDerivAt_const t ((g p).1 1)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hconst u (Ioo_subset_Icc_self hu)
  -- so it moves away from the wall or towards it
  have h0 : (0 : ℝ) ∉ Ioo p q := fun h => by simpa using hzero 0 h
  have hx : (g p).1 0 = (g q).1 0 := by rw [he]
  have hcont : ContinuousOn (fun t => (g t).1 0) (Icc p q) := fun t _ =>
    (hc 0 t).continuousAt.continuousWithinAt
  rcases le_or_gt q 0 with hq0 | hq0
  · refine (strictMonoOn_of_deriv_pos (convex_Icc p q) hcont (fun t ht => ?_)
      (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq).ne hx
    rw [interior_Icc] at ht
    rw [(hc 0 t).deriv]
    have := hzero t ht
    have ht0 : t < 0 := ht.2.trans_le hq0
    exact pos_of_mul_neg_right this ht0.le
  · have hp0 : 0 ≤ p := le_of_not_gt fun hp0 => h0 ⟨hp0, hq0⟩
    refine (strictAntiOn_of_deriv_neg (convex_Icc p q) hcont (fun t ht => ?_)
      (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq).ne hx.symm
    rw [interior_Icc] at ht
    rw [(hc 0 t).deriv]
    exact neg_of_mul_neg_right (hzero t ht) (hp0.trans ht.1.le)

/-- The standard arc turns back once. -/
theorem isTurning_turnVelocity {a b : ℝ} (hab : a ≠ b) (hA hB t : ℝ) :
    IsTurning (b - a) t ((turnVelocity a b hA hB t).1 0) ((turnVelocity a b hA hB t).1 1) := by
  show 0 ≤ (b - a) * deriv (turnY a b) t ∧ (deriv (turnY a b) t = 0 → t * deriv turnX t < 0)
  rw [deriv_turnY, ← mul_assoc]
  refine ⟨mul_nonneg (mul_self_nonneg _)
    (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)), fun h => ?_⟩
  have h1 : deriv smoothTransition ((t + 1) / 2) = 0 := by
    simpa [sub_ne_zero.2 hab.symm] using h
  have h2 : HasDerivAt (fun t : ℝ => smoothTransition ((t + 1) / 2)) 0 t := by
    refine (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2)).congr_deriv ?_
    rw [id, h1, zero_mul]
  have h3 : HasDerivAt turnX (1 - 2 * smoothTransition ((t + 1) / 2)) t := by
    refine ((((((hasDerivAt_id t).const_mul 2).mul (h2.sub_const (1 / 2)))).const_add 1).const_sub
      (5 / 2)).congr_deriv ?_
    simp
    ring
  rw [h3.deriv]
  rcases lt_or_ge (-1) t with h4 | h4
  · rcases lt_or_ge t 1 with h5 | h5
    · exact absurd h1 (RibbonGraphB.deriv_smoothTransition_pos ⟨by linarith, by linarith⟩).ne'
    · rw [smoothTransition.one_of_one_le (by linarith)]
      linarith
  · rw [smoothTransition.zero_of_nonpos (by linarith)]
    linarith

/-- The arch of a framed tangle turns back once. -/
theorem isTurning_smoothHump {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IsTurning 1 (t - 1 / 2) (c * deriv TangleB.Curve.smoothHump t)
      (deriv TangleB.Curve.smoothStep t) := by
  refine ⟨by simpa using TangleB.Curve.deriv_smoothStep_nonneg t, fun h => ?_⟩
  rw [(TangleB.Curve.smoothHump_hasDerivAt t).deriv, h, mul_zero, add_zero]
  rcases lt_trichotomy t (1 / 2) with h1 | rfl | h1
  · have := TangleB.Curve.smoothStep_lt_half h1
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 h1) (sub_pos.2 this))]
  · rw [TangleB.Curve.smoothStep_hasDerivAt_half.deriv] at h
    norm_num at h
  · have := TangleB.Curve.half_lt_smoothStep h1
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 h1) (sub_pos.2 this))]

/-- Only the sign of the direction matters. -/
theorem IsTurning.congr {τ : ℝ} (hσ : 0 < σ * τ) (h : IsTurning σ t x y) : IsTurning τ t x y := by
  refine ⟨?_, h.2⟩
  have h1 : 0 ≤ σ * τ * (τ * y) := by
    have := mul_nonneg (sq_nonneg τ) h.1
    linarith [show σ * τ * (τ * y) = τ ^ 2 * (σ * y) by ring]
  exact nonneg_of_mul_nonneg_right h1 hσ

/-- An arc that turns back once is a tangle. -/
theorem isTangle_of_isTurning {n : ℕ} {side : Fin 0 → Bool} {line h : Fin 0 → ℝ}
    {st : Fin 0 → Fin n} {sA sB : Fin n} (hσ : σ ≠ 0) {g g' : ℝ → ModelVec}
    (hd : ∀ t, HasDerivAt g (g' t) t) (hg : ContDiff ℝ ∞ g)
    (hbox : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), g t ∈ box)
    (hpos : ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), 0 < (g t).1 0) (hA : (g (-3 / 2)).1 0 = 0)
    (hB : (g (3 / 2)).1 0 = 0)
    (ht : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), IsTurning σ t ((g' t).1 0) ((g' t).1 1))
    (hne : (g (-3 / 2)).2 ≠ (g (3 / 2)).2) :
    IsTangle side line (arcTangle side line h g st sA sB) := by
  have hend : ∀ t, (g t).1 0 = 0 → g t = (!₂[0, (g t).1 1], (g t).2) := fun t h0 => by
    refine Prod.ext ?_ rfl
    ext l
    fin_cases l
    exacts [h0, rfl]
  refine isTangle_arc (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hd hg
    (fun t h' hz => ?_) hbox hpos (injOn_of_isTurning hσ hd (convex_Icc _ _) ht)
    (fun i => i.elim0) (hend _ hA) (hend _ hB) fun i j hij => ?_
  · have h1 := (ht t h').2 (by rw [hz]; rfl)
    rw [hz] at h1
    simp at h1
  · induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => induction j using Fin.addCases with
      | left j => exact j.elim0
      | right j =>
        rw [Fin.append_right, Fin.append_right] at hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne |
          exact absurd hij hne.symm

/-! ### The removal -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v : Rˣ} {ψ : EuclideanHalfSpace 2 → S}
  {φ : ℝ → ℝ}

/-- The value of a standard arc. -/
theorem exists_mk_plug_turn {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {loc : Fin 0 → Fin nE × Bool}
    {δ line h : Fin 0 → ℝ} (hbase : IsBase o ψ φ n c e loc δ line) (s : Fin nE → Bool → Fin n)
    {st : Fin 0 → Fin n} (d p : Bool) {sA sB : Fin n}
    (hT : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h (bif d then -1 / 2 else 1 / 2)
        (bif d then 1 / 2 else -1 / 2) (bif p then -1 / 2 else 1 / 2)
        (bif p then 1 / 2 else -1 / 2) st sA sB))
    (hL : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line line h st)) :
    ∃ a : R, (sB ≠ Fin.rev sA → a = 0) ∧ StatedSLnSkein.mk o R v (hbase.plug s hT) =
      a • StatedSLnSkein.mk o R v (hbase.plug s hL) := by
  rcases Bool.eq_or_eq_not p d with rfl | rfl
  · refine ⟨_, fun hs => ?_, hbase.mk_plug_turn_neg (R := R) (v := v) s (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by cases p <;> norm_num)
      (by cases p <;> norm_num) (by cases p <;> norm_num) (by cases p <;> norm_num)
      (by cases p <;> norm_num) (by cases p <;> norm_num) (by cases p <;> norm_num)
      (fun i => i.elim0) (fun i => i.elim0) hT hL⟩
    have hs' : sA ≠ Fin.rev sB := fun h => hs (by rw [h, Fin.rev_rev])
    simp [capWeight, hs, hs']
  · cases d
    · refine ⟨_, fun hs => ?_, hbase.mk_plug_turn_pos (R := R) (v := v) (d := false) (sA := sB)
        (sB := sA) s hT hL⟩
      exact if_neg fun h => hs (by rw [h, Fin.rev_rev])
    · exact ⟨_, fun hs => if_neg hs, hbase.mk_plug_turn_pos (R := R) (v := v) (d := true) (sA := sA)
        (sB := sB) s hT hL⟩

/-- Removing an arc that turns back once, run through by `[-3/2, 3/2]`. -/
theorem exists_smul_of_hasPicture_arcTangle [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hφ : IsHeightChange φ) {W : FramedWeb I S n} (hσ : σ ≠ 0) {g g' : ℝ → ModelVec}
    (hd : ∀ t, HasDerivAt g (g' t) t) (hg : ContDiff ℝ ∞ g)
    (hlt : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), (∀ l, |(g t).1 l| < 3) ∧ |(g t).2| < 3)
    (hpos : ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), 0 < (g t).1 0) (hA : (g (-3 / 2)).1 0 = 0)
    (hB : (g (3 / 2)).1 0 = 0)
    (ht : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), IsTurning σ t ((g' t).1 0) ((g' t).1 1))
    (hne : (g (-3 / 2)).2 ≠ (g (3 / 2)).2) {sA sB : Fin n} {T : Data n 0 1}
    (hT : T = arcTangle Fin.elim0 Fin.elim0 Fin.elim0 g Fin.elim0 sA sB)
    (hpic : W.HasPicture (Prod.map ψ φ) standardHalfBall (frames T) (vertices Fin.elim0 T)
      (states Fin.elim0 T))
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ φ '' standardHalfBall, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψ 0) →
      p.2 ∉ φ '' Icc (-3) 3) :
    ∃ X : FramedWeb I S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ φ '' standardHalfBall) ∧
      X.vertices = W.vertices \ Prod.map ψ φ '' standardHalfBall ∧
      (∀ l, X.states l = W.states l \ Prod.map ψ φ '' standardHalfBall) ∧
      ∃ a : R, (sB ≠ Fin.rev sA → a = 0) ∧
        StatedSLnSkein.mk o R v W = a • StatedSLnSkein.mk o R v X := by
  subst hT
  obtain ⟨d, hdσ⟩ : ∃ d : Bool, 0 < σ * ((bif d then 1 / 2 else -1 / 2) -
      (bif d then -1 / 2 else 1 / 2)) := by
    rcases lt_or_gt_of_ne hσ with h | h
    · exact ⟨false, by norm_num; linarith⟩
    · exact ⟨true, by norm_num; linarith⟩
  obtain ⟨p, hp⟩ : ∃ p : Bool, 0 < ((g (3 / 2)).2 - (g (-3 / 2)).2) *
      ((bif p then 1 / 2 else -1 / 2) - (bif p then -1 / 2 else 1 / 2)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨true, by norm_num; linarith⟩
    · exact ⟨false, by norm_num; linarith⟩
  set a : ℝ := bif d then -1 / 2 else 1 / 2 with ha
  set b : ℝ := bif d then 1 / 2 else -1 / 2 with hb
  set k : ℝ := bif p then -1 / 2 else 1 / 2 with hk
  set k' : ℝ := bif p then 1 / 2 else -1 / 2 with hk'
  have hab : a ≠ b := fun h => by simp [h] at hdσ
  have hle : |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2 ∧ |k| ≤ 1 / 2 ∧ |k'| ≤ 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ha, hb, hk, hk'] <;> cases d <;> cases p <;>
      norm_num [abs_le]
  have h0 : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), 0 ≤ (g t).1 0 := fun t h => by
    rcases h.1.eq_or_lt with rfl | h1
    · exact hA.ge
    · rcases h.2.eq_or_lt with rfl | h2
      exacts [hB.ge, (hpos t ⟨h1, h2⟩).le]
  -- the interpolation between the arc and the standard one
  let G : ℝ → ℝ → ModelVec := fun r t => (1 - r) • g t + r • turnPoint a b k k' t
  have hGd : ∀ r t, HasDerivAt (G r) ((1 - r) • g' t + r • turnVelocity a b k k' t) t := fun r t =>
    ((hd t).const_smul (1 - r)).add ((hasDerivAt_turnPoint a b k k' t).const_smul r)
  have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).smul (hg.comp contDiff_snd)).add
      (contDiff_fst.smul ((contDiff_turnPoint a b k k').comp contDiff_snd))
  have hGT : ∀ (side : Fin 0 → Bool) (line : Fin 0 → ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      IsTangle side line (arcTangle side line Fin.elim0 (G r) Fin.elim0 sA sB) := by
    intro side line r hr
    obtain ⟨h1, h2⟩ : 0 ≤ 1 - r ∧ 0 ≤ r := ⟨sub_nonneg.2 hr.2, hr.1⟩
    refine isTangle_of_isTurning hσ (hGd r) (hGs.comp (contDiff_const.prodMk contDiff_id))
      (fun t h => ?_) (fun t h => ?_) ?_ ?_ (fun t h => ?_) fun h => ?_
    · obtain ⟨p0, pl, ph⟩ := turnPoint_mem_box (hA := k) (hB := k')
        (hle.1.trans (by norm_num)) (hle.2.1.trans (by norm_num))
        (hle.2.2.1.trans (by norm_num)) (hle.2.2.2.trans (by norm_num)) h
      exact ⟨add_nonneg (mul_nonneg h1 (h0 t h)) (mul_nonneg h2 p0),
        fun l => abs_interp_le ((hlt t h).1 l).le (pl l) hr, abs_interp_le (hlt t h).2.le ph hr⟩
    · show 0 < (1 - r) * (g t).1 0 + r * turnX t
      rcases h2.eq_or_lt with rfl | h3
      · simpa using hpos t h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (hpos t h).le) (mul_pos h3 (turnX_pos h))
    · show (1 - r) * (g (-3 / 2)).1 0 + r * (turnPoint a b k k' (-3 / 2)).1 0 = 0
      rw [hA, turnPoint_start]
      simp
    · show (1 - r) * (g (3 / 2)).1 0 + r * (turnPoint a b k k' (3 / 2)).1 0 = 0
      rw [hB, turnPoint_end]
      simp
    · exact (ht t h).interpolate hσ ((isTurning_turnVelocity hab k k' t).congr (by linarith)) hr
    · have h3 : (1 - r) * (g (-3 / 2)).2 + r * k = (1 - r) * (g (3 / 2)).2 + r * k' := by
        have := h
        simp only [G, turnPoint_start, turnPoint_end] at this
        exact this
      have h4 : (1 - r) * (((g (3 / 2)).2 - (g (-3 / 2)).2) * (k' - k)) + r * (k' - k) ^ 2 = 0 := by
        linear_combination (k - k') * h3
      have h5 : 0 < (k' - k) ^ 2 := sq_pos_iff.2 fun h => by simp [h] at hp
      rcases h2.eq_or_lt with rfl | h6
      · simp at h4
        exact hp.ne' (by simpa using h4)
      · linarith [mul_nonneg h1 hp.le, mul_pos h6 h5]
  have hG0 : G 0 = g := funext fun t => by simp [G]
  have hG1 : G 1 = turnPoint a b k k' := funext fun t => by simp [G]
  -- the arc is a tangle in the web
  have hT := hGT Fin.elim0 Fin.elim0 0 (left_mem_Icc.2 zero_le_one)
  rw [hG0] at hT
  have htime : ∀ τ ∈ Icc (0 : ℝ) 1, 3 * τ - 3 / 2 ∈ Icc (-3 / 2 : ℝ) (3 / 2) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨nC, nE, c, e, s, hbase, hof, hov, hos, hplug⟩ :=
    StatedSLnSkein.exists_plug_eq_of_hasPicture hψ hφ hT (fun q τ hτ => by
      rcases q with q | q
      exacts [q.elim0, hlt _ (htime τ hτ)]) (fun q => by
      rcases q with q | q
      · exact q.elim0
      · refine ⟨false, ?_⟩
        rw [endPos_arc_inr]
        exact hA) hpic hcons
  have hL : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0
      (levelTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0 Fin.elim0
        Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) :=
    isTangle_level (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  have hdef := hbase.deformation_plug s (hGT _ Fin.elim0) (fun q => ?_)
    (fun q => continuousOn_const) rfl
  swap
  · rcases q with q | q
    · exact q.elim0
    · exact (hGs.comp (contDiff_fst.prodMk
        ((contDiff_const.mul contDiff_snd).sub contDiff_const))).contDiffOn
  have hside : (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) = Fin.elim0 :=
    funext fun i => i.elim0
  have eW : hbase.plug s (hGT _ Fin.elim0 0 ⟨le_rfl, zero_le_one⟩) = W := by
    rw [← hplug (by rw [hside]; exact hT)]
    congr 1
    rw [hside, hG0]
  have hT1 : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0
      (turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0 Fin.elim0 a b k k'
        Fin.elim0 sA sB) := by
    have := hGT (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0 1
      ⟨zero_le_one, le_rfl⟩
    rwa [hG1] at this
  have eT : hbase.plug s (hGT _ Fin.elim0 1 ⟨zero_le_one, le_rfl⟩) = hbase.plug s hT1 := by
    congr 1
    rw [hG1]
    rfl
  obtain ⟨x, hx, hmk⟩ := exists_mk_plug_turn (R := R) (v := v) hbase s d p hT1 hL
  refine ⟨hbase.plug s hL, ?_, ?_, fun l => ?_, x, hx, ?_⟩
  · simp only [IsBase.plug, hbase.webFrames_plug hL, hof]
    rw [show frames (levelTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0
      Fin.elim0 Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) = ∅ from
        iUnion_eq_empty.2 fun a => by rcases a with i | i <;> exact i.elim0,
      image_empty, union_empty]
  · simp only [IsBase.plug, hbase.webVertices_plug hL, hov]
    refine union_eq_left.2 ?_
    rintro _ ⟨_, ⟨⟨i | i, b⟩, -⟩, -⟩ <;> exact i.elim0
  · simp only [IsBase.plug, hbase.webStates_plug hL, hos]
    refine union_eq_left.2 ?_
    rintro _ ⟨_, ⟨⟨i | i, b⟩, -⟩, -⟩ <;> exact i.elim0
  · rw [← hmk, ← eT, ← eW]
    exact StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hdef)

/-- **Removing an arc that turns back in front of a wall.**  Let a web show in a half-ball at a wall
only an arc with both ends on the wall, which moves in one direction along the wall and turns back
once, and let it have no other end on this wall at these heights.  Then its class is a multiple of
that of the web without the arc, and zero unless the states at the ends are conjugate. -/
theorem exists_smul_of_hasPicture_arc [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hφ : IsHeightChange φ) {W : FramedWeb I S n} {X Y Z : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (hlt : ∀ t ∈ Icc t₀ t₁, X t < 3 ∧ |Y t| < 3 ∧ |Z t| < 3) (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < X t)
    (h₀ : X t₀ = 0) (h₁ : X t₁ = 0) (hσ : σ ≠ 0)
    (ht : ∀ t ∈ Icc t₀ t₁, IsTurning σ (t - (t₀ + t₁) / 2) (deriv X t) (deriv Y t))
    (hne : Z t₀ ≠ Z t₁) {b : Bool} {s₀ s₁ : Fin n}
    (hpic : W.HasPicture (Prod.map ψ φ) standardHalfBall
      (oriented b (framedPoints (halfCurve X Y Z) (Icc t₀ t₁))) ∅ fun l =>
        {p | s₀ = l ∧ p = (halfPoint 0 (Y t₀), Z t₀) ∨ s₁ = l ∧ p = (halfPoint 0 (Y t₁), Z t₁)})
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ φ '' standardHalfBall, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψ 0) →
      p.2 ∉ φ '' Icc (-3) 3) :
    ∃ X : FramedWeb I S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ φ '' standardHalfBall) ∧
      X.vertices = W.vertices \ Prod.map ψ φ '' standardHalfBall ∧
      (∀ l, X.states l = W.states l \ Prod.map ψ φ '' standardHalfBall) ∧
      ∃ a : R, (s₁ ≠ Fin.rev s₀ → a = 0) ∧
        StatedSLnSkein.mk o R v W = a • StatedSLnSkein.mk o R v X := by
  set β : ℝ := bif b then 1 else -1 with hβ
  have hββ : β * β = 1 := by cases b <;> norm_num [hβ]
  set c : ℝ := (t₁ - t₀) / 3 with hc
  have hc0 : 0 < c := by linarith
  let P : ℝ → ModelVec := fun t => (!₂[X t, Y t], Z t)
  let P' : ℝ → ModelVec := fun t => (!₂[deriv X t, deriv Y t], deriv Z t)
  have hPd : ∀ t, HasDerivAt P (P' t) t := fun t => by
    refine HasDerivAt.prodMk ?_ (hZ.differentiable (by simp) t).hasDerivAt
    have h : HasDerivAt (fun u => ![X u, Y u]) ![deriv X t, deriv Y t] t :=
      hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨(hX.differentiable (by simp) t).hasDerivAt,
        (hY.differentiable (by simp) t).hasDerivAt⟩)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h
  have hPs : ContDiff ℝ ∞ P := by
    refine ContDiff.prodMk ?_ hZ
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [hX, hY]
  let u : ℝ → ℝ := fun t => (t₀ + t₁) / 2 + β * c * t
  have hud : ∀ t, HasDerivAt u (β * c) t := fun t =>
    (((hasDerivAt_id t).const_mul (β * c)).const_add ((t₀ + t₁) / 2)).congr_deriv (mul_one _)
  have hus : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hu : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), u t ∈ Icc t₀ t₁ := fun t h => by
    cases b <;> simp only [u, hβ, hc] <;> constructor <;> norm_num <;> nlinarith [h.1, h.2]
  have hu' : ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), u t ∈ Ioo t₀ t₁ := fun t h => by
    cases b <;> simp only [u, hβ, hc] <;> constructor <;> norm_num <;> nlinarith [h.1, h.2]
  have huA : u (-3 / 2) = bif b then t₀ else t₁ := by
    cases b <;> simp only [u, hβ, hc, cond_true, cond_false] <;> ring
  have huB : u (3 / 2) = bif b then t₁ else t₀ := by
    cases b <;> simp only [u, hβ, hc, cond_true, cond_false] <;> ring
  have hX0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ X t := fun t h => by
    rcases h.1.eq_or_lt with rfl | h1
    · exact h₀.ge
    · rcases h.2.eq_or_lt with rfl | h2
      exacts [h₁.ge, (hpos t ⟨h1, h2⟩).le]
  have hgd : ∀ t, HasDerivAt (P ∘ u) ((β * c) • P' (u t)) t := fun t => (hPd _).scomp t (hud t)
  have hbox : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
      (∀ l, |((P ∘ u) t).1 l| < 3) ∧ |((P ∘ u) t).2| < 3 := fun t h => by
    obtain ⟨h1, h2, h3⟩ := hlt _ (hu t h)
    refine ⟨fun l => ?_, h3⟩
    fin_cases l
    exacts [(abs_of_nonneg (hX0 _ (hu t h))).trans_lt h1, h2]
  have hA : (P ∘ u) (-3 / 2) = (!₂[0, Y (bif b then t₀ else t₁)], Z (bif b then t₀ else t₁)) := by
    simp only [Function.comp, huA, P]
    cases b <;> simp [h₀, h₁]
  have hB : (P ∘ u) (3 / 2) = (!₂[0, Y (bif b then t₁ else t₀)], Z (bif b then t₁ else t₀)) := by
    simp only [Function.comp, huB, P]
    cases b <;> simp [h₀, h₁]
  have hturn : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), IsTurning (σ * β) t (((β * c) • P' (u t)).1 0)
      (((β * c) • P' (u t)).1 1) := fun t h => by
    obtain ⟨h1, h2⟩ := ht _ (hu t h)
    refine ⟨?_, fun h0 => ?_⟩
    · show 0 ≤ σ * β * (β * c * deriv Y (u t))
      linarith [mul_nonneg hc0.le h1, show σ * β * (β * c * deriv Y (u t)) =
        c * (σ * deriv Y (u t)) by linear_combination (σ * c * deriv Y (u t)) * hββ]
    · have h3 := h2 (by simpa [hc0.ne', show β ≠ 0 from fun h => by simp [h] at hββ] using
        (show β * c * deriv Y (u t) = 0 from h0))
      show t * (β * c * deriv X (u t)) < 0
      simp only [u, add_sub_cancel_left] at h3
      linarith
  set T : Data n 0 1 := arcTangle Fin.elim0 Fin.elim0 Fin.elim0 (P ∘ u) Fin.elim0
    (bif b then s₀ else s₁) (bif b then s₁ else s₀) with hT
  have hframes : frames T = oriented b (framedPoints (halfCurve X Y Z) (Icc t₀ t₁)) := by
    have h1 : framedPoints (halfCurve X Y Z) (Icc t₀ t₁) = ⋃ t ∈ Icc t₀ t₁, upPairs (P t) (P' t) :=
      framedPoints_modelCurve_up (g := P) (fun t _ => (hPd t).hasDerivWithinAt) hX0
        (uniqueDiffOn_Icc h01)
    rw [hT, frames_arc hgd fun t h => ⟨hX0 _ (hu t h), fun l => ((hbox t h).1 l).le,
      (hbox t h).2.le⟩, iUnion_of_empty, empty_union, h1]
    ext x
    rw [mem_oriented_iff]
    simp only [mem_iUnion, ← mem_oriented_iff, oriented_upPairs, exists_prop, Function.comp]
    constructor
    · rintro ⟨t, h, hx⟩
      refine ⟨u t, hu t h, ?_⟩
      rwa [← upPairs_smul _ _ hc0, smul_smul, mul_comm c]
    · rintro ⟨t, h, hx⟩
      have hut : u (β * (t - (t₀ + t₁) / 2) / c) = t := by
        simp only [u]
        field_simp
        linear_combination (2 * t - (t₀ + t₁)) * hββ
      refine ⟨β * (t - (t₀ + t₁) / 2) / c, ?_, ?_⟩
      · rw [mem_Icc, le_div_iff₀ hc0, div_le_iff₀ hc0, hc, hβ]
        cases b <;> simp only [cond_true, cond_false] <;> constructor <;> linarith [h.1, h.2]
      · rw [hut]
        rwa [← upPairs_smul _ _ hc0, smul_smul, mul_comm c] at hx
  have hstates : ∀ l, states Fin.elim0 T l = {p | s₀ = l ∧ p = (halfPoint 0 (Y t₀), Z t₀) ∨
      s₁ = l ∧ p = (halfPoint 0 (Y t₁), Z t₁)} := fun l => by
    rw [states_arc hA hB, hA, hB]
    ext p
    constructor
    · rintro ⟨i, rfl, rfl⟩
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        simp only [Fin.append_right]
        fin_cases i <;> cases b
        exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> cases b
      exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
  have hpic' : W.HasPicture (Prod.map ψ φ) standardHalfBall (frames T) (vertices Fin.elim0 T)
      (states Fin.elim0 T) := by
    rw [vertices_arc hA hB, funext hstates, hframes]
    exact hpic
  obtain ⟨W', h1, h2, h3, a, ha, h4⟩ := exists_smul_of_hasPicture_arcTangle (R := R) (v := v) hψ hφ
    (mul_ne_zero hσ fun h => by simp [h] at hββ) hgd (hPs.comp hus) hbox
    (fun t h => hpos _ (hu' t h)) (by rw [hA]; rfl) (by rw [hB]; rfl) hturn
    (by rw [hA, hB]; cases b; exacts [hne.symm, hne]) hT hpic' hcons
  refine ⟨W', h1, h2, h3, a, fun hs => ha ?_, h4⟩
  cases b
  · exact fun h => hs (by rw [show s₀ = Fin.rev s₁ from h, Fin.rev_rev])
  · exact hs

end FurtherTheorems.SLnInjective
