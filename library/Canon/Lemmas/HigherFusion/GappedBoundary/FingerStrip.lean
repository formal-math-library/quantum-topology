import Canon.Lemmas.HigherFusion.GappedBoundary.FingerArc
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerTurn

/-!
# Straightening a strip around an arc with free ends

A strip is a family of curves over the time `t₂`, parametrised by `u`, whose time `t₀` stays
between two cuts for `3/10 ≤ u ≤ 17/10`, with a field of negatively oriented bases.  Lifted to
`x₀ = κ (1/4 - (u - 1)²) + t₁ - m` its part at positive height is a thickened arc with free ends.
Three stages, the first adding `u` as a coordinate, the second bringing `t₀` to `u`, the third
removing the coordinates, and a turn of the frame join it to the standard arc.

## Main definitions

* `HigherFusion.FingerStrip.Strip`: strips.
* `HigherFusion.FingerStrip.Strip.chart`: the three stages.

## Main results

* `HigherFusion.FingerStrip.Strip.π₀_mk_start`: a strip is joined to the standard arc.
* `HigherFusion.FingerStrip.Strip.pos_start`, `HigherFusion.FingerStrip.Strip.frame_start`: the
  strip at positive height.
-/

open CategoryTheory Simplicial Opposite Filter Topology Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.FingerStrip

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold BdryChart
open FingerArc (profile profileDeriv height)

/-- The ramp increases strictly on the positive half-line. -/
theorem exists_hasDerivAt_ramp {x : ℝ} (hx : 0 < x) :
    ∃ d, 0 < d ∧ HasDerivAt Bend.ramp d x := by
  have hd := ((hasDerivAt_id x).mul (hasDerivAt_inv hx.ne').neg.exp).congr_of_eventuallyEq
    (f₁ := Bend.ramp) <| by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [Bend.ramp, expNegInvGlue, hy.not_ge]
  refine ⟨_, ?_, hd⟩
  simp
  positivity

/-- The cut-off: `1` up to distance `3/5` from `1` and `0` from distance `7/10`. -/
def cutoff (u : ℝ) : ℝ := 1 - Real.smoothTransition ((100 * (u - 1) ^ 2 - 36) / 13)

/-- The cut-off takes values in `[0, 1]`. -/
theorem cutoff_mem (u : ℝ) : cutoff u ∈ Icc (0 : ℝ) 1 := by
  constructor <;> rw [cutoff] <;>
    linarith [Real.smoothTransition.nonneg ((100 * (u - 1) ^ 2 - 36) / 13),
      Real.smoothTransition.le_one ((100 * (u - 1) ^ 2 - 36) / 13)]

/-- Near `1` the cut-off is `1`. -/
theorem cutoff_eq_one {u : ℝ} (h : (u - 1) ^ 2 ≤ 9 / 25) : cutoff u = 1 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- Outside `[3/10, 17/10]` the cut-off vanishes. -/
theorem cutoff_eq_zero {u : ℝ} (h : u ≤ 3 / 10 ∨ 17 / 10 ≤ u) : cutoff u = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le, sub_self]
  rcases h with h | h <;> nlinarith

/-- A function which vanishes on `[3/10, 17/10]` and increases outside. -/
def outward (u : ℝ) : ℝ := Bend.ramp (u - 17 / 10) - Bend.ramp (3 / 10 - u)

/-- It vanishes on the middle. -/
theorem outward_eq_zero {u : ℝ} (h : u ∈ Icc (3 / 10 : ℝ) (17 / 10)) : outward u = 0 := by
  rw [outward, Bend.ramp_of_nonpos (by linarith [h.2]), Bend.ramp_of_nonpos (by linarith [h.1]),
    sub_zero]

/-- Outside the middle it has positive slope. -/
theorem exists_hasDerivAt_outward {u : ℝ} (h : u < 3 / 10 ∨ 17 / 10 < u) :
    ∃ d, 0 < d ∧ HasDerivAt outward d u := by
  rcases h with h | h
  · obtain ⟨d, hd, hr⟩ := exists_hasDerivAt_ramp (x := 3 / 10 - u) (by linarith)
    refine ⟨d, hd, (((hr.comp u ((hasDerivAt_id u).const_sub (3 / 10))).neg).congr_of_eventuallyEq
      ?_).congr_deriv (by simp)⟩
    filter_upwards [gt_mem_nhds h] with y hy
    simp [outward, Bend.ramp_of_nonpos (show y - 17 / 10 ≤ 0 by linarith)]
  · obtain ⟨d, hd, hr⟩ := exists_hasDerivAt_ramp (x := u - 17 / 10) (by linarith)
    refine ⟨d, hd, ((hr.comp u ((hasDerivAt_id u).sub_const (17 / 10))).congr_of_eventuallyEq
      ?_).congr_deriv (by simp)⟩
    filter_upwards [lt_mem_nhds h] with y hy
    simp [outward, Bend.ramp_of_nonpos (show 3 / 10 - y ≤ 0 by linarith)]

/-- The basis over the height `κ (1/4 - (u - 1)²) + t₁ - m` of a basis of the plane of `u` and
`t₂`. -/
def adapted (κ u : ℝ) (f : Fin 2 → ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![(f 0).1, -(κ * profileDeriv u * (f 0).1), (f 0).2],
    ![(f 1).1, -(κ * profileDeriv u * (f 1).1), (f 1).2], ![0, 1, 0]]

/-- It is a basis. -/
theorem linearIndependent_adapted (κ u : ℝ) {f : Fin 2 → ℝ × ℝ}
    (hf : (f 0).1 * (f 1).2 - (f 0).2 * (f 1).1 < 0) :
    LinearIndependent ℝ (adapted κ u f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 2
  simp [adapted, Fin.sum_univ_three] at h₀ h₁ h₂
  have ha : c 0 * ((f 0).1 * (f 1).2 - (f 0).2 * (f 1).1) = 0 := by
    linear_combination (f 1).2 * h₀ - (f 1).1 * h₂
  have hb : c 1 * ((f 0).1 * (f 1).2 - (f 0).2 * (f 1).1) = 0 := by
    linear_combination (f 0).1 * h₂ - (f 0).2 * h₀
  have hc₂ : c 2 = 0 := by linear_combination h₁ + (κ * profileDeriv u) * h₀
  intro i
  fin_cases i
  · simpa [hf.ne] using ha
  · simpa [hf.ne] using hb
  · exact hc₂

/-- The standard intervals of the direction `0` of the arc. -/
def standardPair : IntSimplex 1 0 :=
  Snake.pairInt 0 (1 / 4) (7 / 4) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A strip: a family of curves with a left inverse, intervals, and bases of its plane of
parameters, negatively oriented. -/
structure Strip (r : ℕ) where
  /-- The steepness of the arc. -/
  κ : ℝ
  /-- The level of the arc. -/
  m : ℝ
  /-- The intervals of the direction `0`. -/
  outer : IntSimplex 1 0
  /-- The interval of the direction `1`. -/
  J₁ : IntSimplex 0 0
  /-- The interval of the direction `2`. -/
  J₂ : IntSimplex 0 0
  /-- The curves, in the coordinates beside the height. -/
  curve : ℝ × ℝ → Fin r → ℝ
  /-- The time `t₀` along the curves. -/
  time : ℝ × ℝ → ℝ
  /-- The parameter of a point. -/
  param : (Fin r → ℝ) × ℝ × ℝ → ℝ
  /-- The bases. -/
  field : ℝ × ℝ → Fin 2 → ℝ × ℝ
  κ_pos : 0 < κ
  abs_sub_le : ∀ y ∈ Icc (J₁.a 0 (ExtSimplex.vertex 0)) (J₁.b 0 (ExtSimplex.vertex 0)),
    |y - m| ≤ κ / 16
  contDiff_curve : ContDiff ℝ ∞ curve
  contDiff_time : ContDiff ℝ ∞ time
  contDiff_param : ContDiff ℝ ∞ param
  param_curve : ∀ w, param (curve w, time w, w.2) = w.1
  continuous_field : Continuous field
  field_det : ∀ w, (field w 0).1 * (field w 1).2 - (field w 0).2 * (field w 1).1 < 0
  time_mem : ∀ u ∈ Icc (3 / 10 : ℝ) (17 / 10),
    ∀ v ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
      outer.b 0 (ExtSimplex.vertex 0) < time (u, v) ∧
        time (u, v) < outer.a 1 (ExtSimplex.vertex 0)

namespace Strip

variable {r : ℕ} (S : Strip r)

/-- The middle between the cuts. -/
def mid : ℝ := (S.outer.b 0 (ExtSimplex.vertex 0) + S.outer.a 1 (ExtSimplex.vertex 0)) / 2

/-- The time `t₀` changed away from the middle, so as to leave the box. -/
def spreadTime (w : ℝ × ℝ) : ℝ :=
  cutoff w.1 * S.time w + (1 - cutoff w.1) * (S.mid + outward w.1)

/-- It is smooth. -/
theorem contDiff_spreadTime : ContDiff ℝ ∞ S.spreadTime := by
  have hc : ContDiff ℝ ∞ fun w : ℝ × ℝ => cutoff w.1 := by
    unfold cutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have ho : ContDiff ℝ ∞ fun w : ℝ × ℝ => outward w.1 := by
    unfold outward
    exact (Bend.contDiff_ramp.comp (by fun_prop)).sub (Bend.contDiff_ramp.comp (by fun_prop))
  exact (hc.mul S.contDiff_time).add ((contDiff_const.sub hc).mul (contDiff_const.add ho))

/-- Over the middle it lies between the cuts. -/
theorem spreadTime_mem {u v : ℝ} (hu : u ∈ Icc (3 / 10 : ℝ) (17 / 10))
    (hv : v ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0))) :
    S.outer.b 0 (ExtSimplex.vertex 0) < S.spreadTime (u, v) ∧
      S.spreadTime (u, v) < S.outer.a 1 (ExtSimplex.vertex 0) := by
  obtain ⟨h, h'⟩ := S.time_mem u hu v hv
  obtain ⟨hc, hc'⟩ := cutoff_mem u
  have hm : S.outer.b 0 (ExtSimplex.vertex 0) < S.mid ∧
      S.mid < S.outer.a 1 (ExtSimplex.vertex 0) := by
    constructor <;> rw [mid] <;> linarith
  simp only [spreadTime, outward_eq_zero hu, add_zero]
  rcases hc.eq_or_lt with e | e
  · rw [← e]
    simpa using hm
  constructor
  · nlinarith [mul_pos e (sub_pos.2 h), mul_nonneg (sub_nonneg.2 hc') (sub_pos.2 hm.1).le]
  · nlinarith [mul_pos e (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 hc') (sub_pos.2 hm.2).le]

/-- The coordinates beside the height at a stage with weights `c` of the strip and `b` of the
parameter. -/
def extra (c b : ℝ) (w : ℝ × ℝ) : Fin (r + 2) → ℝ :=
  Fin.snoc (Fin.snoc (c • S.curve w) (c * (S.spreadTime w - S.time w))) (b * w.1)

/-- The time `t₀` at a stage. -/
def stageTime (c : ℝ) (w : ℝ × ℝ) : ℝ := c * S.spreadTime w + (1 - c) * w.1

/-- The time at a stage is differentiable. -/
theorem differentiable_stageTime (c : ℝ) : Differentiable ℝ (S.stageTime c) :=
  (((contDiff_const.mul S.contDiff_spreadTime).add (contDiff_const.mul contDiff_fst) :
    ContDiff ℝ ∞ (S.stageTime c))).differentiable (by simp)

/-- The points of a stage. -/
def pos (c b : ℝ → ℝ) (q : ℝ × (Fin 3 → ℝ)) : (Fin (r + 2 + 1) → ℝ) × (Fin 3 → ℝ) :=
  (Fin.cons (S.κ * profile (q.2 0) + (q.2 1 - S.m)) (S.extra (c q.1) (b q.1) (q.2 0, q.2 2)),
    ![S.stageTime (c q.1) (q.2 0, q.2 2), q.2 1, q.2 2])

/-- The points of a stage vary smoothly. -/
theorem contDiff_pos {c b : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (S.pos c b) := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => ((q.2 0, q.2 2) : ℝ × ℝ) := by fun_prop
  have hT := S.contDiff_spreadTime.comp hw
  have hx := S.contDiff_curve.comp hw
  have ht := S.contDiff_time.comp hw
  have hc' := hc.comp (contDiff_fst (E := ℝ) (F := Fin 3 → ℝ))
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, profile]
      fun_prop
    | succ i =>
      simp only [Fin.cons_succ, extra]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (hb.comp contDiff_fst).mul (by fun_prop)
      | cast i =>
        simp only [Fin.snoc_castSucc]
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact hc'.mul (hT.sub ht)
        | cast i =>
          simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
          exact hc'.mul (contDiff_pi.1 hx i)
  · fin_cases i
    · exact (hc'.mul hT).add ((contDiff_const.sub hc').mul (by fun_prop))
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 1
      fun_prop
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 2
      fun_prop

/-- The data of a stage beside its weights: a way to read off the parameter. -/
structure Reading (c b : ℝ → ℝ) where
  /-- The parameter of a point. -/
  toFun : ℝ × (Fin (r + 2) → ℝ) × ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  eq_param : ∀ τ w, toFun (τ, S.extra (c τ) (b τ) w, S.stageTime (c τ) w, w.2) = w.1

variable {c b : ℝ → ℝ}

/-- The chart of a stage. -/
def chart (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) (R : S.Reading c b) :
    BdryChart 2 (r + 2) where
  pos := S.pos c b
  coord q := ![R.toFun (q.1, Fin.tail q.2.1, q.2.2 0, q.2.2 2), q.2.2 1, q.2.2 2]
  basis q := adapted S.κ (q.2 0) (S.field (q.2 0, q.2 2))
  contDiff_pos := S.contDiff_pos hc hb
  contDiff_coord := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact R.smooth.comp (contDiff_fst.prodMk
        ((contDiff_pi.2 fun j : Fin (r + 2) => by simp only [Fin.tail]; fun_prop).prodMk
          (by fun_prop)))
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 2 + 1) → ℝ) × (Fin 3 → ℝ) => q.2.2 1
      fun_prop
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 2 + 1) → ℝ) × (Fin 3 → ℝ) => q.2.2 2
      fun_prop
  coord_pos q := by
    funext i
    fin_cases i
    · simp [pos, R.eq_param]
    · rfl
    · rfl
  continuous_basis := by
    have hf : ∀ j, Continuous fun q : ℝ × (Fin 3 → ℝ) => S.field (q.2 0, q.2 2) j := fun j =>
      (continuous_apply j).comp (S.continuous_field.comp (by fun_prop))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp [adapted, profileDeriv]; have := hf 0; have := hf 1; fun_prop)
  linearIndependent_basis q := linearIndependent_adapted _ _ (S.field_det _)

variable (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) (R : S.Reading c b)

/-- The height and the times along the derivative of a stage. -/
theorem deriv_chart (τ : ℝ) (p v : Fin 3 → ℝ) :
    ((S.chart hc hb R).deriv (τ, p) v).1 0 = S.κ * profileDeriv (p 0) * v 0 + v 1 ∧
      ((S.chart hc hb R).deriv (τ, p) v).2 = ![fderiv ℝ (S.stageTime (c τ)) (p 0, p 2) (v 0, v 2),
        v 1, v 2] := by
  have h : HasDerivAt (fun ε : ℝ => (S.chart hc hb R).pos (τ, p + ε • v))
      ((S.chart hc hb R).deriv (τ, p) v) 0 := by
    have hl : HasDerivAt (fun ε : ℝ => ((τ, p + ε • v) : ℝ × (Fin 3 → ℝ))) (0, v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) τ).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    exact ((S.chart hc hb R).contDiff_pos.differentiable (by simp) (τ, p)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hl (by simp)
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  refine ⟨((hasDerivAt_pi.1 h.fst) 0).unique ?_, funext fun i => ((hasDerivAt_pi.1 h.snd) i).unique
    ?_⟩
  · refine (((((((e 0).sub_const 1).pow 2).const_sub (1 / 4)).const_mul S.κ).add
      ((e 1).sub_const S.m)).congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
    · simp [chart, pos, profile]
    · simp [profileDeriv]
      ring
  · fin_cases i
    · have hw : HasDerivAt (fun ε : ℝ => ((p 0 + ε * v 0, p 2 + ε * v 2) : ℝ × ℝ))
          (v 0, v 2) 0 := (e 0).prodMk (e 2)
      exact (((S.differentiable_stageTime (c τ) (p 0, p 2)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw
        (by simp)).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos]))
    · exact (e 1).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos])
    · exact (e 2).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos])

/-- The intervals of a stage. -/
def ints (P : IntSimplex 1 0) : ∀ i, IntSimplex (arrowIndex 2 i).len 0 := Snake.ints P S.J₁ S.J₂

/-- The height is nonnegative only near the middle. -/
theorem sq_le_of_nonneg {u y : ℝ}
    (hy : y ∈ Icc (S.J₁.a 0 (ExtSimplex.vertex 0)) (S.J₁.b 0 (ExtSimplex.vertex 0)))
    (h : 0 ≤ S.κ * profile u + (y - S.m)) : (u - 1) ^ 2 ≤ 5 / 16 := by
  have h' := (abs_le.1 (S.abs_sub_le y hy)).2
  by_contra hlt
  have := mul_pos S.κ_pos (show 0 < (u - 1) ^ 2 - 5 / 16 by linarith [not_le.1 hlt])
  simp only [profile] at h
  nlinarith

/-- At the zeros of the height the profile is not critical. -/
theorem profileDeriv_ne_zero {u y : ℝ}
    (hy : y ∈ Icc (S.J₁.a 0 (ExtSimplex.vertex 0)) (S.J₁.b 0 (ExtSimplex.vertex 0)))
    (h : S.κ * profile u + (y - S.m) = 0) : S.κ * profileDeriv u ≠ 0 := by
  refine mul_ne_zero S.κ_pos.ne' fun hu => ?_
  have hu' : u = 1 := by simp only [profileDeriv] at hu; linarith
  have h' := (abs_le.1 (S.abs_sub_le y hy)).1
  subst hu'
  simp [profile] at h
  nlinarith [S.κ_pos]

/-- **A stage is a cell.** -/
theorem isCell_chart (P Q : IntSimplex 1 0) (hc01 : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ Icc (0 : ℝ) 1)
    (hmid : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (3 / 10 : ℝ) (17 / 10),
      ∀ v ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0)),
        (1 - τ) * P.b 0 (ExtSimplex.vertex 0) + τ * Q.b 0 (ExtSimplex.vertex 0) <
            S.stageTime (c τ) (u, v) ∧
          S.stageTime (c τ) (u, v) <
            (1 - τ) * P.a 1 (ExtSimplex.vertex 0) + τ * Q.a 1 (ExtSimplex.vertex 0)) :
    (S.chart hc hb R).IsCell (S.ints P) (S.ints Q) := by
  have hbox : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      ((S.chart hc hb R).pos (τ, p)).2 ∈ box (S.ints P) (S.ints Q) τ →
      p 1 ∈ Icc (S.J₁.a 0 (ExtSimplex.vertex 0)) (S.J₁.b 0 (ExtSimplex.vertex 0)) ∧
        p 2 ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0)) := by
    intro τ p hp
    have h₁ : (1 - τ) * S.J₁.a 0 (ExtSimplex.vertex 0) + τ * S.J₁.a 0 (ExtSimplex.vertex 0) <
        p 1 ∧ p 1 < (1 - τ) * S.J₁.b 0 (ExtSimplex.vertex 0) +
          τ * S.J₁.b 0 (ExtSimplex.vertex 0) := hp 1
    have h₂ : (1 - τ) * S.J₂.a 0 (ExtSimplex.vertex 0) + τ * S.J₂.a 0 (ExtSimplex.vertex 0) <
        p 2 ∧ p 2 < (1 - τ) * S.J₂.b 0 (ExtSimplex.vertex 0) +
          τ * S.J₂.b 0 (ExtSimplex.vertex 0) := hp 2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hwall : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      ((S.chart hc hb R).pos (τ, p)).2 ∈ box (S.ints P) (S.ints Q) τ →
      ((S.chart hc hb R).pos (τ, p)).1 0 = 0 →
      p 0 ∈ Icc (3 / 10 : ℝ) (17 / 10) ∧ S.κ * profileDeriv (p 0) ≠ 0 := by
    intro τ p hp h0
    have h0' : S.κ * profile (p 0) + (p 1 - S.m) = 0 := h0
    have := S.sq_le_of_nonneg (hbox hp).1 h0'.ge
    exact ⟨⟨by nlinarith, by nlinarith⟩, S.profileDeriv_ne_zero (hbox hp).1 h0'⟩
  have hdy : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : Fin 3 → ℝ, p 0 < 3 / 10 ∨ 17 / 10 < p 0 →
      fderiv ℝ (S.stageTime (c τ)) (p 0, p 2) (1, 0) ≠ 0 := by
    intro τ hτ p hu
    obtain ⟨d, hd, ho⟩ := exists_hasDerivAt_outward hu
    have hev : (fun x : ℝ => S.stageTime (c τ) (x, p 2)) =ᶠ[𝓝 (p 0)]
        fun x => c τ * (S.mid + outward x) + (1 - c τ) * x := by
      have hm : ∀ᶠ x in 𝓝 (p 0), x ≤ 3 / 10 ∨ 17 / 10 ≤ x := by
        rcases hu with h | h
        · filter_upwards [gt_mem_nhds h] with x hx using Or.inl hx.le
        · filter_upwards [lt_mem_nhds h] with x hx using Or.inr hx.le
      filter_upwards [hm] with x hx
      simp [stageTime, spreadTime, cutoff_eq_zero hx]
    have h₁ : HasDerivAt (fun x : ℝ => S.stageTime (c τ) (x, p 2)) (c τ * d + (1 - c τ)) (p 0) :=
      (((ho.const_add S.mid).const_mul (c τ)).add ((hasDerivAt_id (p 0)).const_mul
        (1 - c τ))).congr_of_eventuallyEq hev |>.congr_deriv (by simp)
    have h₂ : HasDerivAt (fun x : ℝ => S.stageTime (c τ) (x, p 2))
        (fderiv ℝ (S.stageTime (c τ)) (p 0, p 2) (1, 0)) (p 0) :=
      HasFDerivAt.comp_hasDerivAt (l := S.stageTime (c τ)) (f := fun x => (x, p 2)) (p 0)
        (S.differentiable_stageTime (c τ) (p 0, p 2)).hasFDerivAt
        ((hasDerivAt_id' (p 0)).prodMk (hasDerivAt_const (p 0) (p 2)))
    rw [h₂.unique h₁]
    obtain ⟨h0, h1⟩ := hc01 τ hτ
    rcases h0.eq_or_lt with e | e
    · simp [← e]
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos e hd) (sub_nonneg.2 h1))
  refine ⟨⟨?_, fun i j τ hτ p hp ha hb' t => ?_⟩, fun τ hτ p hp h0 => ⟨![0, 1, 0], ?_⟩,
    fun i j τ hτ p hp h0 ha hb' => ?_, fun τ hτ p hp h0 a => ?_⟩
  · let B : ℝ := |P.a 0 (ExtSimplex.vertex 0)| + |P.b 1 (ExtSimplex.vertex 0)| +
      |Q.a 0 (ExtSimplex.vertex 0)| + |Q.b 1 (ExtSimplex.vertex 0)| + |S.mid|
    let C : ℝ := 3 * B + 27 / 10
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc
      (a := ![-C, S.J₁.a 0 (ExtSimplex.vertex 0), S.J₂.a 0 (ExtSimplex.vertex 0)])
      (b := ![C, S.J₁.b 0 (ExtSimplex.vertex 0), S.J₂.b 0 (ExtSimplex.vertex 0)]))
      ).exists_bound_of_continuousOn (f := fun q => ((S.chart hc hb R).pos q).1)
        (S.chart hc hb R).contDiff_pos.continuous.fst.continuousOn
    refine ⟨M, fun τ hτ p hp => hM (τ, p) ⟨hτ, ?_⟩⟩
    have h₀ : (1 - τ) * P.a 0 (ExtSimplex.vertex 0) + τ * Q.a 0 (ExtSimplex.vertex 0) <
        S.stageTime (c τ) (p 0, p 2) ∧ S.stageTime (c τ) (p 0, p 2) <
          (1 - τ) * P.b 1 (ExtSimplex.vertex 0) + τ * Q.b 1 (ExtSimplex.vertex 0) := hp 0
    obtain ⟨h0, h1⟩ := hc01 τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    have hT : |S.stageTime (c τ) (p 0, p 2)| + |S.mid| ≤ B := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (P.a 0 (ExtSimplex.vertex 0)))
        (sub_nonneg.2 hτ1)
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Q.a 0 (ExtSimplex.vertex 0))) hτ0
      have := mul_le_mul_of_nonneg_left (le_abs_self (P.b 1 (ExtSimplex.vertex 0)))
        (sub_nonneg.2 hτ1)
      have := mul_le_mul_of_nonneg_left (le_abs_self (Q.b 1 (ExtSimplex.vertex 0))) hτ0
      have hle := fun x : ℝ => mul_le_of_le_one_left (abs_nonneg x) hτ1
      have hle' := fun x : ℝ => mul_le_of_le_one_left (abs_nonneg x)
        (sub_le_self (1 : ℝ) hτ0)
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;>
        linarith [hle (P.a 0 (ExtSimplex.vertex 0)), hle' (P.a 0 (ExtSimplex.vertex 0)),
          hle (Q.a 0 (ExtSimplex.vertex 0)), hle (Q.b 1 (ExtSimplex.vertex 0)),
          hle' (P.b 1 (ExtSimplex.vertex 0)), abs_nonneg (P.a 0 (ExtSimplex.vertex 0)),
          abs_nonneg (P.b 1 (ExtSimplex.vertex 0)), abs_nonneg (Q.a 0 (ExtSimplex.vertex 0)),
          abs_nonneg (Q.b 1 (ExtSimplex.vertex 0))]
    obtain ⟨hT₁, hT₂⟩ := abs_le.1 (le_sub_iff_add_le.2 hT)
    have hm := abs_le.1 (le_refl |S.mid|)
    have hmc : |c τ * S.mid| ≤ |S.mid| := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    have hmc' := abs_le.1 hmc
    have hB : 0 ≤ B := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hT
    have hu : |p 0| ≤ C := by
      rw [abs_le]
      constructor
      · by_contra hlt
        have hx : p 0 < -C := not_le.1 hlt
        have hx' : p 0 ≤ 3 / 10 ∨ 17 / 10 ≤ p 0 := Or.inl (by simp only [C] at hx; linarith)
        have hr := Bend.third_le_ramp (x := 3 / 10 - p 0) (by simp only [C] at hx; linarith)
        simp only [stageTime, spreadTime, cutoff_eq_zero hx', outward,
          Bend.ramp_of_nonpos (show p 0 - 17 / 10 ≤ 0 by simp only [C] at hx; linarith)] at hT₁
        simp only [C] at hx
        nlinarith [mul_le_mul_of_nonneg_left hr h0, mul_le_mul_of_nonneg_left
          (show p 0 ≤ (p 0 - 3 / 10) / 3 by linarith) (sub_nonneg.2 h1)]
      · by_contra hlt
        have hx : C < p 0 := not_le.1 hlt
        have hx' : p 0 ≤ 3 / 10 ∨ 17 / 10 ≤ p 0 := Or.inr (by simp only [C] at hx; linarith)
        have hr := Bend.third_le_ramp (x := p 0 - 17 / 10) (by simp only [C] at hx; linarith)
        simp only [stageTime, spreadTime, cutoff_eq_zero hx', outward,
          Bend.ramp_of_nonpos (show 3 / 10 - p 0 ≤ 0 by simp only [C] at hx; linarith)] at hT₂
        simp only [C] at hx
        nlinarith [mul_le_mul_of_nonneg_left hr h0, mul_le_mul_of_nonneg_left
          (show (p 0 - 17 / 10) / 3 ≤ p 0 by linarith) (sub_nonneg.2 h1)]
    obtain ⟨⟨h1a, h1b⟩, h2a, h2b⟩ := hbox hp
    exact ⟨fun i => by fin_cases i <;> simp [(abs_le.1 hu).1, h1a, h2a],
      fun i => by fin_cases i <;> simp [(abs_le.1 hu).2, h1b, h2b]⟩
  · by_cases hi : i = 0
    · subst hi
      have hu : p 0 < 3 / 10 ∨ 17 / 10 < p 0 := by
        by_contra hu
        simp only [not_or, not_lt] at hu
        obtain ⟨l₀, l₁⟩ := hmid τ hτ (p 0) hu (p 2) (hbox hp).2
        fin_cases j
        · have : S.stageTime (c τ) (p 0, p 2) ≤
            (1 - τ) * P.b 0 (ExtSimplex.vertex 0) + τ * Q.b 0 (ExtSimplex.vertex 0) := hb'
          linarith
        · have : (1 - τ) * P.a 1 (ExtSimplex.vertex 0) + τ * Q.a 1 (ExtSimplex.vertex 0) ≤
            S.stageTime (c τ) (p 0, p 2) := ha
          linarith
      set L := fderiv ℝ (S.stageTime (c τ)) (p 0, p 2)
      have hL : L (1, 0) ≠ 0 := hdy τ hτ p hu
      refine ⟨![(t 0 - L (0, t 2)) / L (1, 0), t 1, t 2], fun k _ => ?_⟩
      rw [(S.deriv_chart hc hb R τ p _).2]
      fin_cases k
      · show L ((t 0 - L (0, t 2)) / L (1, 0), t 2) = t 0
        have h := L.map_add (((t 0 - L (0, t 2)) / L (1, 0)) • ((1 : ℝ), (0 : ℝ))) (0, t 2)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hL, sub_add_cancel] at h
        simpa using h
      · rfl
      · rfl
    · refine ⟨![0, t 1, t 2], fun k hk => ?_⟩
      rw [(S.deriv_chart hc hb R τ p _).2]
      fin_cases k
      · exact absurd (Fin.le_zero_iff.1 hk) hi
      · rfl
      · rfl
  · rw [(S.deriv_chart hc hb R τ p _).1]
    simp
  · obtain ⟨hu, hne⟩ := hwall hp h0
    by_cases hi : i = 0
    · subst hi
      obtain ⟨l₀, l₁⟩ := hmid τ hτ (p 0) hu (p 2) (hbox hp).2
      fin_cases j
      · have : S.stageTime (c τ) (p 0, p 2) ≤
          (1 - τ) * P.b 0 (ExtSimplex.vertex 0) + τ * Q.b 0 (ExtSimplex.vertex 0) := hb'
        linarith
      · have : (1 - τ) * P.a 1 (ExtSimplex.vertex 0) + τ * Q.a 1 (ExtSimplex.vertex 0) ≤
          S.stageTime (c τ) (p 0, p 2) := ha
        linarith
    · refine ⟨![1, 0, 0], ?_, fun k hk => ?_⟩
      · rw [(S.deriv_chart hc hb R τ p _).1]
        simpa using hne
      · rw [(S.deriv_chart hc hb R τ p _).2]
        fin_cases k
        · exact absurd (Fin.le_zero_iff.1 hk) hi
        · rfl
        · rfl
  · refine congrArg SignType.sign ?_
    rw [Prod.fst_sum, Finset.sum_apply]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, BdryChart.frame,
      fun i => (S.deriv_chart hc hb R τ p ((S.chart hc hb R).basis (τ, p) i)).1]
    simp [chart, adapted, Fin.sum_univ_three, Fin.last]

/-- Adding coordinates by an inclusion compatible with `ℝ^∞` changes no frame there. -/
theorem frame_congr {n r r' : ℕ} {χ : BdryChart n r} {χ' : BdryChart n r'} {τ τ' : ℝ}
    (L : (Fin (r' + 1) → ℝ) →L[ℝ] (Fin (r + 1) → ℝ))
    (hL : ∀ x, extendZero (r + 1) (L x) = extendZero (r' + 1) x)
    (hpos : ∀ x, χ.pos (τ, x) = (L (χ'.pos (τ', x)).1, (χ'.pos (τ', x)).2))
    (p : Fin (n + 1) → ℝ) (hb : χ.basis (τ, p) = χ'.basis (τ', p)) :
    extendZeroProd (r + 1) (n + 1) (χ.pos (τ, p)) =
        extendZeroProd (r' + 1) (n + 1) (χ'.pos (τ', p)) ∧
      ∀ i, extendZeroProd (r + 1) (n + 1) (χ.frame (τ, p) i) =
        extendZeroProd (r' + 1) (n + 1) (χ'.frame (τ', p) i) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [hpos]
    exact Prod.ext (hL _) rfl
  · have hd : ∀ v, χ.deriv (τ, p) v = (L (χ'.deriv (τ', p) v).1, (χ'.deriv (τ', p) v).2) :=
      fun v => by
      refine χ.deriv_apply_eq ?_
      have hl : HasDerivAt (fun ε : ℝ => ((τ', p + ε • v) : ℝ × (Fin (n + 1) → ℝ))) (0, v) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) τ').prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
      have h : HasDerivAt (fun ε : ℝ => χ'.pos (τ', p + ε • v)) (χ'.deriv (τ', p) v) 0 :=
        (χ'.contDiff_pos.differentiable (by simp) (τ', p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
          (by simp)
      exact ((L.hasFDerivAt.comp_hasDerivAt 0 h.fst).prodMk h.snd).congr_of_eventuallyEq
        (.of_forall fun ε => hpos _)
    show extendZeroProd (r + 1) (n + 1) (χ.deriv (τ, p) (χ.basis (τ, p) i)) = _
    rw [hd, hb]
    exact Prod.ext (hL _) rfl

/-- The parameter read from a point of the first stage. -/
def startReading : S.Reading (fun _ => 1) id where
  toFun q := S.param (Fin.init (Fin.init q.2.1),
    q.2.2.1 - q.2.1 (Fin.last r).castSucc, q.2.2.2)
  smooth := S.contDiff_param.comp
    ((contDiff_pi.2 fun i : Fin r => by simp only [Fin.init]; fun_prop).prodMk
      ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 2) → ℝ) × ℝ × ℝ =>
        q.2.2.1 - q.2.1 (Fin.last r).castSucc).prodMk (by fun_prop)))
  eq_param τ w := by
    simp [extra, stageTime, S.param_curve]

/-- The parameter read from a point of the second stage. -/
def middleReading : S.Reading (fun τ => 1 - τ) fun _ => 1 where
  toFun q := q.2.1 (Fin.last (r + 1))
  smooth := by fun_prop
  eq_param τ w := by simp [extra]

/-- The parameter read from a point of the third stage. -/
def finishReading : S.Reading (fun _ => 0) fun τ => 1 - τ where
  toFun q := q.2.2.1
  smooth := by fun_prop
  eq_param τ w := by simp [stageTime]

/-- The first stage, which adds the parameter as a coordinate. -/
def startChart : BdryChart 2 (r + 2) :=
  S.chart contDiff_const contDiff_id S.startReading

/-- The second stage, which brings the time to the parameter. -/
def middleChart : BdryChart 2 (r + 2) :=
  S.chart (contDiff_const.sub contDiff_id) contDiff_const S.middleReading

/-- The third stage, which removes the coordinates. -/
def finishChart : BdryChart 2 (r + 2) :=
  S.chart contDiff_const (contDiff_const.sub contDiff_id) S.finishReading

/-- The first stage is a cell. -/
theorem isCell_start : S.startChart.IsCell (S.ints S.outer) (S.ints S.outer) :=
  S.isCell_chart _ _ _ S.outer S.outer (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun τ _ u hu v hv => by
    obtain ⟨h, h'⟩ := S.spreadTime_mem hu hv
    simp only [stageTime]
    constructor <;> linarith

/-- The second stage is a cell. -/
theorem isCell_middle : S.middleChart.IsCell (S.ints S.outer) (S.ints standardPair) :=
  S.isCell_chart _ _ _ S.outer standardPair
    (fun τ hτ => ⟨by simp only [id_eq]; linarith [hτ.2], by simp only [id_eq]; linarith [hτ.1]⟩)
    fun τ hτ u hu v hv => by
    obtain ⟨h, h'⟩ := S.spreadTime_mem hu hv
    show (1 - τ) * _ + τ * (1 / 4) < _ ∧ _ < (1 - τ) * _ + τ * (7 / 4)
    simp only [stageTime, id_eq]
    obtain ⟨hu₀, hu₁⟩ := hu
    rcases hτ.2.eq_or_lt with rfl | h1
    · constructor <;> linarith
    · constructor
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h),
          mul_nonneg hτ.1 (show 0 ≤ u - 1 / 4 by linarith)]
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h'),
          mul_nonneg hτ.1 (show 0 ≤ 7 / 4 - u by linarith)]

/-- The third stage is a cell. -/
theorem isCell_finish : S.finishChart.IsCell (S.ints standardPair) (S.ints standardPair) :=
  S.isCell_chart _ _ _ standardPair standardPair (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    fun τ hτ u hu v hv => by
    show (1 - τ) * (1 / 4) + τ * (1 / 4) < _ ∧ _ < (1 - τ) * (7 / 4) + τ * (7 / 4)
    simp only [stageTime]
    obtain ⟨hu₀, hu₁⟩ := hu
    constructor <;> linarith

/-! ### The turn of the frame -/

/-- The turn of the frame. -/
def turnChart : BdryChart 2 0 :=
  graphOf (fun q => height S.κ S.m (0, q.2))
    ((FingerArc.contDiff_height S.κ S.m).comp (contDiff_const.prodMk contDiff_snd))
    (fun q => adapted S.κ (q.2 0)
      (FingerTurn.turnField S.field (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) (q.2 0, q.2 2)))
    (by
      have hw : Continuous fun q : ℝ × (Fin 3 → ℝ) => ((q.1, q.2 0, q.2 2) : ℝ × ℝ × ℝ) := by
        fun_prop
      have hf : ∀ j, Continuous ((fun u : ℝ × ℝ × ℝ => FingerTurn.turnField S.field
          (Set.projIcc (0 : ℝ) 1 zero_le_one u.1) u.2 j) ∘
            fun q : ℝ × (Fin 3 → ℝ) => ((q.1, q.2 0, q.2 2) : ℝ × ℝ × ℝ)) := fun j =>
        (FingerTurn.continuous_turnField S.continuous_field j).comp hw
      have a₀ := continuous_fst.comp (hf 0)
      have b₀ := continuous_snd.comp (hf 0)
      have a₁ := continuous_fst.comp (hf 1)
      have b₁ := continuous_snd.comp (hf 1)
      simp only [Function.comp_def] at a₀ b₀ a₁ b₁
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> (simp [adapted, profileDeriv]; fun_prop))
    fun q => linearIndependent_adapted _ _
      (FingerTurn.turnField_det S.field_det (Subtype.prop _) _)

/-- The turn is a cell. -/
theorem isCell_turn : S.turnChart.IsCell (S.ints standardPair) (S.ints standardPair) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb₁ : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box (S.ints standardPair) (S.ints standardPair) τ →
      -(S.κ / 16) ≤ p 1 - S.m ∧ p 1 - S.m ≤ S.κ / 16 := fun {τ p} hp =>
    FingerArc.abs_sub_le (J := S.ints standardPair) (J' := S.ints standardPair) (j := 0)
      S.abs_sub_le (intA_self _ τ _ _) (intB_self _ τ _ _) (hp 1).1.le (hp 1).2.le
  refine isCell_graphOf (g := fun _ => FingerArc.grad S.κ 0)
    (fun _ p v => FingerArc.hasDerivAt_height S.κ S.m 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => FingerArc.slope_ne_zero S.κ_pos (hb₁ hp) hz)
    (fun j τ ht p hp hz ha hb => Or.inl (FingerArc.slope_ne_zero S.κ_pos (hb₁ hp) hz))
    fun τ ht p _ _ => ?_
  · rw [intA_self] at ha
    rw [intB_self] at hb
    obtain ⟨e₀, e₂, -⟩ := FingerArc.height_sign S.κ_pos h0 (hb₁ hp)
    fin_cases j
    · exact (e₀ hb).ne
    · exact (e₂ ha rfl).ne
  · simp [adapted, FingerArc.grad, FingerArc.slope, Fin.sum_univ_three]

/-! ### The path to the arc -/

/-- The inclusion of the height among the coordinates. -/
def heightIncl (r : ℕ) : (Fin 1 → ℝ) →L[ℝ] (Fin (r + 2 + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.cases (ContinuousLinearMap.proj 0) fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] ℝ))

/-- It is compatible with the inclusions in `ℝ^∞`. -/
theorem extendZero_heightIncl (x : Fin 1 → ℝ) :
    extendZero (r + 2 + 1) (heightIncl r x) = extendZero 1 x := by
  funext i
  cases i with
  | zero => simp [extendZero, heightIncl]
  | succ i =>
    by_cases h : i + 1 < r + 2 + 1
    · rw [show extendZero (r + 2 + 1) (heightIncl r x) (i + 1) =
          heightIncl r x (Fin.succ ⟨i, by omega⟩) from dif_pos h]
      simp [extendZero, heightIncl]
    · simp [extendZero, h]

/-- **A strip is joined to the standard arc.** -/
theorem π₀_mk_start :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (arrowIndex 2)))
        (BdryChart.cell S.isCell_start fun _ : Fin 1 => 0) =
      SSet.π₀.mk (BdryChart.cell (FingerArc.isCell_pair S.κ_pos S.abs_sub_le (J₂ := S.J₂))
        fun _ : Fin 1 => 0) := by
  have hid : ∀ x : Fin (r + 2 + 1) → ℝ,
      extendZero (r + 2 + 1) (ContinuousLinearMap.id ℝ (Fin (r + 2 + 1) → ℝ) x) =
        extendZero (r + 2 + 1) x := fun _ => rfl
  have e₁ : (BdryChart.cell S.isCell_start fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_middle fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    exact frame_congr _ hid (fun x => by simp [startChart, middleChart, chart, pos]) p rfl
  have e₂ : (BdryChart.cell S.isCell_middle fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_finish fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    exact frame_congr _ hid (fun x => by simp [middleChart, finishChart, chart, pos]) p rfl
  have e₃ : (BdryChart.cell S.isCell_finish fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_turn fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    refine frame_congr (heightIncl r) extendZero_heightIncl (fun x => ?_) p ?_
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · induction i using Fin.cases with
        | zero => simp [finishChart, chart, pos, turnChart, graphOf, height, heightIncl]
        | succ i =>
          show S.extra 0 (1 - id 1) (x 0, x 2) i = 0
          induction i using Fin.lastCases with
          | last => simp [extra]
          | cast i => induction i using Fin.lastCases <;> simp [extra]
      · fin_cases i <;> simp [finishChart, chart, pos, stageTime, turnChart, graphOf]
    · simp [finishChart, chart, turnChart, graphOf, FingerTurn.turnField_zero]
  have e₄ : (BdryChart.cell S.isCell_turn fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell (FingerArc.isCell_pair S.κ_pos S.abs_sub_le (J₂ := S.J₂))
        fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]; rfl) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    refine frame_congr (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
      (fun x => by simp [turnChart, BdryChart.at_, FingerArc.chart, graphOf]) p ?_
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnChart, BdryChart.at_, FingerArc.chart, graphOf, adapted, FingerTurn.turnField_one
          S.field_det,
        FingerArc.basis, FingerArc.slope]
  exact (π₀_mk_cell_eq _).trans <| (congrArg SSet.π₀.mk e₁).trans <| (π₀_mk_cell_eq _).trans <|
    (congrArg SSet.π₀.mk e₂).trans <| (π₀_mk_cell_eq _).trans <| (congrArg SSet.π₀.mk e₃).trans <|
      (π₀_mk_cell_eq _).trans (congrArg SSet.π₀.mk e₄)

/-! ### The strip at positive height -/

/-- Two coordinates equal to zero added at the end. -/
theorem extendZero_snoc_zero (a : ℝ) (v : Fin r → ℝ) :
    extendZero (r + 2 + 1) (Fin.cons a (Fin.snoc (Fin.snoc v 0) 0)) =
      extendZero (r + 1) (Fin.cons a v) := by
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]
  refine (extendZero_succ _ (Fin.snoc_last _ _)).trans ?_
  simp only [Fin.snoc_castSucc]
  exact (extendZero_succ _ (Fin.snoc_last _ _)).trans (by simp only [Fin.snoc_castSucc])

/-- Near the middle the first stage begins at the strip. -/
theorem pos_start {p : Fin 3 → ℝ} (h : (p 0 - 1) ^ 2 ≤ 9 / 25) :
    extendZeroProd (r + 2 + 1) 3 (S.startChart.pos (0, p)) =
      (extendZero (r + 1) (Fin.cons (S.κ * profile (p 0) + (p 1 - S.m)) (S.curve (p 0, p 2))),
        ![S.time (p 0, p 2), p 1, p 2]) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (extendZero_snoc_zero _ _)
    simp [startChart, chart, pos, extra, spreadTime, cutoff_eq_one h, extendZeroProd]
  · simp [startChart, chart, pos, stageTime, spreadTime, cutoff_eq_one h, extendZeroProd]

/-- Near the middle the derivative of the first stage at the beginning is that of the strip. -/
theorem deriv_start {p : Fin 3 → ℝ} (h : (p 0 - 1) ^ 2 < 9 / 25) (v : Fin 3 → ℝ) :
    S.startChart.deriv (0, p) v =
      (Fin.cons (S.κ * profileDeriv (p 0) * v 0 + v 1)
          (Fin.snoc (Fin.snoc (fderiv ℝ S.curve (p 0, p 2) (v 0, v 2)) 0) 0),
        ![fderiv ℝ S.time (p 0, p 2) (v 0, v 2), v 1, v 2]) := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hw : HasDerivAt (fun ε : ℝ => ((p 0 + ε * v 0, p 2 + ε * v 2) : ℝ × ℝ)) (v 0, v 2) 0 :=
    (e 0).prodMk (e 2)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (p 0 + ε * v 0 - 1) ^ 2 ≤ 9 / 25 :=
    ((show Continuous fun ε : ℝ => (p 0 + ε * v 0 - 1) ^ 2 by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using h)).mono fun _ => le_of_lt
  have ht : HasDerivAt (fun ε : ℝ => S.time (p 0 + ε * v 0, p 2 + ε * v 2))
      (fderiv ℝ S.time (p 0, p 2) (v 0, v 2)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := S.time) 0
      ((S.contDiff_time.differentiable (by simp) (p 0, p 2)).hasFDerivAt) hw (by simp)
  have hc : ∀ j, HasDerivAt (fun ε : ℝ => S.curve (p 0 + ε * v 0, p 2 + ε * v 2) j)
      (fderiv ℝ S.curve (p 0, p 2) (v 0, v 2) j) 0 :=
    hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt_of_eq (l := S.curve) 0
      ((S.contDiff_curve.differentiable (by simp) (p 0, p 2)).hasFDerivAt) hw (by simp))
  refine deriv_apply_eq _ (HasDerivAt.prodMk
    (f₁ := fun ε : ℝ => (S.startChart.pos (0, p + ε • v)).1)
    (f₂ := fun ε : ℝ => (S.startChart.pos (0, p + ε • v)).2)
    (hasDerivAt_pi.2 fun j => ?_) (hasDerivAt_pi.2 fun j => ?_))
  · induction j using Fin.cases with
    | zero =>
      refine ((((((e 0).sub_const 1).pow 2).const_sub (1 / 4)).const_mul S.κ).add
        ((e 1).sub_const S.m)).congr_of_eventuallyEq
          (.of_forall fun ε => ?_) |>.congr_deriv ?_
      · simp [startChart, chart, pos, profile]
      · simp [profileDeriv]
        ring
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (.of_forall fun ε => ?_) |>.congr_deriv ?_
        · show S.extra 1 (id 0) _ (Fin.last (r + 1)) = 0
          simp [extra]
        · show 0 = Fin.snoc (α := fun _ => ℝ) _ 0 (Fin.last (r + 1))
          simp
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
            (hev.mono fun ε hε => ?_) |>.congr_deriv ?_
          · show S.extra 1 (id 0) _ (Fin.last r).castSucc = 0
            simp [extra, spreadTime, cutoff_eq_one hε]
          · simp
        | cast j =>
          refine (hc j).congr_of_eventuallyEq (.of_forall fun ε => ?_) |>.congr_deriv ?_
          · show S.extra 1 (id 0) _ j.castSucc.castSucc = _
            simp [extra]
          · simp
  · fin_cases j
    · exact ht.congr_of_eventuallyEq (hev.mono fun ε hε => by
        simp [startChart, chart, pos, stageTime, spreadTime, cutoff_eq_one hε])
    · exact (e 1).congr_of_eventuallyEq (.of_forall fun ε => by simp [startChart, chart, pos])
    · exact (e 2).congr_of_eventuallyEq (.of_forall fun ε => by simp [startChart, chart, pos])

/-- Near the middle its frame is that of the strip, lifted by the height. -/
theorem frame_start {p : Fin 3 → ℝ} (h : (p 0 - 1) ^ 2 < 9 / 25) (i : Fin 3) :
    extendZeroProd (r + 2 + 1) 3 (S.startChart.frame (0, p) i) =
      (extendZero (r + 1) (Fin.cons
          (S.κ * profileDeriv (p 0) * adapted S.κ (p 0) (S.field (p 0, p 2)) i 0 +
            adapted S.κ (p 0) (S.field (p 0, p 2)) i 1)
          (fderiv ℝ S.curve (p 0, p 2) (adapted S.κ (p 0) (S.field (p 0, p 2)) i 0,
            adapted S.κ (p 0) (S.field (p 0, p 2)) i 2))),
        ![fderiv ℝ S.time (p 0, p 2) (adapted S.κ (p 0) (S.field (p 0, p 2)) i 0,
            adapted S.κ (p 0) (S.field (p 0, p 2)) i 2),
          adapted S.κ (p 0) (S.field (p 0, p 2)) i 1,
          adapted S.κ (p 0) (S.field (p 0, p 2)) i 2]) := by
  show extendZeroProd (r + 2 + 1) 3
    (S.startChart.deriv (0, p) (adapted S.κ (p 0) (S.field (p 0, p 2)) i)) = _
  rw [S.deriv_start h]
  exact Prod.ext (extendZero_snoc_zero _ _) rfl

end Strip

end HigherFusion.FingerStrip

end
