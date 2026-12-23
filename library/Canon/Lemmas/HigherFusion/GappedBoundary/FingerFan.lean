import Canon.Lemmas.HigherFusion.GappedBoundary.FingerDisc
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerStrip

/-!
# Straightening a fan around a disc with free boundary

A fan is a piece of a surface parametrised by `u ∈ ℝ²`, whose times `t₀`, `t₁` stay between two
cuts for `u ∈ [3/10, 17/10]²`, with a field of positively oriented bases.  Lifted to
`x₀ = κ (1/4 - (u₀ - 1)² - (u₁ - 1)²) + t₂ - m` its part at positive height is a thickened disc
with free edge.  Three stages, the first adding `u` as coordinates, the second bringing the times
to the parameters, the third removing the coordinates, and a turn of the frame join it to the
standard disc.

## Main definitions

* `HigherFusion.FingerFan.Fan`: fans.
* `HigherFusion.FingerFan.Fan.chart`: the three stages.

## Main results

* `HigherFusion.FingerFan.Fan.π₀_mk_start`: a fan is joined to the standard disc.
* `HigherFusion.FingerFan.Fan.pos_start`, `HigherFusion.FingerFan.Fan.frame_start`: the fan at
  positive height.
-/

open CategoryTheory Simplicial Opposite Filter Topology Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.FingerFan

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram CobordismProgram.Fold
open BdryChart FingerStrip
open FingerArc (profile profileDeriv)

/-- The slope of the ramp is nonnegative. -/
theorem deriv_ramp_nonneg (x : ℝ) : 0 ≤ deriv Bend.ramp x := by
  rcases lt_or_ge 0 x with h | h
  · obtain ⟨d, hd, hr⟩ := exists_hasDerivAt_ramp h
    exact hr.deriv ▸ hd.le
  · exact (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [Bend.ramp_of_nonpos h]
      exact Bend.ramp_nonneg y)).ge

/-- The straight substitute for a time away from the middle: from the middle of `(b, a)` at the
slope of the half of its length, and faster outside. -/
def line (b a u : ℝ) : ℝ := (b + a) / 2 + (a - b) / 2 * (u - 1) + outward u

/-- It is smooth. -/
theorem contDiff_line (b a : ℝ) : ContDiff ℝ ∞ (line b a) := by
  have h : ContDiff ℝ ∞ outward :=
    (Bend.contDiff_ramp.comp (by fun_prop)).sub (Bend.contDiff_ramp.comp (by fun_prop))
  exact ((by fun_prop : ContDiff ℝ ∞ fun u : ℝ => (b + a) / 2 + (a - b) / 2 * (u - 1))).add h

/-- Over the middle it lies between the cuts. -/
theorem line_mem {b a u : ℝ} (hab : b < a) (hu : u ∈ Icc (3 / 10 : ℝ) (17 / 10)) :
    b < line b a u ∧ line b a u < a := by
  simp only [line, outward_eq_zero hu, add_zero]
  constructor <;>
    nlinarith [mul_nonneg (sub_pos.2 hab).le (sub_nonneg.2 hu.1),
      mul_nonneg (sub_pos.2 hab).le (sub_nonneg.2 hu.2)]

/-- A combination of it with the parameter increases. -/
theorem exists_hasDerivAt_line {b a c : ℝ} (hab : b < a) (hc : c ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun x => c * line b a x + (1 - c) * x) d u := by
  have hr : ∀ y, HasDerivAt Bend.ramp (deriv Bend.ramp y) y := fun y =>
    (Bend.contDiff_ramp.differentiable (by simp) y).hasDerivAt
  have ho : HasDerivAt outward
      (deriv Bend.ramp (u - 17 / 10) + deriv Bend.ramp (3 / 10 - u)) u := by
    refine (((hr _).comp u ((hasDerivAt_id u).sub_const (17 / 10))).sub
      ((hr _).comp u ((hasDerivAt_id u).const_sub (3 / 10)))).congr_deriv ?_
    simp only [id_eq]
    ring
  refine ⟨c * ((a - b) / 2 + (deriv Bend.ramp (u - 17 / 10) + deriv Bend.ramp (3 / 10 - u))) +
    (1 - c), ?_, (((((hasDerivAt_id u).sub_const 1).const_mul ((a - b) / 2)).const_add
      ((b + a) / 2)).add ho |>.const_mul c |>.add ((hasDerivAt_id u).const_mul (1 - c))
        ).congr_deriv (by ring)⟩
  rcases hc.1.eq_or_lt with e | e
  · simp [← e]
  · exact add_pos_of_pos_of_nonneg (mul_pos e (add_pos_of_pos_of_nonneg (by linarith)
      (add_nonneg (deriv_ramp_nonneg _) (deriv_ramp_nonneg _)))) (sub_nonneg.2 hc.2)

/-- Such a combination is large far out. -/
theorem abs_le_of_stage {b a c B u : ℝ} (hab : b < a) (hc : c ∈ Icc (0 : ℝ) 1)
    (h : |c * line b a u + (1 - c) * u| + |(b + a) / 2| ≤ B) : |u| ≤ 3 * B + 27 / 10 := by
  obtain ⟨h0, h1⟩ := hc
  have hB : 0 ≤ B := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) h
  obtain ⟨hT₁, hT₂⟩ := abs_le.1 (le_sub_iff_add_le.2 h)
  have hm : |c * ((b + a) / 2)| ≤ |(b + a) / 2| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  obtain ⟨hm₁, hm₂⟩ := abs_le.1 hm
  rw [abs_le]
  constructor
  · by_contra hlt
    have hx : u < -(3 * B + 27 / 10) := not_le.1 hlt
    have hr := Bend.third_le_ramp (x := 3 / 10 - u) (by linarith)
    have hl : line b a u ≤ (b + a) / 2 + (u - 3 / 10) / 3 := by
      simp only [line, outward, Bend.ramp_of_nonpos (show u - 17 / 10 ≤ 0 by linarith)]
      nlinarith [mul_pos (sub_pos.2 hab) (show 0 < 1 - u by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl h0, mul_le_mul_of_nonneg_left
      (show u ≤ (u - 3 / 10) / 3 by linarith) (sub_nonneg.2 h1)]
  · by_contra hlt
    have hx : 3 * B + 27 / 10 < u := not_le.1 hlt
    have hr := Bend.third_le_ramp (x := u - 17 / 10) (by linarith)
    have hl : (b + a) / 2 + (u - 17 / 10) / 3 ≤ line b a u := by
      simp only [line, outward, Bend.ramp_of_nonpos (show 3 / 10 - u ≤ 0 by linarith)]
      nlinarith [mul_pos (sub_pos.2 hab) (show 0 < u - 1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl h0, mul_le_mul_of_nonneg_left
      (show (u - 17 / 10) / 3 ≤ u by linarith) (sub_nonneg.2 h1)]

/-- Intervals moving between two pairs stay in a bounded set. -/
theorem abs_le_of_moving {τ T A A' B B' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : (1 - τ) * A + τ * A' < T ∧ T < (1 - τ) * B + τ * B') :
    |T| ≤ |A| + |A'| + |B| + |B'| := by
  obtain ⟨h0, h1⟩ := hτ
  have hle := fun x : ℝ => mul_le_of_le_one_left (abs_nonneg x) h1
  have hle' := fun x : ℝ => mul_le_of_le_one_left (abs_nonneg x) (sub_le_self (1 : ℝ) h0)
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (neg_abs_le A) (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left (neg_abs_le A') h0, hle A', hle' A, abs_nonneg B, abs_nonneg B']
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self B) (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left (le_abs_self B') h0, hle B', hle' B, abs_nonneg A, abs_nonneg A']

/-- The basis over the height `κ (1/4 - (u₀ - 1)² - (u₁ - 1)²) + t₂ - m` of a basis of the plane
of `u`. -/
def adapted (κ : ℝ) (u : ℝ × ℝ) (f : Fin 2 → ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![(f 0).1, (f 0).2, -(κ * profileDeriv u.1 * (f 0).1 + κ * profileDeriv u.2 * (f 0).2)],
    ![(f 1).1, (f 1).2, -(κ * profileDeriv u.1 * (f 1).1 + κ * profileDeriv u.2 * (f 1).2)],
    ![0, 0, 1]]

/-- It is a basis. -/
theorem linearIndependent_adapted (κ : ℝ) (u : ℝ × ℝ) {f : Fin 2 → ℝ × ℝ}
    (hf : (f 0).1 * (f 1).2 - (f 0).2 * (f 1).1 ≠ 0) :
    LinearIndependent ℝ (adapted κ u f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 2
  simp [adapted, Fin.sum_univ_three] at h₀ h₁ h₂
  have ha : c 0 * ((f 0).1 * (f 1).2 - (f 0).2 * (f 1).1) = 0 := by
    linear_combination (f 1).2 * h₀ - (f 1).1 * h₁
  have hb : c 1 * ((f 0).1 * (f 1).2 - (f 0).2 * (f 1).1) = 0 := by
    linear_combination (f 0).1 * h₁ - (f 0).2 * h₀
  have hc₂ : c 2 = 0 := by
    linear_combination h₂ + (κ * profileDeriv u.1) * h₀ + (κ * profileDeriv u.2) * h₁
  intro i
  fin_cases i
  · simpa [hf] using ha
  · simpa [hf] using hb
  · exact hc₂

/-- A field with the first coordinates reversed. -/
def flip (f : Fin 2 → ℝ × ℝ) : Fin 2 → ℝ × ℝ :=
  ![(-(f 0).1, (f 0).2), (-(f 1).1, (f 1).2)]

/-- The first vector of a reversed field. -/
theorem flip_zero (f : Fin 2 → ℝ × ℝ) : flip f 0 = (-(f 0).1, (f 0).2) := rfl

/-- The second vector of a reversed field. -/
theorem flip_one (f : Fin 2 → ℝ × ℝ) : flip f 1 = (-(f 1).1, (f 1).2) := rfl

/-- A fan: a piece of a surface with a left inverse, intervals, and bases of its plane of
parameters, positively oriented. -/
structure Fan (r : ℕ) where
  /-- The steepness of the disc. -/
  κ : ℝ
  /-- The level of the disc. -/
  m : ℝ
  /-- The intervals of the direction `0`. -/
  outer₀ : IntSimplex 1 0
  /-- The intervals of the direction `1`. -/
  outer₁ : IntSimplex 1 0
  /-- The interval of the direction `2`. -/
  J₂ : IntSimplex 0 0
  /-- The surface, in the coordinates beside the height. -/
  surface : ℝ × ℝ → Fin r → ℝ
  /-- The time `t₀` on the surface. -/
  timeFst : ℝ × ℝ → ℝ
  /-- The time `t₁` on the surface. -/
  timeSnd : ℝ × ℝ → ℝ
  /-- The parameters of a point. -/
  param : (Fin r → ℝ) × ℝ × ℝ → ℝ × ℝ
  /-- The bases. -/
  field : ℝ × ℝ → Fin 2 → ℝ × ℝ
  κ_pos : 0 < κ
  abs_sub_le : ∀ y ∈ Icc (J₂.a 0 (ExtSimplex.vertex 0)) (J₂.b 0 (ExtSimplex.vertex 0)),
    |y - m| ≤ κ / 16
  contDiff_surface : ContDiff ℝ ∞ surface
  contDiff_timeFst : ContDiff ℝ ∞ timeFst
  contDiff_timeSnd : ContDiff ℝ ∞ timeSnd
  contDiff_param : ContDiff ℝ ∞ param
  param_surface : ∀ w, param (surface w, timeFst w, timeSnd w) = w
  continuous_field : Continuous field
  field_det : ∀ w, 0 < (field w 0).1 * (field w 1).2 - (field w 0).2 * (field w 1).1
  time_mem : ∀ w : ℝ × ℝ, w.1 ∈ Icc (3 / 10 : ℝ) (17 / 10) → w.2 ∈ Icc (3 / 10 : ℝ) (17 / 10) →
    (outer₀.b 0 (ExtSimplex.vertex 0) < timeFst w ∧
      timeFst w < outer₀.a 1 (ExtSimplex.vertex 0)) ∧
    outer₁.b 0 (ExtSimplex.vertex 0) < timeSnd w ∧ timeSnd w < outer₁.a 1 (ExtSimplex.vertex 0)

namespace Fan

variable {r : ℕ} (S : Fan r)

/-- The cuts of the direction `0` leave a gap. -/
theorem outer₀_lt : S.outer₀.b 0 (ExtSimplex.vertex 0) < S.outer₀.a 1 (ExtSimplex.vertex 0) := by
  obtain ⟨⟨h, h'⟩, -⟩ := S.time_mem (1, 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  linarith

/-- The cuts of the direction `1` leave a gap. -/
theorem outer₁_lt : S.outer₁.b 0 (ExtSimplex.vertex 0) < S.outer₁.a 1 (ExtSimplex.vertex 0) := by
  obtain ⟨-, h, h'⟩ := S.time_mem (1, 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  linarith

/-- The straight substitute for `t₀`. -/
def lineFst (u : ℝ) : ℝ :=
  line (S.outer₀.b 0 (ExtSimplex.vertex 0)) (S.outer₀.a 1 (ExtSimplex.vertex 0)) u

/-- The straight substitute for `t₁`. -/
def lineSnd (u : ℝ) : ℝ :=
  line (S.outer₁.b 0 (ExtSimplex.vertex 0)) (S.outer₁.a 1 (ExtSimplex.vertex 0)) u

/-- The time `t₀` changed away from the middle. -/
def spreadFst (w : ℝ × ℝ) : ℝ :=
  cutoff w.1 * cutoff w.2 * S.timeFst w + (1 - cutoff w.1 * cutoff w.2) * S.lineFst w.1

/-- The time `t₁` changed away from the middle. -/
def spreadSnd (w : ℝ × ℝ) : ℝ :=
  cutoff w.1 * cutoff w.2 * S.timeSnd w + (1 - cutoff w.1 * cutoff w.2) * S.lineSnd w.2

/-- The product of the cut-offs is smooth. -/
theorem contDiff_cutoff_mul : ContDiff ℝ ∞ fun w : ℝ × ℝ => cutoff w.1 * cutoff w.2 := by
  have h : ContDiff ℝ ∞ cutoff := by
    unfold cutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact (h.comp contDiff_fst).mul (h.comp contDiff_snd)

/-- The changed `t₀` is smooth. -/
theorem contDiff_spreadFst : ContDiff ℝ ∞ S.spreadFst :=
  (contDiff_cutoff_mul.mul S.contDiff_timeFst).add ((contDiff_const.sub contDiff_cutoff_mul).mul
    ((contDiff_line _ _).comp contDiff_fst))

/-- The changed `t₁` is smooth. -/
theorem contDiff_spreadSnd : ContDiff ℝ ∞ S.spreadSnd :=
  (contDiff_cutoff_mul.mul S.contDiff_timeSnd).add ((contDiff_const.sub contDiff_cutoff_mul).mul
    ((contDiff_line _ _).comp contDiff_snd))

/-- A combination of two values between bounds lies between them. -/
theorem mem_of_comb {lo hi x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : lo < x ∧ x < hi)
    (hy : lo < y ∧ y < hi) : lo < t * x + (1 - t) * y ∧ t * x + (1 - t) * y < hi := by
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]
    simpa using hy
  constructor
  · nlinarith [mul_pos e (sub_pos.2 hx.1), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hy.1).le]
  · nlinarith [mul_pos e (sub_pos.2 hx.2), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hy.2).le]

/-- Over the middle the changed times lie between the cuts. -/
theorem spread_mem {w : ℝ × ℝ} (h₀ : w.1 ∈ Icc (3 / 10 : ℝ) (17 / 10))
    (h₁ : w.2 ∈ Icc (3 / 10 : ℝ) (17 / 10)) :
    (S.outer₀.b 0 (ExtSimplex.vertex 0) < S.spreadFst w ∧
      S.spreadFst w < S.outer₀.a 1 (ExtSimplex.vertex 0)) ∧
    S.outer₁.b 0 (ExtSimplex.vertex 0) < S.spreadSnd w ∧
      S.spreadSnd w < S.outer₁.a 1 (ExtSimplex.vertex 0) := by
  obtain ⟨hc, hc'⟩ := cutoff_mem w.1
  obtain ⟨hd, hd'⟩ := cutoff_mem w.2
  have ht : cutoff w.1 * cutoff w.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hc hd, mul_le_one₀ hc' hd hd'⟩
  obtain ⟨e₀, e₁⟩ := S.time_mem w h₀ h₁
  exact ⟨mem_of_comb ht e₀ (line_mem S.outer₀_lt h₀), mem_of_comb ht e₁ (line_mem S.outer₁_lt h₁)⟩

/-- The time `t₀` at a stage. -/
def stageFst (c : ℝ) (w : ℝ × ℝ) : ℝ := c * S.spreadFst w + (1 - c) * w.1

/-- The time `t₁` at a stage. -/
def stageSnd (c : ℝ) (w : ℝ × ℝ) : ℝ := c * S.spreadSnd w + (1 - c) * w.2

/-- The coordinates beside the height at a stage. -/
def extra (c b : ℝ) (w : ℝ × ℝ) : Fin (r + 4) → ℝ :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (c • S.surface w) (c * (S.spreadFst w - S.timeFst w)))
    (c * (S.spreadSnd w - S.timeSnd w))) (b * w.1)) (b * w.2)

/-- The time `t₀` at a stage is differentiable. -/
theorem differentiable_stageFst (c : ℝ) : Differentiable ℝ (S.stageFst c) :=
  (((contDiff_const.mul S.contDiff_spreadFst).add (contDiff_const.mul contDiff_fst) :
    ContDiff ℝ ∞ (S.stageFst c))).differentiable (by simp)

/-- The time `t₁` at a stage is differentiable. -/
theorem differentiable_stageSnd (c : ℝ) : Differentiable ℝ (S.stageSnd c) :=
  (((contDiff_const.mul S.contDiff_spreadSnd).add (contDiff_const.mul contDiff_snd) :
    ContDiff ℝ ∞ (S.stageSnd c))).differentiable (by simp)

/-- The points of a stage. -/
def pos (c b : ℝ → ℝ) (q : ℝ × (Fin 3 → ℝ)) : (Fin (r + 4 + 1) → ℝ) × (Fin 3 → ℝ) :=
  (Fin.cons (S.κ * (profile (q.2 0) - (q.2 1 - 1) ^ 2) + (q.2 2 - S.m))
      (S.extra (c q.1) (b q.1) (q.2 0, q.2 1)),
    ![S.stageFst (c q.1) (q.2 0, q.2 1), S.stageSnd (c q.1) (q.2 0, q.2 1), q.2 2])

/-- The points of a stage vary smoothly. -/
theorem contDiff_pos {c b : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (S.pos c b) := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => ((q.2 0, q.2 1) : ℝ × ℝ) := by fun_prop
  have h₀ := S.contDiff_spreadFst.comp hw
  have h₁ := S.contDiff_spreadSnd.comp hw
  have hx := S.contDiff_surface.comp hw
  have t₀ := S.contDiff_timeFst.comp hw
  have t₁ := S.contDiff_timeSnd.comp hw
  have hc' := hc.comp (contDiff_fst (E := ℝ) (F := Fin 3 → ℝ))
  have hb' := hb.comp (contDiff_fst (E := ℝ) (F := Fin 3 → ℝ))
  have p₀ : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 0 := by fun_prop
  have p₁ : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 1 := by fun_prop
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, profile]
      fun_prop
    | succ i =>
      simp only [Fin.cons_succ, extra]
      induction i using Fin.lastCases with
      | last => simpa using hb'.mul p₁
      | cast i =>
        simp only [Fin.snoc_castSucc]
        induction i using Fin.lastCases with
        | last => simpa using hb'.mul p₀
        | cast i =>
          simp only [Fin.snoc_castSucc]
          induction i using Fin.lastCases with
          | last => simpa using hc'.mul (h₁.sub t₁)
          | cast i =>
            simp only [Fin.snoc_castSucc]
            induction i using Fin.lastCases with
            | last => simpa using hc'.mul (h₀.sub t₀)
            | cast i =>
              simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
              exact hc'.mul (contDiff_pi.1 hx i)
  · fin_cases i
    · exact (hc'.mul h₀).add ((contDiff_const.sub hc').mul p₀)
    · exact (hc'.mul h₁).add ((contDiff_const.sub hc').mul p₁)
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 2
      fun_prop

/-- The data of a stage beside its weights: a way to read off the parameters. -/
structure Reading (c b : ℝ → ℝ) where
  /-- The parameters of a point. -/
  toFun : ℝ × (Fin (r + 4) → ℝ) × ℝ × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ toFun
  eq_param : ∀ τ w, toFun (τ, S.extra (c τ) (b τ) w, S.stageFst (c τ) w, S.stageSnd (c τ) w) = w

variable {c b : ℝ → ℝ}

/-- The chart of a stage. -/
def chart (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) (R : S.Reading c b) :
    BdryChart 2 (r + 4) where
  pos := S.pos c b
  coord q := ![(R.toFun (q.1, Fin.tail q.2.1, q.2.2 0, q.2.2 1)).1,
    (R.toFun (q.1, Fin.tail q.2.1, q.2.2 0, q.2.2 1)).2, q.2.2 2]
  basis q := adapted S.κ (q.2 0, q.2 1) (S.field (q.2 0, q.2 1))
  contDiff_pos := S.contDiff_pos hc hb
  contDiff_coord := by
    have h := R.smooth.comp ((contDiff_fst.prodMk
      ((contDiff_pi.2 fun j : Fin (r + 4) => by simp only [Fin.tail]; fun_prop).prodMk
        (by fun_prop))) : ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 4 + 1) → ℝ) × (Fin 3 → ℝ) =>
          ((q.1, Fin.tail q.2.1, q.2.2 0, q.2.2 1) : ℝ × (Fin (r + 4) → ℝ) × ℝ × ℝ))
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact h.fst
    · exact h.snd
    · show ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 4 + 1) → ℝ) × (Fin 3 → ℝ) => q.2.2 2
      fun_prop
  coord_pos q := by
    funext i
    fin_cases i
    · simp [pos, R.eq_param]
    · simp [pos, R.eq_param]
    · rfl
  continuous_basis := by
    have hf : ∀ j, Continuous fun q : ℝ × (Fin 3 → ℝ) => S.field (q.2 0, q.2 1) j := fun j =>
      (continuous_apply j).comp (S.continuous_field.comp (by fun_prop))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp [adapted, profileDeriv]; have := hf 0; have := hf 1; fun_prop)
  linearIndependent_basis q := linearIndependent_adapted _ _ (S.field_det _).ne'

variable (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) (R : S.Reading c b)

/-- The height and the times along the derivative of a stage. -/
theorem deriv_chart (τ : ℝ) (p v : Fin 3 → ℝ) :
    ((S.chart hc hb R).deriv (τ, p) v).1 0 =
        S.κ * profileDeriv (p 0) * v 0 + S.κ * profileDeriv (p 1) * v 1 + v 2 ∧
      ((S.chart hc hb R).deriv (τ, p) v).2 = ![fderiv ℝ (S.stageFst (c τ)) (p 0, p 1) (v 0, v 1),
        fderiv ℝ (S.stageSnd (c τ)) (p 0, p 1) (v 0, v 1), v 2] := by
  have h : HasDerivAt (fun ε : ℝ => (S.chart hc hb R).pos (τ, p + ε • v))
      ((S.chart hc hb R).deriv (τ, p) v) 0 := by
    have hl : HasDerivAt (fun ε : ℝ => ((τ, p + ε • v) : ℝ × (Fin 3 → ℝ))) (0, v) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) τ).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    exact ((S.chart hc hb R).contDiff_pos.differentiable (by simp) (τ, p)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hl (by simp)
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hw : HasDerivAt (fun ε : ℝ => ((p 0 + ε * v 0, p 1 + ε * v 1) : ℝ × ℝ)) (v 0, v 1) 0 :=
    (e 0).prodMk (e 1)
  refine ⟨((hasDerivAt_pi.1 h.fst) 0).unique ?_, funext fun i => ((hasDerivAt_pi.1 h.snd) i).unique
    ?_⟩
  · refine ((((((e 0).sub_const 1).pow 2).const_sub (1 / 4)).sub
      (((e 1).sub_const 1).pow 2) |>.const_mul S.κ |>.add
        ((e 2).sub_const S.m)).congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
    · simp [chart, pos, profile]
    · simp [profileDeriv]
      ring
  · fin_cases i
    · exact ((S.differentiable_stageFst (c τ) (p 0, p 1)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw
        (by simp)).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos])
    · exact ((S.differentiable_stageSnd (c τ) (p 0, p 1)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw
        (by simp)).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos])
    · exact (e 2).congr_of_eventuallyEq (.of_forall fun ε => by simp [chart, pos])

/-- Away from the middle in either parameter the times of a stage change separately. -/
theorem exists_fderiv_stage {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {w : ℝ × ℝ}
    (h : (w.1 < 3 / 10 ∨ 17 / 10 < w.1) ∨ w.2 < 3 / 10 ∨ 17 / 10 < w.2) :
    ∃ d₀ d₁, 0 < d₀ ∧ 0 < d₁ ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (S.stageFst c) w v = d₀ * v.1 ∧ fderiv ℝ (S.stageSnd c) w v = d₁ * v.2 := by
  obtain ⟨d₀, hd₀, e₀⟩ := exists_hasDerivAt_line S.outer₀_lt hc w.1
  obtain ⟨d₁, hd₁, e₁⟩ := exists_hasDerivAt_line S.outer₁_lt hc w.2
  have hev : ∀ᶠ z in 𝓝 w, cutoff z.1 * cutoff z.2 = 0 := by
    rcases h with (h | h) | h | h
    · filter_upwards [(continuous_fst.tendsto w).eventually (gt_mem_nhds h)] with z hz
      simp [cutoff_eq_zero (Or.inl hz.le)]
    · filter_upwards [(continuous_fst.tendsto w).eventually (lt_mem_nhds h)] with z hz
      simp [cutoff_eq_zero (Or.inr hz.le)]
    · filter_upwards [(continuous_snd.tendsto w).eventually (gt_mem_nhds h)] with z hz
      simp [cutoff_eq_zero (Or.inl hz.le)]
    · filter_upwards [(continuous_snd.tendsto w).eventually (lt_mem_nhds h)] with z hz
      simp [cutoff_eq_zero (Or.inr hz.le)]
  have h₀ : HasFDerivAt (S.stageFst c) (d₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (e₀.comp_hasFDerivAt w hasFDerivAt_fst).congr_of_eventuallyEq (hev.mono fun z hz => by
      simp [stageFst, spreadFst, hz, lineFst])
  have h₁ : HasFDerivAt (S.stageSnd c) (d₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    (e₁.comp_hasFDerivAt w hasFDerivAt_snd).congr_of_eventuallyEq (hev.mono fun z hz => by
      simp [stageSnd, spreadSnd, hz, lineSnd])
  exact ⟨d₀, d₁, hd₀, hd₁, fun v => ⟨by rw [h₀.fderiv]; simp, by rw [h₁.fderiv]; simp⟩⟩

/-- The intervals of a stage. -/
def ints (P Q : IntSimplex 1 0) : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len 0 :=
  Snake.ints P Q S.J₂

/-- The height is nonnegative only near the middle. -/
theorem sq_le_of_nonneg {w : ℝ × ℝ} {y : ℝ}
    (hy : y ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0)))
    (h : 0 ≤ S.κ * (profile w.1 - (w.2 - 1) ^ 2) + (y - S.m)) :
    (w.1 - 1) ^ 2 + (w.2 - 1) ^ 2 ≤ 5 / 16 := by
  have h' := (abs_le.1 (S.abs_sub_le y hy)).2
  by_contra hlt
  have := mul_pos S.κ_pos
    (show 0 < (w.1 - 1) ^ 2 + (w.2 - 1) ^ 2 - 5 / 16 by linarith [not_le.1 hlt])
  simp only [profile] at h
  nlinarith

/-- At the zeros of the height it is not critical along the parameters. -/
theorem profileDeriv_ne_zero {w : ℝ × ℝ} {y : ℝ}
    (hy : y ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0)))
    (h : S.κ * (profile w.1 - (w.2 - 1) ^ 2) + (y - S.m) = 0) :
    S.κ * profileDeriv w.1 ≠ 0 ∨ S.κ * profileDeriv w.2 ≠ 0 := by
  by_contra hu
  push Not at hu
  simp [S.κ_pos.ne', profileDeriv] at hu
  have h' := (abs_le.1 (S.abs_sub_le y hy)).1
  rw [show w.1 = 1 by linarith [hu.1], show w.2 = 1 by linarith [hu.2]] at h
  simp [profile] at h
  nlinarith [S.κ_pos]

/-- **A stage is a cell.** -/
theorem isCell_chart (P P' Q Q' : IntSimplex 1 0)
    (hc01 : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ Icc (0 : ℝ) 1)
    (hmid : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ, w.1 ∈ Icc (3 / 10 : ℝ) (17 / 10) →
      w.2 ∈ Icc (3 / 10 : ℝ) (17 / 10) →
        ((1 - τ) * P.b 0 (ExtSimplex.vertex 0) + τ * P'.b 0 (ExtSimplex.vertex 0) <
            S.stageFst (c τ) w ∧
          S.stageFst (c τ) w <
            (1 - τ) * P.a 1 (ExtSimplex.vertex 0) + τ * P'.a 1 (ExtSimplex.vertex 0)) ∧
        (1 - τ) * Q.b 0 (ExtSimplex.vertex 0) + τ * Q'.b 0 (ExtSimplex.vertex 0) <
            S.stageSnd (c τ) w ∧
          S.stageSnd (c τ) w <
            (1 - τ) * Q.a 1 (ExtSimplex.vertex 0) + τ * Q'.a 1 (ExtSimplex.vertex 0)) :
    (S.chart hc hb R).IsCell (S.ints P Q) (S.ints P' Q') := by
  have hbox : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      ((S.chart hc hb R).pos (τ, p)).2 ∈ box (S.ints P Q) (S.ints P' Q') τ →
      p 2 ∈ Icc (S.J₂.a 0 (ExtSimplex.vertex 0)) (S.J₂.b 0 (ExtSimplex.vertex 0)) := by
    intro τ p hp
    have h₂ : (1 - τ) * S.J₂.a 0 (ExtSimplex.vertex 0) + τ * S.J₂.a 0 (ExtSimplex.vertex 0) <
        p 2 ∧ p 2 < (1 - τ) * S.J₂.b 0 (ExtSimplex.vertex 0) +
          τ * S.J₂.b 0 (ExtSimplex.vertex 0) := hp 2
    refine ⟨?_, ?_⟩ <;> linarith
  have hwall : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      ((S.chart hc hb R).pos (τ, p)).2 ∈ box (S.ints P Q) (S.ints P' Q') τ →
      ((S.chart hc hb R).pos (τ, p)).1 0 = 0 →
      (p 0 ∈ Icc (3 / 10 : ℝ) (17 / 10) ∧ p 1 ∈ Icc (3 / 10 : ℝ) (17 / 10)) ∧
        (S.κ * profileDeriv (p 0) ≠ 0 ∨ S.κ * profileDeriv (p 1) ≠ 0) := by
    intro τ p hp h0
    have h0' : S.κ * (profile (p 0) - (p 1 - 1) ^ 2) + (p 2 - S.m) = 0 := h0
    have := S.sq_le_of_nonneg (w := (p 0, p 1)) (hbox hp) h0'.ge
    obtain ⟨a₀, b₀⟩ := abs_le_of_sq_le_sq' (a := p 0 - 1) (b := 7 / 10)
      (by norm_num; linarith only [this, sq_nonneg (p 1 - 1)]) (by norm_num)
    obtain ⟨a₁, b₁⟩ := abs_le_of_sq_le_sq' (a := p 1 - 1) (b := 7 / 10)
      (by norm_num; linarith only [this, sq_nonneg (p 0 - 1)]) (by norm_num)
    exact ⟨⟨⟨by linarith only [a₀], by linarith only [b₀]⟩, by linarith only [a₁],
      by linarith only [b₁]⟩,
      S.profileDeriv_ne_zero (w := (p 0, p 1)) (hbox hp) h0'⟩
  have hmiss : ∀ (i : Fin 3) (j : Fin ((loopIndex 2 (zeroIndex 1) i).len + 1)) {τ : ℝ}
      {p : Fin 3 → ℝ}, τ ∈ Icc (0 : ℝ) 1 → i ≠ 2 →
      intA (S.ints P Q) (S.ints P' Q') τ i j ≤ ((S.chart hc hb R).pos (τ, p)).2 i →
      ((S.chart hc hb R).pos (τ, p)).2 i ≤ intB (S.ints P Q) (S.ints P' Q') τ i j →
      p 0 ∈ Icc (3 / 10 : ℝ) (17 / 10) → p 1 ∈ Icc (3 / 10 : ℝ) (17 / 10) → False := by
    intro i j τ p hτ hi ha hb' h₀ h₁
    obtain ⟨⟨l₀, r₀⟩, l₁, r₁⟩ := hmid τ hτ (p 0, p 1) h₀ h₁
    fin_cases i
    · fin_cases j
      · have : S.stageFst (c τ) (p 0, p 1) ≤
          (1 - τ) * P.b 0 (ExtSimplex.vertex 0) + τ * P'.b 0 (ExtSimplex.vertex 0) := hb'
        linarith
      · have : (1 - τ) * P.a 1 (ExtSimplex.vertex 0) + τ * P'.a 1 (ExtSimplex.vertex 0) ≤
          S.stageFst (c τ) (p 0, p 1) := ha
        linarith
    · fin_cases j
      · have : S.stageSnd (c τ) (p 0, p 1) ≤
          (1 - τ) * Q.b 0 (ExtSimplex.vertex 0) + τ * Q'.b 0 (ExtSimplex.vertex 0) := hb'
        linarith
      · have : (1 - τ) * Q.a 1 (ExtSimplex.vertex 0) + τ * Q'.a 1 (ExtSimplex.vertex 0) ≤
          S.stageSnd (c τ) (p 0, p 1) := ha
        linarith
    · exact absurd rfl hi
  refine ⟨⟨?_, fun i j τ hτ p hp ha hb' t => ?_⟩, fun τ hτ p hp h0 => ⟨![0, 0, 1], ?_⟩,
    fun i j τ hτ p hp h0 ha hb' => ?_, fun τ hτ p hp h0 a => ?_⟩
  · let B : IntSimplex 1 0 → IntSimplex 1 0 → ℝ := fun A A' =>
      |A.a 0 (ExtSimplex.vertex 0)| + |A'.a 0 (ExtSimplex.vertex 0)| +
        |A.b 1 (ExtSimplex.vertex 0)| + |A'.b 1 (ExtSimplex.vertex 0)|
    let m₀ := |(S.outer₀.b 0 (ExtSimplex.vertex 0) + S.outer₀.a 1 (ExtSimplex.vertex 0)) / 2|
    let m₁ := |(S.outer₁.b 0 (ExtSimplex.vertex 0) + S.outer₁.a 1 (ExtSimplex.vertex 0)) / 2|
    let C : ℝ := 3 * (B P P' + B Q Q' + m₀ + m₁) + 27 / 10
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc
      (a := ![-C, -C, S.J₂.a 0 (ExtSimplex.vertex 0)])
      (b := ![C, C, S.J₂.b 0 (ExtSimplex.vertex 0)]))
      ).exists_bound_of_continuousOn (f := fun q => ((S.chart hc hb R).pos q).1)
        (S.chart hc hb R).contDiff_pos.continuous.fst.continuousOn
    refine ⟨M, fun τ hτ p hp => hM (τ, p) ⟨hτ, ?_⟩⟩
    have h₀ := abs_le_of_moving hτ (show (1 - τ) * P.a 0 (ExtSimplex.vertex 0) +
        τ * P'.a 0 (ExtSimplex.vertex 0) < S.stageFst (c τ) (p 0, p 1) ∧
      S.stageFst (c τ) (p 0, p 1) < (1 - τ) * P.b 1 (ExtSimplex.vertex 0) +
        τ * P'.b 1 (ExtSimplex.vertex 0) from hp 0)
    have h₁ := abs_le_of_moving hτ (show (1 - τ) * Q.a 0 (ExtSimplex.vertex 0) +
        τ * Q'.a 0 (ExtSimplex.vertex 0) < S.stageSnd (c τ) (p 0, p 1) ∧
      S.stageSnd (c τ) (p 0, p 1) < (1 - τ) * Q.b 1 (ExtSimplex.vertex 0) +
        τ * Q'.b 1 (ExtSimplex.vertex 0) from hp 1)
    have hB : ∀ A A', 0 ≤ B A A' := fun A A' => by positivity
    have hm₀ : 0 ≤ m₀ := abs_nonneg _
    have hm₁ : 0 ≤ m₁ := abs_nonneg _
    have hC : 17 / 10 < C := by
      simp only [C]
      linarith [hB P P', hB Q Q']
    have hu₀ : |p 0| ≤ C := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      have hz : cutoff (p 0) = 0 := cutoff_eq_zero (by
        rcases lt_abs.1 hlt' with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      simp only [stageFst, spreadFst, hz, zero_mul, sub_zero, one_mul, zero_add, lineFst] at h₀
      have := abs_le_of_stage (B := B P P' + B Q Q' + m₀ + m₁) S.outer₀_lt (hc01 τ hτ)
        (by simp only [B, m₀, m₁] at *; linarith only [h₀, hB Q Q', hm₀, hm₁])
      simp only [C] at hlt'
      linarith
    have hu₁ : |p 1| ≤ C := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      have hz : cutoff (p 1) = 0 := cutoff_eq_zero (by
        rcases lt_abs.1 hlt' with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      simp only [stageSnd, spreadSnd, hz, mul_zero, zero_mul, sub_zero, one_mul, zero_add,
        lineSnd] at h₁
      have := abs_le_of_stage (B := B P P' + B Q Q' + m₀ + m₁) S.outer₁_lt (hc01 τ hτ)
        (by simp only [B, m₀, m₁] at *; linarith only [h₁, hB P P', hm₀, hm₁])
      simp only [C] at hlt'
      linarith
    obtain ⟨h2a, h2b⟩ := hbox hp
    exact ⟨fun i => by fin_cases i <;> simp [(abs_le.1 hu₀).1, (abs_le.1 hu₁).1, h2a],
      fun i => by fin_cases i <;> simp [(abs_le.1 hu₀).2, (abs_le.1 hu₁).2, h2b]⟩
  · by_cases hi : i = 2
    · subst hi
      refine ⟨![0, 0, t 2], fun k hk => ?_⟩
      rw [(S.deriv_chart hc hb R τ p _).2]
      fin_cases k
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · rfl
    · have hu : (p 0 < 3 / 10 ∨ 17 / 10 < p 0) ∨ p 1 < 3 / 10 ∨ 17 / 10 < p 1 := by
        by_contra hu
        simp only [not_or, not_lt] at hu
        exact hmiss i j hτ hi ha hb' hu.1 hu.2
      obtain ⟨d₀, d₁, hd₀, hd₁, hd⟩ := S.exists_fderiv_stage (hc01 τ hτ) (w := (p 0, p 1)) hu
      refine ⟨![t 0 / d₀, t 1 / d₁, t 2], fun k _ => ?_⟩
      rw [(S.deriv_chart hc hb R τ p _).2]
      fin_cases k
      · show fderiv ℝ (S.stageFst (c τ)) (p 0, p 1) (t 0 / d₀, t 1 / d₁) = t 0
        rw [(hd _).1, mul_div_cancel₀ _ hd₀.ne']
      · show fderiv ℝ (S.stageSnd (c τ)) (p 0, p 1) (t 0 / d₀, t 1 / d₁) = t 1
        rw [(hd _).2, mul_div_cancel₀ _ hd₁.ne']
      · rfl
  · rw [(S.deriv_chart hc hb R τ p _).1]
    simp
  · obtain ⟨⟨h₀, h₁⟩, hne⟩ := hwall hp h0
    by_cases hi : i = 2
    · subst hi
      rcases hne with hne | hne
      · refine ⟨![1, 0, 0], ?_, fun k hk => ?_⟩
        · rw [(S.deriv_chart hc hb R τ p _).1]
          simpa using hne
        · rw [(S.deriv_chart hc hb R τ p _).2]
          fin_cases k
          · exact absurd hk (by decide)
          · exact absurd hk (by decide)
          · rfl
      · refine ⟨![0, 1, 0], ?_, fun k hk => ?_⟩
        · rw [(S.deriv_chart hc hb R τ p _).1]
          simpa using hne
        · rw [(S.deriv_chart hc hb R τ p _).2]
          fin_cases k
          · exact absurd hk (by decide)
          · exact absurd hk (by decide)
          · rfl
    · exact (hmiss i j hτ hi ha hb' h₀ h₁).elim
  · refine congrArg SignType.sign ?_
    rw [Prod.fst_sum, Finset.sum_apply]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, BdryChart.frame,
      fun i => (S.deriv_chart hc hb R τ p ((S.chart hc hb R).basis (τ, p) i)).1]
    simp [chart, adapted, Fin.sum_univ_three, Fin.last]

/-- The parameters read from a point of the first stage. -/
def startReading : S.Reading (fun _ => 1) id where
  toFun q := S.param (Fin.init (Fin.init (Fin.init (Fin.init q.2.1))),
    q.2.2.1 - q.2.1 (Fin.last r).castSucc.castSucc.castSucc,
    q.2.2.2 - q.2.1 (Fin.last (r + 1)).castSucc.castSucc)
  smooth := S.contDiff_param.comp
    ((contDiff_pi.2 fun i : Fin r => by simp only [Fin.init]; fun_prop).prodMk
      ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin (r + 4) → ℝ) × ℝ × ℝ =>
        q.2.2.1 - q.2.1 (Fin.last r).castSucc.castSucc.castSucc).prodMk (by fun_prop)))
  eq_param τ w := by simp [extra, stageFst, stageSnd, S.param_surface]

/-- The parameters read from a point of the second stage. -/
def middleReading : S.Reading (fun τ => 1 - τ) fun _ => 1 where
  toFun q := (q.2.1 (Fin.last (r + 2)).castSucc, q.2.1 (Fin.last (r + 3)))
  smooth := by fun_prop
  eq_param τ w := by simp [extra]

/-- The parameters read from a point of the third stage. -/
def finishReading : S.Reading (fun _ => 0) fun τ => 1 - τ where
  toFun q := (q.2.2.1, q.2.2.2)
  smooth := by fun_prop
  eq_param τ w := by simp [stageFst, stageSnd]

/-- The first stage, which adds the parameters as coordinates. -/
def startChart : BdryChart 2 (r + 4) :=
  S.chart contDiff_const contDiff_id S.startReading

/-- The second stage, which brings the times to the parameters. -/
def middleChart : BdryChart 2 (r + 4) :=
  S.chart (contDiff_const.sub contDiff_id) contDiff_const S.middleReading

/-- The third stage, which removes the coordinates. -/
def finishChart : BdryChart 2 (r + 4) :=
  S.chart contDiff_const (contDiff_const.sub contDiff_id) S.finishReading

/-- The first stage is a cell. -/
theorem isCell_start :
    S.startChart.IsCell (S.ints S.outer₀ S.outer₁) (S.ints S.outer₀ S.outer₁) :=
  S.isCell_chart _ _ _ S.outer₀ S.outer₀ S.outer₁ S.outer₁ (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    fun τ _ w h₀ h₁ => by
    obtain ⟨⟨e₀, e₀'⟩, e₁, e₁'⟩ := S.spread_mem h₀ h₁
    simp only [stageFst, stageSnd]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A parameter in the middle lies between the cuts of the standard intervals, also combined
with a value between other cuts. -/
theorem mem_of_middle {lo hi x u τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (3 / 10 : ℝ) (17 / 10)) (hx : lo < x ∧ x < hi) :
    (1 - τ) * lo + τ * (1 / 4) < (1 - τ) * x + (1 - (1 - τ)) * u ∧
      (1 - τ) * x + (1 - (1 - τ)) * u < (1 - τ) * hi + τ * (7 / 4) := by
  obtain ⟨hu₀, hu₁⟩ := hu
  rcases hτ.2.eq_or_lt with rfl | h
  · constructor <;> linarith
  · constructor
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hx.1),
        mul_nonneg hτ.1 (show 0 ≤ u - 1 / 4 by linarith)]
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hx.2),
        mul_nonneg hτ.1 (show 0 ≤ 7 / 4 - u by linarith)]

/-- The second stage is a cell. -/
theorem isCell_middle :
    S.middleChart.IsCell (S.ints S.outer₀ S.outer₁) (S.ints standardPair standardPair) :=
  S.isCell_chart _ _ _ S.outer₀ standardPair S.outer₁ standardPair
    (fun τ hτ => ⟨by simp only [id_eq]; linarith [hτ.2], by simp only [id_eq]; linarith [hτ.1]⟩)
    fun τ hτ w h₀ h₁ => by
    obtain ⟨e₀, e₁⟩ := S.spread_mem h₀ h₁
    exact ⟨mem_of_middle hτ h₀ e₀, mem_of_middle hτ h₁ e₁⟩

/-- The third stage is a cell. -/
theorem isCell_finish :
    S.finishChart.IsCell (S.ints standardPair standardPair) (S.ints standardPair standardPair) :=
  S.isCell_chart _ _ _ standardPair standardPair standardPair standardPair
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) fun τ hτ w h₀ h₁ => by
    show ((1 - τ) * (1 / 4) + τ * (1 / 4) < _ ∧ _ < (1 - τ) * (7 / 4) + τ * (7 / 4)) ∧
      (1 - τ) * (1 / 4) + τ * (1 / 4) < _ ∧ _ < (1 - τ) * (7 / 4) + τ * (7 / 4)
    simp only [stageFst, stageSnd]
    obtain ⟨a₀, b₀⟩ := h₀
    obtain ⟨a₁, b₁⟩ := h₁
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The field with the first coordinates reversed is negatively oriented. -/
theorem flip_field_det (w : ℝ × ℝ) :
    (flip (S.field w) 0).1 * (flip (S.field w) 1).2 -
      (flip (S.field w) 0).2 * (flip (S.field w) 1).1 < 0 := by
  have := S.field_det w
  simp [flip]
  linarith

/-- The bases along the turn. -/
def turnBasis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  adapted S.κ (q.2 0, q.2 1) (flip (FingerTurn.turnField (fun w => flip (S.field w))
    (Set.projIcc (0 : ℝ) 1 zero_le_one q.1) (q.2 0, q.2 1)))

/-- They vary continuously. -/
theorem continuous_turnBasis : Continuous S.turnBasis := by
  have hF : Continuous fun w => flip (S.field w) := by
    refine continuous_pi fun i => ?_
    have h₀ := (continuous_apply 0).comp S.continuous_field
    have h₁ := (continuous_apply 1).comp S.continuous_field
    fin_cases i
    · exact (continuous_fst.comp h₀).neg.prodMk (continuous_snd.comp h₀)
    · exact (continuous_fst.comp h₁).neg.prodMk (continuous_snd.comp h₁)
  have hw : Continuous fun q : ℝ × (Fin 3 → ℝ) => ((q.1, q.2 0, q.2 1) : ℝ × ℝ × ℝ) := by
    fun_prop
  have a₀ := continuous_fst.comp ((FingerTurn.continuous_turnField hF 0).comp hw)
  have b₀ := continuous_snd.comp ((FingerTurn.continuous_turnField hF 0).comp hw)
  have a₁ := continuous_fst.comp ((FingerTurn.continuous_turnField hF 1).comp hw)
  have b₁ := continuous_snd.comp ((FingerTurn.continuous_turnField hF 1).comp hw)
  simp only [Function.comp_def] at a₀ b₀ a₁ b₁
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp [turnBasis, adapted, flip_zero, flip_one, profileDeriv]; fun_prop)

/-- They are independent. -/
theorem linearIndependent_turnBasis (q : ℝ × (Fin 3 → ℝ)) :
    LinearIndependent ℝ (S.turnBasis q) := by
  refine linearIndependent_adapted _ _ ?_
  have h := FingerTurn.turnField_det S.flip_field_det
    (Set.projIcc (0 : ℝ) 1 zero_le_one q.1).2 (q.2 0, q.2 1)
  simp only [flip_zero, flip_one]
  refine ne_of_gt ?_
  linarith

/-- The turn of the frame. -/
def turnChart : BdryChart 2 0 :=
  graphOf (fun q => FingerDisc.height S.κ S.m (0, q.2))
    ((FingerDisc.contDiff_height S.κ S.m).comp (contDiff_const.prodMk contDiff_snd))
    S.turnBasis S.continuous_turnBasis S.linearIndependent_turnBasis

/-- The turn is a cell. -/
theorem isCell_turn :
    S.turnChart.IsCell (S.ints standardPair standardPair) (S.ints standardPair standardPair) := by
  have hb₂ : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      p ∈ box (S.ints standardPair standardPair) (S.ints standardPair standardPair) τ →
      -(S.κ / 16) ≤ p 2 - S.m ∧ p 2 - S.m ≤ S.κ / 16 := fun {τ p} hp => by
    have h := hp 2
    rw [intA_self, intB_self] at h
    exact abs_le.1 (S.abs_sub_le _ ⟨h.1.le, h.2.le⟩)
  have hout : ∀ {x : ℝ} (j : Fin 2), standardPair.a j (ExtSimplex.vertex 0) ≤ x →
      x ≤ standardPair.b j (ExtSimplex.vertex 0) → 9 / 16 ≤ (x - 1) ^ 2 := fun {x} j ha hb => by
    fin_cases j
    · have : x ≤ 1 / 4 := hb
      nlinarith
    · have : 7 / 4 ≤ x := ha
      nlinarith
  refine isCell_graphOf (g := fun _ => FingerDisc.grad S.κ 0)
    (fun _ p v => FingerDisc.hasDerivAt_height S.κ S.m 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p _ _ => by simp [turnBasis, adapted, FingerDisc.grad, FingerDisc.slopeFst,
      FingerDisc.slopeSnd, profileDeriv, Fin.sum_univ_three]; constructor <;> ring
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact (FingerDisc.height_neg_of_outer S.κ_pos (hb₂ hp).2
      (le_add_of_le_of_nonneg (hout j ha hb) (sq_nonneg _))).ne
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact absurd hz (FingerDisc.height_neg_of_outer S.κ_pos (hb₂ hp).2
      (le_add_of_nonneg_of_le (sq_nonneg _) (hout j ha hb))).ne
  · by_contra hg
    push Not at hg
    obtain ⟨h₀, h₁⟩ := hg
    simp [FingerDisc.grad, FingerDisc.slopeFst, FingerDisc.slopeSnd, S.κ_pos.ne',
      profileDeriv] at h₀ h₁
    exact (FingerDisc.height_pos_of_middle S.κ_pos ⟨le_rfl, zero_le_one⟩ (hb₂ hp).1
      (by linarith) (by rw [show p 1 = 1 by linarith]; norm_num)).ne' hz

/-! ### The path to the disc -/

/-- The inclusion of the height among the coordinates. -/
def heightIncl (r : ℕ) : (Fin 1 → ℝ) →L[ℝ] (Fin (r + 4 + 1) → ℝ) :=
  Strip.heightIncl (r + 2)

/-- **A fan is joined to the standard disc.** -/
theorem π₀_mk_start :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1))))
        (BdryChart.cell S.isCell_start fun _ : Fin 1 => 0) =
      SSet.π₀.mk (BdryChart.cell (FingerDisc.isCell_disc S.κ_pos S.abs_sub_le)
        fun _ : Fin 1 => 0) := by
  have hid : ∀ x : Fin (r + 4 + 1) → ℝ,
      extendZero (r + 4 + 1) (ContinuousLinearMap.id ℝ (Fin (r + 4 + 1) → ℝ) x) =
        extendZero (r + 4 + 1) x := fun _ => rfl
  have e₁ : (BdryChart.cell S.isCell_start fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_middle fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    exact Strip.frame_congr _ hid (fun x => by simp [startChart, middleChart, chart, pos]) p rfl
  have e₂ : (BdryChart.cell S.isCell_middle fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_finish fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    exact Strip.frame_congr _ hid (fun x => by simp [middleChart, finishChart, chart, pos]) p rfl
  have e₃ : (BdryChart.cell S.isCell_finish fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell S.isCell_turn fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    refine Strip.frame_congr (heightIncl r) Strip.extendZero_heightIncl (fun x => ?_) p ?_
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · induction i using Fin.cases with
        | zero =>
          simp [finishChart, chart, pos, turnChart, graphOf, FingerDisc.height, heightIncl,
            Strip.heightIncl]
        | succ i =>
          show S.extra 0 (1 - id 1) (x 0, x 1) i = 0
          induction i using Fin.lastCases with
          | last => simp [extra]
          | cast i =>
            induction i using Fin.lastCases with
            | last => simp [extra]
            | cast i =>
              induction i using Fin.lastCases with
              | last => simp [extra]
              | cast i => induction i using Fin.lastCases <;> simp [extra]
      · fin_cases i <;> simp [finishChart, chart, pos, stageFst, stageSnd, turnChart, graphOf]
    · simp [finishChart, chart, turnChart, graphOf, turnBasis, FingerTurn.turnField_zero, flip]
      funext i
      fin_cases i <;> rfl
  have e₄ : (BdryChart.cell S.isCell_turn fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell (FingerDisc.isCell_disc S.κ_pos S.abs_sub_le) fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]; rfl) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
    refine Strip.frame_congr (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
      (fun x => by simp [turnChart, BdryChart.at_, FingerDisc.chart, graphOf]) p ?_
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnChart, turnBasis, BdryChart.at_, FingerDisc.chart, graphOf, adapted,
        FingerTurn.turnField_one S.flip_field_det, flip_zero,
        flip_one, FingerDisc.basis, FingerDisc.weight,
        FingerDisc.slopeFst, FingerDisc.slopeSnd, profileDeriv, mul_assoc, mul_left_comm]
  exact (π₀_mk_cell_eq _).trans <| (congrArg SSet.π₀.mk e₁).trans <| (π₀_mk_cell_eq _).trans <|
    (congrArg SSet.π₀.mk e₂).trans <| (π₀_mk_cell_eq _).trans <| (congrArg SSet.π₀.mk e₃).trans <|
      (π₀_mk_cell_eq _).trans (congrArg SSet.π₀.mk e₄)

/-! ### The fan at positive height -/

/-- Four coordinates equal to zero added at the end. -/
theorem extendZero_snoc_zero (a : ℝ) (v : Fin r → ℝ) :
    extendZero (r + 4 + 1) (Fin.cons a (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v 0) 0) 0) 0)) =
      extendZero (r + 1) (Fin.cons a v) :=
  (Strip.extendZero_snoc_zero (r := r + 2) a (Fin.snoc (Fin.snoc v 0) 0)).trans
    (Strip.extendZero_snoc_zero a v)

/-- Near the middle the first stage begins at the fan. -/
theorem pos_start {p : Fin 3 → ℝ} (h₀ : (p 0 - 1) ^ 2 ≤ 9 / 25) (h₁ : (p 1 - 1) ^ 2 ≤ 9 / 25) :
    extendZeroProd (r + 4 + 1) 3 (S.startChart.pos (0, p)) =
      (extendZero (r + 1) (Fin.cons (S.κ * (profile (p 0) - (p 1 - 1) ^ 2) + (p 2 - S.m))
          (S.surface (p 0, p 1))),
        ![S.timeFst (p 0, p 1), S.timeSnd (p 0, p 1), p 2]) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (extendZero_snoc_zero _ _)
    simp [startChart, chart, pos, extra, spreadFst, spreadSnd, cutoff_eq_one h₀,
      cutoff_eq_one h₁, extendZeroProd]
  · simp [startChart, chart, pos, stageFst, stageSnd, spreadFst, spreadSnd, cutoff_eq_one h₀,
      cutoff_eq_one h₁, extendZeroProd]

/-- Near the middle the derivative of the first stage at the beginning is that of the fan. -/
theorem deriv_start {p : Fin 3 → ℝ} (h₀ : (p 0 - 1) ^ 2 < 9 / 25) (h₁ : (p 1 - 1) ^ 2 < 9 / 25)
    (v : Fin 3 → ℝ) :
    S.startChart.deriv (0, p) v =
      (Fin.cons (S.κ * profileDeriv (p 0) * v 0 + S.κ * profileDeriv (p 1) * v 1 + v 2)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (fderiv ℝ S.surface (p 0, p 1) (v 0, v 1)) 0) 0) 0) 0),
        ![fderiv ℝ S.timeFst (p 0, p 1) (v 0, v 1), fderiv ℝ S.timeSnd (p 0, p 1) (v 0, v 1),
          v 2]) := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hw : HasDerivAt (fun ε : ℝ => ((p 0 + ε * v 0, p 1 + ε * v 1) : ℝ × ℝ)) (v 0, v 1) 0 :=
    (e 0).prodMk (e 1)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), cutoff (p 0 + ε * v 0) = 1 ∧ cutoff (p 1 + ε * v 1) = 1 := by
    filter_upwards [(show Continuous fun ε : ℝ => (p 0 + ε * v 0 - 1) ^ 2 by fun_prop
      ).continuousAt.eventually_lt continuousAt_const (by simpa using h₀),
      (show Continuous fun ε : ℝ => (p 1 + ε * v 1 - 1) ^ 2 by fun_prop
      ).continuousAt.eventually_lt continuousAt_const (by simpa using h₁)] with ε a b
    exact ⟨cutoff_eq_one a.le, cutoff_eq_one b.le⟩
  have ht₀ : HasDerivAt (fun ε : ℝ => S.timeFst (p 0 + ε * v 0, p 1 + ε * v 1))
      (fderiv ℝ S.timeFst (p 0, p 1) (v 0, v 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := S.timeFst) 0
      ((S.contDiff_timeFst.differentiable (by simp) (p 0, p 1)).hasFDerivAt) hw (by simp)
  have ht₁ : HasDerivAt (fun ε : ℝ => S.timeSnd (p 0 + ε * v 0, p 1 + ε * v 1))
      (fderiv ℝ S.timeSnd (p 0, p 1) (v 0, v 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := S.timeSnd) 0
      ((S.contDiff_timeSnd.differentiable (by simp) (p 0, p 1)).hasFDerivAt) hw (by simp)
  have hs : ∀ j, HasDerivAt (fun ε : ℝ => S.surface (p 0 + ε * v 0, p 1 + ε * v 1) j)
      (fderiv ℝ S.surface (p 0, p 1) (v 0, v 1) j) 0 :=
    hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt_of_eq (l := S.surface) 0
      ((S.contDiff_surface.differentiable (by simp) (p 0, p 1)).hasFDerivAt) hw (by simp))
  refine deriv_apply_eq _ (HasDerivAt.prodMk
    (f₁ := fun ε : ℝ => (S.startChart.pos (0, p + ε • v)).1)
    (f₂ := fun ε : ℝ => (S.startChart.pos (0, p + ε • v)).2)
    (hasDerivAt_pi.2 fun j => ?_) (hasDerivAt_pi.2 fun j => ?_))
  · induction j using Fin.cases with
    | zero =>
      refine ((((((e 0).sub_const 1).pow 2).const_sub (1 / 4)).sub
        (((e 1).sub_const 1).pow 2) |>.const_mul S.κ |>.add
          ((e 2).sub_const S.m)).congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
      · simp [startChart, chart, pos, profile]
      · simp [profileDeriv]
        ring
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (.of_forall fun ε => ?_) |>.congr_deriv ?_
        · show S.extra 1 (id 0) _ (Fin.last (r + 3)) = 0
          simp [extra]
        · show 0 = Fin.snoc (α := fun _ => ℝ) _ 0 (Fin.last (r + 3))
          simp
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
            (.of_forall fun ε => ?_) |>.congr_deriv ?_
          · show S.extra 1 (id 0) _ (Fin.last (r + 2)).castSucc = 0
            simp [extra]
          · simp
        | cast j =>
          induction j using Fin.lastCases with
          | last =>
            refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
              (hev.mono fun ε hε => ?_) |>.congr_deriv ?_
            · show S.extra 1 (id 0) _ (Fin.last (r + 1)).castSucc.castSucc = 0
              simp [extra, spreadSnd, hε.1, hε.2]
            · simp
          | cast j =>
            induction j using Fin.lastCases with
            | last =>
              refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
                (hev.mono fun ε hε => ?_) |>.congr_deriv ?_
              · show S.extra 1 (id 0) _ (Fin.last r).castSucc.castSucc.castSucc = 0
                simp [extra, spreadFst, hε.1, hε.2]
              · simp
            | cast j =>
              refine (hs j).congr_of_eventuallyEq (.of_forall fun ε => ?_) |>.congr_deriv ?_
              · show S.extra 1 (id 0) _ j.castSucc.castSucc.castSucc.castSucc = _
                simp [extra]
              · simp
  · fin_cases j
    · exact ht₀.congr_of_eventuallyEq (hev.mono fun ε hε => by
        simp [startChart, chart, pos, stageFst, spreadFst, hε.1, hε.2])
    · exact ht₁.congr_of_eventuallyEq (hev.mono fun ε hε => by
        simp [startChart, chart, pos, stageSnd, spreadSnd, hε.1, hε.2])
    · exact (e 2).congr_of_eventuallyEq (.of_forall fun ε => by simp [startChart, chart, pos])

/-- Near the middle its frame is that of the fan, lifted by the height. -/
theorem frame_start {p : Fin 3 → ℝ} (h₀ : (p 0 - 1) ^ 2 < 9 / 25) (h₁ : (p 1 - 1) ^ 2 < 9 / 25)
    (i : Fin 3) :
    extendZeroProd (r + 4 + 1) 3 (S.startChart.frame (0, p) i) =
      (extendZero (r + 1) (Fin.cons
          (S.κ * profileDeriv (p 0) * adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 0 +
            S.κ * profileDeriv (p 1) * adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 1 +
            adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 2)
          (fderiv ℝ S.surface (p 0, p 1) (adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 0,
            adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 1))),
        ![fderiv ℝ S.timeFst (p 0, p 1) (adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 0,
            adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 1),
          fderiv ℝ S.timeSnd (p 0, p 1) (adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 0,
            adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 1),
          adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i 2]) := by
  show extendZeroProd (r + 4 + 1) 3
    (S.startChart.deriv (0, p) (adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i)) = _
  rw [S.deriv_start h₀ h₁]
  exact Prod.ext (extendZero_snoc_zero _ _) rfl

end Fan

end HigherFusion.FingerFan

end
