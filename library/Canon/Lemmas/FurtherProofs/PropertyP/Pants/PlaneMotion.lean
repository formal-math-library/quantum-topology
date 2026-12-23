/-
Motions of points in the plane without two points, with square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Plane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Motions of points in the plane without two points

A point `z` of the plane without `0` and `1`, with square roots of `z` and `1 - z`, is moved from
the neighbourhood of one of the three ends to a point near `1 / 2`, and from there round `0` and
round `1`.  The last two motions lead back to the same point with two different changes of the
signs of the roots.  All motions are holomorphic in a logarithm `w` of the first point.

## Main definitions

* `FurtherProofs.PropertyP.IsRootPoint p`: a point of the plane with the two roots.
* `FurtherProofs.PropertyP.endSymmetry k`: the symmetry which carries `0` to the end `k`.
* `FurtherProofs.PropertyP.planeMotion k j`: the motions.

## Main results

* `FurtherProofs.PropertyP.planeMotion_start`, `planeMotion_end`: the ends of the motions.
-/

open scoped ContDiff Topology
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A point `z` of the plane without `0` and `1`, with square roots of `z` and `1 - z`. -/
structure IsRootPoint (p : ℂ × (Fin 2 → ℂ)) : Prop where
  mem : p.1 ∈ pants
  sq_zero : p.2 0 ^ 2 = p.1
  sq_one : p.2 1 ^ 2 = 1 - p.1

theorem IsRootPoint.ne_zero {p : ℂ × (Fin 2 → ℂ)} (hp : IsRootPoint p) : p.1 ≠ 0 :=
  (mem_pants.1 hp.mem).1

/-- The symmetries which carry `0` to the points `0`, `1` and `∞`, with the square roots. -/
def endSymmetry (k : Fin 3) (p : ℂ × (Fin 2 → ℂ)) : ℂ × (Fin 2 → ℂ) :=
  (pantsMap k p.1, ![p.2, ![p.2 1, p.2 0], ![(p.2 0)⁻¹, I * p.2 1 * (p.2 0)⁻¹]] k)

theorem IsRootPoint.endSymmetry {p : ℂ × (Fin 2 → ℂ)} (hp : IsRootPoint p) (k : Fin 3) :
    IsRootPoint (endSymmetry k p) := by
  fin_cases k
  · exact hp
  · exact ⟨pantsMap_mem hp.mem 1, hp.sq_one, hp.sq_zero.trans (sub_sub_cancel _ _).symm⟩
  · refine ⟨pantsMap_mem hp.mem 2, (inv_pow _ _).trans (congrArg _ hp.sq_zero), ?_⟩
    · show (I * p.2 1 * (p.2 0)⁻¹) ^ 2 = 1 - p.1⁻¹
      rw [mul_pow, mul_pow, I_sq, inv_pow, hp.sq_one, hp.sq_zero]
      field_simp [hp.ne_zero]
      ring

/-- Changes of the signs of the roots. -/
def changeSigns (g : Fin 2 → ℤˣ) (p : ℂ × (Fin 2 → ℂ)) : ℂ × (Fin 2 → ℂ) :=
  (p.1, fun i => (g i : ℤ) * p.2 i)

/-- The changes of signs after a symmetry. -/
def symmetrySigns : Fin 3 → (Fin 2 → ℤˣ) → Fin 2 → ℤˣ :=
  ![id, fun g => ![g 1, g 0], fun g => ![g 0, g 1 * g 0]]

theorem endSymmetry_changeSigns (k : Fin 3) (g : Fin 2 → ℤˣ) (p : ℂ × (Fin 2 → ℂ)) :
    endSymmetry k (changeSigns g p) = changeSigns (symmetrySigns k g) (endSymmetry k p) := by
  fin_cases k
  · rfl
  · refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  · refine Prod.ext rfl (funext fun i => ?_)
    have h : ∀ (g : ℤˣ) (z : ℂ), (((g : ℤ) : ℂ) * z)⁻¹ = (g : ℤ) * z⁻¹ := fun g z => by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [inv_neg]
    fin_cases i
    · exact h _ _
    · show I * ((g 1 : ℤ) * p.2 1) * ((g 0 : ℤ) * p.2 0)⁻¹ =
        ((g 1 * g 0 : ℤˣ) : ℤ) * (I * p.2 1 * (p.2 0)⁻¹)
      rw [h]
      push_cast
      ring

/-- A logarithm of `z` gives the point `z` with its roots, if `z` is in the unit disc. -/
def rootPoint (l : ℂ) : ℂ × (Fin 2 → ℂ) := (exp l, ![exp (l / 2), exp (log (1 - exp l) / 2)])

theorem norm_exp_lt_one {l : ℂ} (hl : l.re < 0) : ‖exp l‖ < 1 := by
  rw [norm_exp]
  exact Real.exp_lt_one_iff.2 hl

theorem one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ slitPlane :=
  Or.inl (by
    rw [sub_re, one_re]
    linarith [(re_le_norm z)])

theorem exp_half_sq (l : ℂ) : exp (l / 2) ^ 2 = exp l := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem isRootPoint_rootPoint {l : ℂ} (hl : l.re < 0) : IsRootPoint (rootPoint l) := by
  have h1 := norm_exp_lt_one hl
  refine ⟨mem_pants.2 ⟨exp_ne_zero l, fun h => ?_⟩, exp_half_sq l,
    (exp_half_sq _).trans (exp_log ?_)⟩
  · rw [show exp l = 1 from h, norm_one] at h1
    exact lt_irrefl _ h1
  · exact slitPlane_ne_zero (one_sub_mem_slitPlane h1)

theorem rootPoint_add (l : ℂ) :
    rootPoint (l + 2 * Real.pi * I) = changeSigns ![-1, 1] (rootPoint l) := by
  have h1 : exp (l + 2 * Real.pi * I) = exp l := exp_periodic l
  refine Prod.ext h1 (funext fun i => ?_)
  fin_cases i
  · show exp ((l + 2 * Real.pi * I) / 2) = ((-1 : ℤˣ) : ℤ) * exp (l / 2)
    rw [show (l + 2 * Real.pi * I) / 2 = l / 2 + Real.pi * I by ring, exp_add, exp_pi_mul_I]
    push_cast
    ring
  · show exp (log (1 - exp (l + 2 * Real.pi * I)) / 2) = ((1 : ℤˣ) : ℤ) * exp (log (1 - exp l) / 2)
    rw [h1]
    simp

/-- The point near `1 / 2` to which the points are moved. -/
def midPoint (w : ℂ) : ℂ := exp (w / 200) / 2

/-- The logarithms of the moved points at the time `x.1`, for the logarithm `x.2` of the point at
the beginning, up to a factor. -/
def motionLog : Fin 3 → ℝ × ℂ → ℂ :=
  ![fun x => (1 - x.1) * (x.2 - log 4) + x.1 * (x.2 / 200 - log 2),
    fun x => x.2 / 200 - log 2 + x.1 * (2 * Real.pi * I),
    fun x => log (1 - midPoint x.2) + x.1 * (2 * Real.pi * I)]

/-- The motions at the end `k`: to the point near `1 / 2`, and from there round two of the ends. -/
def planeMotion (k j : Fin 3) (x : ℝ × ℂ) : ℂ × (Fin 2 → ℂ) :=
  endSymmetry k (endSymmetry (![0, 0, 1] j) (rootPoint (motionLog j x)))

/-- The domain of the motions. -/
def motionDomain : Set (ℝ × ℂ) := {x | ‖x.2‖ < 20 ∧ (motionLog 0 x).re < 0}

theorem norm_midPoint_sub_le {w : ℂ} (hw : ‖w‖ < 20) : ‖midPoint w - 1 / 2‖ ≤ 1 / 10 := by
  have h1 : ‖w / 200‖ ≤ 1 / 10 := by
    rw [norm_div]
    norm_num
    linarith
  have h2 := norm_exp_sub_one_le (h1.trans (by norm_num))
  rw [midPoint, ← sub_div, norm_div]
  norm_num
  linarith

theorem norm_midPoint_mem {w : ℂ} (hw : ‖w‖ < 20) : ‖midPoint w‖ ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
  have h1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (norm_midPoint_sub_le hw))
  norm_num at h1
  exact ⟨by linarith, by linarith⟩

theorem norm_one_sub_midPoint_mem {w : ℂ} (hw : ‖w‖ < 20) :
    ‖1 - midPoint w‖ ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
  have h2 : ‖(1 - midPoint w) - 1 / 2‖ = ‖midPoint w - 1 / 2‖ := by
    rw [← norm_neg]
    congr 1
    ring
  have h1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (h2.trans_le (norm_midPoint_sub_le hw)))
  norm_num at h1
  exact ⟨by linarith, by linarith⟩

theorem exp_motionLog_one (x : ℝ × ℂ) :
    exp (motionLog 1 x) = midPoint x.2 * exp (x.1 * (2 * Real.pi * I)) := by
  show exp (x.2 / 200 - log 2 + x.1 * (2 * Real.pi * I)) = _
  rw [exp_add, exp_sub, exp_log two_ne_zero]
  rfl

theorem exp_motionLog_two {x : ℝ × ℂ} (hx : ‖x.2‖ < 20) :
    exp (motionLog 2 x) = (1 - midPoint x.2) * exp (x.1 * (2 * Real.pi * I)) := by
  show exp (log (1 - midPoint x.2) + x.1 * (2 * Real.pi * I)) = _
  rw [exp_add, exp_log]
  exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (norm_one_sub_midPoint_mem hx).1)

theorem norm_exp_turn (r : ℝ) : ‖exp (r * (2 * Real.pi * I))‖ = 1 := by
  rw [norm_exp]
  simp

theorem re_motionLog_neg {x : ℝ × ℂ} (hx : x ∈ motionDomain) (j : Fin 3) :
    (motionLog j x).re < 0 := by
  rw [← Real.exp_lt_one_iff, ← norm_exp]
  fin_cases j
  · rw [norm_exp, Real.exp_lt_one_iff]
    exact hx.2
  · exact (congrArg norm (exp_motionLog_one x)).trans_lt (by
      rw [norm_mul, norm_exp_turn, mul_one]
      linarith [(norm_midPoint_mem hx.1).2])
  · exact (congrArg norm (exp_motionLog_two hx.1)).trans_lt (by
      rw [norm_mul, norm_exp_turn, mul_one]
      linarith [(norm_one_sub_midPoint_mem hx.1).2])

theorem isRootPoint_planeMotion (k j : Fin 3) {x : ℝ × ℂ} (hx : x ∈ motionDomain) :
    IsRootPoint (planeMotion k j x) :=
  ((isRootPoint_rootPoint (re_motionLog_neg hx j)).endSymmetry _).endSymmetry k

/-- The two turns begin where the first motion ends. -/
theorem planeMotion_start (k : Fin 3) {j : Fin 3} (hj : j ≠ 0) {w : ℂ} (hw : ‖w‖ < 20) :
    planeMotion k j (0, w) = planeMotion k 0 (1, w) := by
  refine congrArg (endSymmetry k) ?_
  have h0 : motionLog 0 (1, w) = w / 200 - log 2 := by
    show (1 - ((1 : ℝ) : ℂ)) * (w - log 4) + ((1 : ℝ) : ℂ) * (w / 200 - log 2) = _
    push_cast
    ring
  have h3 : exp (w / 200 - log 2) = midPoint w := by
    rw [exp_sub, exp_log two_ne_zero]
    rfl
  fin_cases j
  · exact absurd rfl hj
  · refine congrArg rootPoint (Eq.trans ?_ h0.symm)
    show w / 200 - log 2 + ((0 : ℝ) : ℂ) * (2 * Real.pi * I) = _
    push_cast
    ring
  · have h1 : motionLog 2 (0, w) = log (1 - midPoint w) := by
      show log (1 - midPoint w) + ((0 : ℝ) : ℂ) * (2 * Real.pi * I) = _
      push_cast
      ring
    have h2 : exp (log (1 - midPoint w)) = 1 - midPoint w := exp_log
      (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (norm_one_sub_midPoint_mem hw).1))
    have h4 : log (midPoint w) = w / 200 - log 2 := by
      have h5 : |(w / 200 - log 2).im| < 1 := by
        have h6 : (log 2).im = 0 := by
          rw [log_im]
          exact arg_ofReal_of_nonneg (x := 2) zero_le_two
        rw [sub_im, h6, sub_zero]
        refine (abs_im_le_norm _).trans_lt ?_
        rw [norm_div]
        norm_num
        linarith
      rw [← h3, log_exp]
      · linarith [(abs_lt.1 h5).1, Real.pi_gt_three]
      · linarith [(abs_lt.1 h5).2, Real.pi_gt_three]
    show endSymmetry 1 (rootPoint (motionLog 2 (0, w))) = rootPoint (motionLog 0 (1, w))
    rw [h0, h1]
    refine Prod.ext ?_ (funext fun i => ?_)
    · show 1 - exp (log (1 - midPoint w)) = exp (w / 200 - log 2)
      rw [h2, h3, sub_sub_cancel]
    · fin_cases i
      · show exp (log (1 - exp (log (1 - midPoint w))) / 2) = exp ((w / 200 - log 2) / 2)
        rw [h2, sub_sub_cancel, h4]
      · show exp (log (1 - midPoint w) / 2) = exp (log (1 - exp (w / 200 - log 2)) / 2)
        rw [h3]

/-- The changes of the signs of the roots by the two turns. -/
def turnSigns (k j : Fin 3) : Fin 2 → ℤˣ := symmetrySigns k (![1, ![-1, 1], ![1, -1]] j)

/-- The two turns end where they begin, with other signs of the roots. -/
theorem planeMotion_end (k : Fin 3) {j : Fin 3} (hj : j ≠ 0) (w : ℂ) :
    planeMotion k j (1, w) = changeSigns (turnSigns k j) (planeMotion k j (0, w)) := by
  have h : ∀ l : ℂ, l + ((1 : ℝ) : ℂ) * (2 * Real.pi * I) =
      l + ((0 : ℝ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I := fun l => by
    push_cast
    ring
  fin_cases j
  · exact absurd rfl hj
  · refine (congrArg (endSymmetry k) ?_).trans (endSymmetry_changeSigns k _ _)
    exact (congrArg rootPoint (h _)).trans (rootPoint_add _)
  · refine (congrArg (endSymmetry k) ?_).trans (endSymmetry_changeSigns k _ _)
    exact (congrArg (fun l => endSymmetry 1 (rootPoint l)) (h _)).trans
      ((congrArg (endSymmetry 1) (rootPoint_add _)).trans (endSymmetry_changeSigns 1 _ _))

theorem pairTwist_turnSigns (k : Fin 3) : pairTwist (turnSigns k 1) * pairTwist (turnSigns k 2) =
    -(pairTwist (turnSigns k 2) * pairTwist (turnSigns k 1)) := by
  have h : ∀ x, unitJ * (unitI * x) = -(unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  fin_cases k <;>
    simp [turnSigns, symmetrySigns, pairTwist, h1, h, mul_assoc, unitJ_mul_unitI, unitJ_mul_self]

/-! ### Derivatives -/

theorem contDiffAt_endSymmetry {p : ℂ × (Fin 2 → ℂ)} (hp : IsRootPoint p) (k : Fin 3) :
    ContDiffAt ℝ ∞ (endSymmetry k) p := by
  have h0 : p.2 0 ≠ 0 := fun h => hp.ne_zero (by rw [← hp.sq_zero, h]; simp)
  have h1 : ∀ i, ContDiffAt ℝ ∞ (fun p : ℂ × (Fin 2 → ℂ) => p.2 i) p := fun i =>
    ((contDiff_apply ℝ ℂ i).comp contDiff_snd).contDiffAt
  fin_cases k
  · exact contDiffAt_id
  · refine (contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [h1 1, h1 0]
  · refine (contDiffAt_fst.inv hp.ne_zero).prodMk (contDiffAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [(h1 0).inv h0, (contDiffAt_const.mul (h1 1)).mul ((h1 0).inv h0)]

theorem contDiffAt_clog {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (h : f x ∈ slitPlane) : ContDiffAt ℝ ∞ (fun x => log (f x)) x :=
  ((contDiffAt_log h).restrict_scalars ℝ).comp x hf

theorem contDiffAt_rootPoint {l : ℂ} (hl : l.re < 0) : ContDiffAt ℝ ∞ rootPoint l := by
  have h1 : ContDiffAt ℝ ∞ (fun l => 1 - exp l) l := contDiffAt_const.sub contDiff_exp.contDiffAt
  refine contDiff_exp.contDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (contDiffAt_id.div_const 2).cexp
  · exact ((contDiffAt_clog h1 (one_sub_mem_slitPlane (norm_exp_lt_one hl))).div_const 2).cexp

theorem contDiffAt_motionLog {x : ℝ × ℂ} (hx : ‖x.2‖ < 20) (j : Fin 3) :
    ContDiffAt ℝ ∞ (motionLog j) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => (x.1 : ℂ)) x :=
    (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => x.2 / 200) x := contDiffAt_snd.div_const 200
  fin_cases j
  · exact ((contDiffAt_const.sub h1).mul (contDiffAt_snd.sub contDiffAt_const)).add
      (h1.mul (h2.sub contDiffAt_const))
  · exact (h2.sub contDiffAt_const).add (h1.mul contDiffAt_const)
  · refine (contDiffAt_clog (contDiffAt_const.sub (h2.cexp.div_const 2)) ?_).add
      (h1.mul contDiffAt_const)
    exact one_sub_mem_slitPlane (((norm_midPoint_mem hx).2).trans_lt (by norm_num))

theorem isOpen_motionDomain : IsOpen motionDomain := by
  have h : Continuous (motionLog 0) := by
    show Continuous fun x : ℝ × ℂ =>
      (1 - (x.1 : ℂ)) * (x.2 - log 4) + x.1 * (x.2 / 200 - log 2)
    fun_prop
  exact (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
    (isOpen_lt (continuous_re.comp h) continuous_const)

/-- The motions are smooth. -/
theorem contDiffAt_planeMotion (k j : Fin 3) {x : ℝ × ℂ} (hx : x ∈ motionDomain) :
    ContDiffAt ℝ ∞ (planeMotion k j) x := by
  have h1 := isRootPoint_rootPoint (re_motionLog_neg hx j)
  exact ContDiffAt.comp (g := endSymmetry k) x (contDiffAt_endSymmetry (h1.endSymmetry _) k)
    (ContDiffAt.comp (g := endSymmetry _) x (contDiffAt_endSymmetry h1 _)
      ((contDiffAt_rootPoint (re_motionLog_neg hx j)).comp x (contDiffAt_motionLog hx.1 j)))

theorem exists_hasDerivAt_endSymmetry {f : ℂ → ℂ × (Fin 2 → ℂ)} {w : ℂ} (hf : (f w).1 ≠ 0)
    (h : ∃ d ≠ 0, HasDerivAt (fun w => (f w).1) d w) (k : Fin 3) :
    ∃ d ≠ 0, HasDerivAt (fun w => (endSymmetry k (f w)).1) d w := by
  obtain ⟨d, hd, h⟩ := h
  fin_cases k
  · exact ⟨d, hd, h⟩
  · exact ⟨-d, neg_ne_zero.2 hd, h.const_sub 1⟩
  · exact ⟨_, div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero 2 hf), h.fun_inv hf⟩

/-- The moved points are coordinates of the plane at all times. -/
theorem exists_hasDerivAt_planeMotion (k j : Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hx : (r, w) ∈ motionDomain) :
    ∃ d ≠ 0, HasDerivAt (fun w => (planeMotion k j (r, w)).1) d w := by
  have h1 := isRootPoint_rootPoint (re_motionLog_neg hx j)
  have h2 : HasDerivAt (fun w : ℂ => w / 200) (1 / 200) w := (hasDerivAt_id w).div_const 200
  have h3 : ∃ d ≠ 0, HasDerivAt (fun w => motionLog j (r, w)) d w := by
    fin_cases j
    · have h4 : HasDerivAt (fun w : ℂ => (1 - (r : ℂ)) * (w - log 4) + r * (w / 200 - log 2))
          ((1 - r) * 1 + r * (1 / 200)) w :=
        (((hasDerivAt_id w).sub_const _).const_mul _).add ((h2.sub_const _).const_mul _)
      refine ⟨_, fun h => ?_, h4⟩
      have h4 := congrArg re h
      norm_num at h4
      linarith [hr.1, hr.2]
    · exact ⟨1 / 200, by norm_num, (h2.sub_const (log 2)).add_const (r * (2 * Real.pi * I))⟩
    · have h5 : 1 - midPoint w ∈ slitPlane :=
        one_sub_mem_slitPlane (((norm_midPoint_mem hx.1).2).trans_lt (by norm_num))
      have h6 : HasDerivAt midPoint (exp (w / 200) * (1 / 200) / 2) w := h2.cexp.div_const 2
      refine ⟨_, div_ne_zero (neg_ne_zero.2 ?_) (slitPlane_ne_zero h5),
        ((h6.const_sub 1).clog h5).add_const (r * (2 * Real.pi * I))⟩
      exact div_ne_zero (mul_ne_zero (exp_ne_zero _) (by norm_num)) two_ne_zero
  obtain ⟨d, hd, h3⟩ := h3
  exact exists_hasDerivAt_endSymmetry (f := fun w => endSymmetry _ (rootPoint (motionLog j (r, w))))
    (h1.endSymmetry _).ne_zero (exists_hasDerivAt_endSymmetry
      (f := fun w => rootPoint (motionLog j (r, w))) h1.ne_zero
      ⟨_, mul_ne_zero (exp_ne_zero _) hd, h3.cexp⟩ _) k

/-! ### The place of the motions -/

theorem re_motionLog_zero (r : ℝ) (w : ℂ) : (motionLog 0 (r, w)).re =
    (1 - r) * (w.re - Real.log 4) + r * (w.re / 200 - Real.log 2) := by
  have h1 : motionLog 0 (r, w) =
      ((1 - r : ℝ) : ℂ) * (w - log 4) + (r : ℂ) * (w / 200 - log 2) := by
    rw [ofReal_sub, ofReal_one]
    rfl
  have h2 : (w / 200).re = w.re / 200 := by
    simp
  rw [h1, add_re, re_ofReal_mul, re_ofReal_mul, sub_re, sub_re, log_re, log_re, h2]
  norm_num

theorem mem_motionDomain {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 20)
    (hw0 : w.re ≤ 0) : (r, w) ∈ motionDomain := by
  refine ⟨hw, ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [re_motionLog_zero]
  rcases hr.1.eq_or_lt with rfl | h
  · linarith
  · have h5 := mul_neg_of_pos_of_neg h (show w.re / 200 - Real.log 2 < 0 by linarith)
    have h6 := mul_nonneg (sub_nonneg.2 hr.2) (show 0 ≤ Real.log 4 - w.re by linarith)
    linarith

/-- The beginning of the first motion. -/
theorem planeMotion_zero (k : Fin 3) (w : ℂ) :
    (planeMotion k 0 (0, w)).1 = pantsMap k (exp w / 4) := by
  have h1 : exp (motionLog 0 (0, w)) = exp w / 4 := by
    rw [show motionLog 0 (0, w) = w - log 4 by
      show (1 - ((0 : ℝ) : ℂ)) * (w - log 4) + ((0 : ℝ) : ℂ) * (w / 200 - log 2) = _
      push_cast
      ring, exp_sub, exp_log (by norm_num)]
  exact congrArg (pantsMap k) h1

theorem norm_exp_motionLog_zero_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw0 : w.re ∈ Icc (-(6 * Real.pi)) 0) : ‖exp (motionLog 0 (r, w))‖ ∈
      Icc (Real.exp (-(6 * Real.pi)) / 4) (1 / 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h5 : Real.exp (-(6 * Real.pi)) / 4 = Real.exp (-(6 * Real.pi) - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h6 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [norm_exp, h5, h6, re_motionLog_zero, mem_Icc, Real.exp_le_exp, Real.exp_le_exp, h4]
  constructor
  · nlinarith [hr.1, hr.2, hw0.1, hw0.2, mul_nonneg hr.1 h2.le,
      mul_nonneg hr.1 (neg_nonneg.2 hw0.2)]
  · nlinarith [hr.1, hr.2, hw0.1, hw0.2, mul_nonneg (sub_nonneg.2 hr.2) h2.le,
      mul_nonneg hr.1 (neg_nonneg.2 hw0.2), mul_nonneg (sub_nonneg.2 hr.2) (neg_nonneg.2 hw0.2)]

theorem exp_six_pi_le : Real.exp (-(6 * Real.pi)) / 4 ≤ 1 / 4 := by
  have h : Real.exp (-(6 * Real.pi)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  linarith

/-- The motions before the symmetry of the end. -/
theorem norm_motion_mem (j : Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 20)
    (hw0 : w.re ∈ Icc (-(6 * Real.pi)) 0) {z : ℂ}
    (hz : z = (endSymmetry (![0, 0, 1] j) (rootPoint (motionLog j (r, w)))).1) :
    ‖z‖ ∈ Icc (Real.exp (-(6 * Real.pi)) / 4) (8 / 5) ∧ ‖1 - z‖ ∈ Icc (2 / 5 : ℝ) (8 / 5) := by
  have h0 := exp_six_pi_le
  have h1 : ∀ z : ℂ, ‖z‖ ≤ 3 / 5 → ‖1 - z‖ ∈ Icc (2 / 5 : ℝ) (8 / 5) := fun z hz => by
    have h2 := norm_sub_norm_le 1 z
    have h3 := norm_sub_le 1 z
    rw [norm_one] at h2 h3
    exact ⟨by linarith, by linarith⟩
  fin_cases j
  · have h2 := norm_exp_motionLog_zero_mem hr hw0
    obtain rfl : z = exp (motionLog 0 (r, w)) := hz
    exact ⟨⟨h2.1, h2.2.trans (by norm_num)⟩, h1 _ (h2.2.trans (by norm_num))⟩
  · obtain rfl : z = exp (motionLog 1 (r, w)) := hz
    have h2 := norm_midPoint_mem hw
    rw [← mul_one ‖midPoint w‖, ← norm_exp_turn r, ← norm_mul, ← exp_motionLog_one (r, w)] at h2
    exact ⟨⟨by linarith [h2.1], h2.2.trans (by norm_num)⟩, h1 _ h2.2⟩
  · obtain rfl : z = 1 - exp (motionLog 2 (r, w)) := hz
    have h2 := norm_one_sub_midPoint_mem hw
    rw [← mul_one ‖1 - midPoint w‖, ← norm_exp_turn r, ← norm_mul,
      ← exp_motionLog_two (x := (r, w)) hw] at h2
    have h3 := h1 _ h2.2
    rw [sub_sub_cancel]
    exact ⟨⟨by linarith [h3.1], h3.2⟩, h2.1, h2.2.trans (by norm_num)⟩

/-- The motions do not go far out in any of the three ends. -/
theorem le_norm_planeMotion (k j i : Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ < 20) (hw0 : w.re ∈ Icc (-(6 * Real.pi)) 0) :
    Real.exp (-(6 * Real.pi)) / 4 ≤ ‖(endSymmetry i (planeMotion k j (r, w))).1‖ := by
  have hp := (isRootPoint_rootPoint (re_motionLog_neg (mem_motionDomain hr hw hw0.2) j)).endSymmetry
    (![0, 0, 1] j)
  obtain ⟨h1, h2⟩ := norm_motion_mem j hr hw hw0 rfl
  have h0 := exp_six_pi_le
  rw [planeMotion]
  set p := endSymmetry (![0, 0, 1] j) (rootPoint (motionLog j (r, w)))
  have h3 := norm_pos_iff.2 hp.ne_zero
  have h4 : 1 / 4 ≤ ‖p.1⁻¹‖ := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le h3 (by linarith [h1.2])
  have h5 : 1 / 4 ≤ ‖(1 - p.1)⁻¹‖ := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (by linarith [h2.1]) (by linarith [h2.2])
  have h7 : 1 / 4 ≤ ‖1 - p.1‖ := by linarith [h2.1]
  have h6 : 1 / 4 ≤ ‖1 - p.1⁻¹‖ := by
    rw [show 1 - p.1⁻¹ = -((1 - p.1) * p.1⁻¹) by field_simp [hp.ne_zero]; ring, norm_neg, norm_mul,
      norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3]
    linarith [h1.2, h2.1]
  fin_cases k <;> fin_cases i
  · exact h1.1
  · exact h0.trans h7
  · exact h0.trans h4
  · exact h0.trans h7
  · exact h1.1.trans_eq (congrArg norm (sub_sub_cancel 1 p.1).symm)
  · exact h0.trans h5
  · exact h0.trans h4
  · exact h0.trans h6
  · exact h1.1.trans_eq (congrArg norm (inv_inv p.1).symm)

/-- The motions do not leave the part with times at most one. -/
theorem pantsTime_planeMotion_le (k j : Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ < 20) (hw0 : w.re ∈ Icc (-(6 * Real.pi)) 0) :
    pantsTime (planeMotion k j (r, w)).1 ≤ 1 := by
  by_contra h
  obtain ⟨i, x, hx⟩ := exists_pantsMap_eq
    (isRootPoint_planeMotion k j (mem_motionDomain hr hw hw0.2)).mem (one_pos.trans (not_le.1 h))
  have h1 := le_norm_planeMotion k j i hr hw hw0
  rw [show (endSymmetry i (planeMotion k j (r, w))).1 = endPoint _ x from
    (congrArg (pantsMap i) hx.symm).trans (pantsMap_pantsMap i _), norm_endPoint,
    div_le_div_iff_of_pos_right four_pos, Real.exp_le_exp] at h1
  nlinarith [Real.pi_pos]

end FurtherProofs.PropertyP
