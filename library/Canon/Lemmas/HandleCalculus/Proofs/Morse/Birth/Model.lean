/-
The model of a birth of two critical points in any dimension.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The birth of two critical points in dimension `n + 1`

With signs `s i`, one for each coordinate but the first, and a cut-off `ρ` equal to `1` on a large
ball, the functions `u ^ 3 / 3 + c u + ∑ s i vᵢ ^ 2` with `c = (1 - 2 m) - 2 (1 - m) ρ`,
`0 ≤ m ≤ 1`, rise along one field away from their only critical points `(±1, 0)`. For `m = 0` such
a function is `u ^ 3 / 3 + u + ∑ s i vᵢ ^ 2`, which is regular, changed on a compact set.

## Main definitions

* `BirthModel.height`, `BirthModel.flat`: the family, and the regular function;
* `BirthModel.field`: the field.

## Main results

* `BirthModel.fderiv_height_field_pos`: the field raises each member away from the two points;
* `BirthModel.fderiv_height_point`: the two points are critical, with diagonal second derivative.
-/

noncomputable section

open Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthModel

variable {n : ℕ}

/-- The model space, of dimension `n + 1`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The sum of the squares of the coordinates other than the first. -/
def transSq (p : Space n) : ℝ := ∑ i : Fin n, p i.succ ^ 2

/-- The quadratic form with the signs `s` in the coordinates other than the first. -/
def transForm (s : Fin n → ℝ) (p : Space n) : ℝ := ∑ i : Fin n, s i * p i.succ ^ 2

/-- The cut-off of the birth: `1` in the ball of radius `32`, `0` outside that of radius `46`. -/
def cutoff (p : Space n) : ℝ := smoothTransition (2 - ‖p‖ ^ 2 / 1024)

/-- The linear coefficient of the member `m` of the family. -/
def coeff (m : ℝ) (p : Space n) : ℝ := (1 - 2 * m) - 2 * (1 - m) * cutoff p

/-- The member `m` of the family with the signs `s`. -/
def height (s : Fin n → ℝ) (m : ℝ) (p : Space n) : ℝ :=
  p 0 ^ 3 / 3 + coeff m p * p 0 + transForm s p

/-- The regular function into which the birth is put. -/
def flat (s : Fin n → ℝ) (p : Space n) : ℝ := p 0 ^ 3 / 3 + p 0 + transForm s p

/-- The field along which the family rises. -/
def field (s : Fin n → ℝ) (p : Space n) : Space n :=
  WithLp.toLp 2 (Fin.cons (p 0 ^ 2 - 1) fun i => s i * p i.succ)

/-- The points `(u, 0)`. -/
def axisPoint (n : ℕ) (u : ℝ) : Space n := EuclideanSpace.single 0 u

variable {s : Fin n → ℝ} {m : ℝ} {p : Space n}

@[simp]
theorem field_apply_zero (s : Fin n → ℝ) (p : Space n) : field s p 0 = p 0 ^ 2 - 1 := by
  simp [field]

@[simp]
theorem field_apply_succ (s : Fin n → ℝ) (p : Space n) (i : Fin n) :
    field s p i.succ = s i * p i.succ := by
  simp [field]

@[simp]
theorem axisPoint_apply_zero (u : ℝ) : axisPoint n u 0 = u := by simp [axisPoint]

@[simp]
theorem axisPoint_apply_succ (u : ℝ) (i : Fin n) : axisPoint n u i.succ = 0 := by
  simp [axisPoint]

/-- A point without transverse coordinates is one of the axis. -/
theorem eq_axisPoint (h : ∀ i : Fin n, p i.succ = 0) : p = axisPoint n (p 0) := by
  ext i
  exact Fin.cases (by simp) (fun i => by simp [h]) i

theorem norm_sq_eq (p : Space n) : ‖p‖ ^ 2 = p 0 ^ 2 + transSq p := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, transSq]

theorem transSq_nonneg (p : Space n) : 0 ≤ transSq p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- With signs, the form is bounded by the sum of squares. -/
theorem abs_transForm_le (hs : ∀ i, s i ^ 2 = 1) (p : Space n) :
    |transForm s p| ≤ transSq p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  rcases sq_eq_one_iff.1 (hs i) with h | h <;> simp [h]

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff (n := n)) :=
  smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem contDiff_transForm (s : Fin n → ℝ) : ContDiff ℝ ∞ (transForm s) := by
  unfold transForm; fun_prop

theorem contDiff_height (s : Fin n → ℝ) (m : ℝ) : ContDiff ℝ ∞ (height s m) := by
  have := contDiff_cutoff (n := n)
  have := contDiff_transForm s
  unfold height coeff; fun_prop

theorem contDiff_flat (s : Fin n → ℝ) : ContDiff ℝ ∞ (flat s) := by
  have := contDiff_transForm s
  unfold flat; fun_prop

theorem cutoff_mem_Icc (p : Space n) : cutoff p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem cutoff_eq_one (hp : ‖p‖ ^ 2 ≤ 1024) : cutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero (hp : 2048 ≤ ‖p‖ ^ 2) : cutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Outside the cut-off the first member is the regular function. -/
theorem height_zero_eq_flat (s : Fin n → ℝ) (hp : 2048 ≤ ‖p‖ ^ 2) :
    height s 0 p = flat s p := by
  simp [height, flat, coeff, cutoff_eq_zero hp]

/-- The derivative of the cut-off along the field is bounded by the gain of the field. -/
theorem abs_fderiv_cutoff_field_le (hs : ∀ i, s i ^ 2 = 1) (p : Space n) :
    |p 0 * fderiv ℝ cutoff p (field s p)| ≤
      (p 0 ^ 2 * |p 0 ^ 2 - 1| + |p 0| * transSq p) / 256 := by
  have hN : HasFDerivAt (fun q : Space n => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
  rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
  set D := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hD : |D| ≤ 2 :=
    abs_le.2 ⟨by linarith, Canon.deriv_smoothTransition_le_two _⟩
  have e : inner ℝ p (field s p) = p 0 * (p 0 ^ 2 - 1) + transForm s p := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, transForm]
    rw [mul_comm (p 0) _]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, e]
  have hq : |p 0 * (p 0 ^ 2 - 1) + transForm s p| ≤ |p 0| * |p 0 ^ 2 - 1| + transSq p :=
    (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_transForm_le hs p))
  rw [show p 0 * (D * (-(2 / 1024) * (p 0 * (p 0 ^ 2 - 1) + transForm s p))) =
    -(2 / 1024) * (D * (p 0 * (p 0 * (p 0 ^ 2 - 1) + transForm s p))) by ring,
    abs_mul, abs_mul, abs_mul, show |(-(2 / 1024) : ℝ)| = 2 / 1024 by norm_num]
  calc (2 / 1024 : ℝ) * (|D| * (|p 0| * |p 0 * (p 0 ^ 2 - 1) + transForm s p|))
      ≤ 2 / 1024 * (2 * (|p 0| * (|p 0| * |p 0 ^ 2 - 1| + transSq p))) := by gcongr
    _ = _ := by rw [mul_add, ← mul_assoc |p 0|, ← sq, sq_abs]; ring

/-- Where the cut-off is constant its derivative vanishes. -/
theorem fderiv_cutoff_eq_zero (hp : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2) :
    fderiv ℝ cutoff p = 0 := by
  have hc : Continuous fun q : Space n => ‖q‖ ^ 2 := (continuous_norm).pow 2
  obtain ⟨c, hev⟩ : ∃ c, cutoff =ᶠ[𝓝 p] fun _ => c := by
    rcases hp with hp | hp
    · exact ⟨1, (hc.continuousAt.eventually (eventually_lt_nhds hp)).mono fun q hq =>
        cutoff_eq_one hq.le⟩
    · exact ⟨0, (hc.continuousAt.eventually (eventually_gt_nhds hp)).mono fun q hq =>
        cutoff_eq_zero hq.le⟩
  simp [hev.fderiv_eq]

/-- The derivative of the form with signs. -/
def transFormD (s : Fin n → ℝ) (p : Space n) : Space n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 * s i * p i.succ) • (EuclideanSpace.proj i.succ : Space n →L[ℝ] ℝ)

theorem transFormD_apply (s : Fin n → ℝ) (p v : Space n) :
    transFormD s p v = ∑ i : Fin n, 2 * s i * p i.succ * v i.succ := by
  simp [transFormD]

theorem hasFDerivAt_transForm (s : Fin n → ℝ) (p : Space n) :
    HasFDerivAt (transForm s) (transFormD s p) p := by
  have h := fun i : Fin n =>
    (((EuclideanSpace.proj i.succ : Space n →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2).const_mul (s i)
  refine (HasFDerivAt.fun_sum fun i _ => h i).congr_fderiv ?_
  ext v
  simp [transFormD]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The derivative of a member. -/
theorem hasFDerivAt_height (s : Fin n → ℝ) (m : ℝ) (p : Space n) :
    HasFDerivAt (height s m)
      ((p 0 ^ 2 + coeff m p) • (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ) +
        (-2 * (1 - m) * p 0) • fderiv ℝ cutoff p + transFormD s p) p := by
  have h := (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hc := (contDiff_cutoff.differentiable (by simp) p).hasFDerivAt
  refine (((h.pow 3).mul_const (3 : ℝ)⁻¹).add (((hc.const_mul (2 * (1 - m))).const_sub
    (1 - 2 * m)).mul h) |>.add (hasFDerivAt_transForm s p)).congr_fderiv ?_
    |>.congr_of_eventuallyEq ?_
  · ext q; simp [coeff]; ring
  · exact Filter.Eventually.of_forall fun q => by simp [height, coeff, div_eq_mul_inv]

/-- The field raises every member of the family away from `(±1, 0)`. -/
theorem fderiv_height_field_pos (hs : ∀ i, s i ^ 2 = 1) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ≠ axisPoint n 1) (hp' : p ≠ axisPoint n (-1)) :
    0 < fderiv ℝ (height s m) p (field s p) := by
  obtain ⟨hm0, hm1⟩ := hm
  set a := p 0 ^ 2 - 1 with ha
  have hN : ‖p‖ ^ 2 = p 0 ^ 2 + transSq p := norm_sq_eq p
  have hρ := cutoff_mem_Icc p
  have hc : coeff m p ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> simp only [coeff] <;> nlinarith [hρ.1, hρ.2]
  have e : fderiv ℝ (height s m) p (field s p) = (a + 1 + coeff m p) * a + 2 * transSq p -
      2 * (1 - m) * (p 0 * fderiv ℝ cutoff p (field s p)) := by
    have ht : transFormD s p (field s p) = 2 * transSq p := by
      rw [transFormD_apply, transSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [field_apply_succ]
        linear_combination 2 * p i.succ ^ 2 * hs i
    rw [(hasFDerivAt_height s m p).fderiv]
    simp [a, ht]
    ring
  rw [e]
  set Q := transSq p with hQ
  have hQ0 : 0 ≤ Q := transSq_nonneg p
  have hmain : a ^ 2 ≤ (a + 1 + coeff m p) * a ∨ a < 0 ∧ 2 * a ≤ (a + 1 + coeff m p) * a := by
    rcases le_or_gt 0 a with h | h
    · left; nlinarith [hc.1]
    · right; refine ⟨h, ?_⟩; nlinarith [hc.2, sq_nonneg (p 0)]
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (p 0)]
  by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
  · simp only [fderiv_cutoff_eq_zero hflat, zero_apply, mul_zero, sub_zero]
    rcases hflat with h | h
    · have hc' : coeff m p = -1 := by rw [coeff, cutoff_eq_one h.le]; ring
      rw [hc', show (a + 1 + -1) * a = a * a by ring]
      by_contra! h0
      have haa := mul_self_nonneg a
      have ha0 : a = 0 := mul_self_eq_zero.1 (by linarith)
      have hQ' : Q = 0 := by linarith
      have hax := eq_axisPoint fun i => (pow_eq_zero_iff two_ne_zero).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (p (Fin.succ j))).1
          (hQ'  : ∑ j : Fin n, p j.succ ^ 2 = 0) i (Finset.mem_univ i))
      rcases sq_eq_one_iff.1 (show p 0 ^ 2 = 1 by linarith) with h' | h'
      · exact hp (h' ▸ hax)
      · exact hp' (h' ▸ hax)
    · rcases hmain with hm' | ⟨hm', hm''⟩
      · have hbig : 1 ≤ a ^ 2 + Q := by
          rcases le_or_gt 1 Q with hQ1 | hQ1
          · linarith [sq_nonneg a]
          · linarith [le_self_pow₀ (show (1 : ℝ) ≤ a by linarith) two_ne_zero]
        linarith [sq_nonneg a]
      · linarith
  · push Not at hflat
    have hu : |p 0| ≤ 46 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      linarith
    set J := p 0 * fderiv ℝ cutoff p (field s p)
    have hb : |J| ≤ ((a + 1) * |a| + |p 0| * Q) / 256 := by
      rw [show a + 1 = p 0 ^ 2 by ring]; exact abs_fderiv_cutoff_field_le hs p
    have hJ : (1 - m) * J ≤ |J| := by
      calc (1 - m) * J ≤ (1 - m) * |J| :=
            mul_le_mul_of_nonneg_left (le_abs_self J) (by linarith)
        _ ≤ |J| := mul_le_of_le_one_left (abs_nonneg J) (by linarith)
    have hJQ : |p 0| * Q ≤ 46 * Q := mul_le_mul_of_nonneg_right hu hQ0
    rcases hmain with hm' | ⟨hm', hm''⟩
    · have : (a + 1) * |a| ≤ 2 * a ^ 2 + 1 := by
        nlinarith [sq_abs a, le_abs_self a, abs_nonneg a, sq_nonneg (|a| - 1)]
      have hbig : 1 ≤ a ^ 2 + Q := by
        rcases le_or_gt 1 Q with hQ1 | hQ1
        · linarith [sq_nonneg a]
        · linarith [le_self_pow₀ (show (1 : ℝ) ≤ a by linarith) two_ne_zero]
      nlinarith [sq_nonneg a]
    · have : (a + 1) * |a| ≤ 1 := mul_le_one₀ (by linarith) (abs_nonneg a)
        (by rw [abs_of_neg hm']; linarith)
      linarith

/-- The two points are critical for every member, the Hessian there is diagonal. -/
theorem fderiv_height_point (s : Fin n → ℝ) (m : ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    fderiv ℝ (height s m) (axisPoint n u) = 0 ∧
      ∀ a b : Space n, fderiv ℝ (fderiv ℝ (height s m)) (axisPoint n u) a b =
        2 * u * (a 0 * b 0) + ∑ i : Fin n, 2 * s i * (a i.succ * b i.succ) := by
  have hn : ‖axisPoint n u‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp [transSq, hu]
  let P : Fin (n + 1) → Space n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let D : Space n → Space n →L[ℝ] ℝ := fun q =>
    (q 0 ^ 2 - 1) • P 0 + ∑ i : Fin n, (2 * s i * q i.succ) • P i.succ
  have hev : fderiv ℝ (height s m) =ᶠ[𝓝 (axisPoint n u)] D := by
    filter_upwards [((continuous_norm.pow 2).tendsto (axisPoint n u)).eventually
      (eventually_lt_nhds (show ‖axisPoint n u‖ ^ 2 < 1024 by rw [hn]; norm_num))] with q hq
    rw [(hasFDerivAt_height s m q).fderiv, fderiv_cutoff_eq_zero (.inl hq), coeff,
      cutoff_eq_one hq.le]
    ext v; simp [D, P, transFormD]; left; ring
  refine ⟨?_, fun a b => ?_⟩
  · rw [hev.self_of_nhds]
    ext v; simp [D, P, hu]
  · have h := fun i => (P i).hasFDerivAt (x := axisPoint n u)
    have hD : HasFDerivAt D _ (axisPoint n u) :=
      ((((h 0).pow 2).sub_const 1).smul_const (P 0)).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          ((h (Fin.succ i)).const_mul (2 * s i)).smul_const (P i.succ))
    rw [hev.fderiv_eq, hD.fderiv]
    simp [P]
    ring_nf

end HandleCalculus.BirthModel
