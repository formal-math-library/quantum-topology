/-
A planar domain with a cluster of small holes, and the closed 3-manifold which it spins to.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Mathlib.Analysis.Complex.Isometry

/-!
# The disc with a cluster of holes

The page of a planar open book is the unit disc with `n` small round holes in a row about the
point `4 / 5`.  The map `shrink n` takes the slots `0, …, n - 1` to their centres and the discs of
radius `1 / 20` about the slots to the holes.  The function `discFun n` defines this domain; it is
`‖p‖² - 1` away from the cluster, so there the closed 3-manifold to which the domain spins is the
unit sphere of `ℝ⁴`, and it is constant in the cluster away from the holes, so there the manifold is
the product of the page and a circle.

## Main definitions

* `FurtherProofs.KuperbergHennings.shrink n`, `expand n`: the change of coordinates.
* `FurtherProofs.KuperbergHennings.discFun n`: the function of the domain.

## Main results

* `discFun_nonpos_iff`, `discFun_neg_iff`: the domain and its interior.
* `discFun_of_far`, `discFun_of_hole`, `discFun_shrink`: the values away from the cluster, near a
  hole and in the cluster.
* `isDefining_discFun`: the domain is compact with smooth boundary.
-/

open scoped ContDiff Topology
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook Manifold.SpunDomain
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-! ### The change of coordinates -/

/-- The shrinking of the plane which takes the slots to a small cluster about `4 / 5`. -/
def shrink (n : ℕ) (q : ℂ) : ℂ :=
  4 / 5 + (q - (n - 1) / 2) / (20 * (n + 1))

/-- The inverse of `shrink n`. -/
def expand (n : ℕ) (p : ℂ) : ℂ :=
  (n - 1) / 2 + 20 * (n + 1) * (p - 4 / 5)

@[simp] theorem expand_shrink (q : ℂ) : expand n (shrink n q) = q := by
  have h : (20 * (n + 1) : ℂ) ≠ 0 := by norm_cast
  rw [expand, shrink, add_sub_cancel_left, mul_div_cancel₀ _ h, add_sub_cancel]

@[simp] theorem shrink_expand (p : ℂ) : shrink n (expand n p) = p := by
  have h : (20 * (n + 1) : ℂ) ≠ 0 := by norm_cast
  rw [shrink, expand, add_sub_cancel_left, mul_div_cancel_left₀ _ h, add_sub_cancel]

theorem re_shrink (q : ℂ) :
    (shrink n q).re = 4 / 5 + (q.re - (n - 1) / 2) / (20 * (n + 1)) := by
  rw [shrink, show (20 * (n + 1) : ℂ) = ((20 * (n + 1) : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num,
    show ((n : ℂ) - 1) / 2 = (((n - 1) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.add_re,
    Complex.div_ofReal_re, Complex.sub_re]
  simp only [Complex.ofReal_re]

theorem im_shrink (q : ℂ) : (shrink n q).im = q.im / (20 * (n + 1)) := by
  rw [shrink, show (20 * (n + 1) : ℂ) = ((20 * (n + 1) : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num,
    show ((n : ℂ) - 1) / 2 = (((n - 1) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.add_im,
    Complex.div_ofReal_im, Complex.sub_im]
  simp only [Complex.ofReal_im, sub_zero, zero_add]

theorem contDiff_shrink (n : ℕ) : ContDiff ℝ ∞ (shrink n) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_expand (n : ℕ) : ContDiff ℝ ∞ (expand n) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The change of coordinates scales distances. -/
theorem norm_expand_sub (p q : ℂ) : ‖expand n p - expand n q‖ = 20 * (n + 1) * ‖p - q‖ := by
  rw [expand, expand, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, norm_mul]
  congr 1
  rw [← Nat.cast_add_one, ← Nat.cast_ofNat, ← Nat.cast_mul, Complex.norm_natCast]
  push_cast
  ring

/-- The distance from the slot `k` in the two planes. -/
theorem norm_expand_sub_slot (p q : ℂ) : ‖expand n p - q‖ = 20 * (n + 1) * ‖p - shrink n q‖ := by
  rw [← norm_expand_sub, expand_shrink]

/-- The middle of the slots goes to `4 / 5`. -/
theorem norm_expand_sub_middle (p : ℂ) :
    ‖expand n p - (n - 1) / 2‖ = 20 * (n + 1) * ‖p - 4 / 5‖ := by
  have h : expand n (4 / 5) = (n - 1) / 2 := by simp [expand]
  rw [← norm_expand_sub, h]

/-- A slot is near the middle of the slots. -/
theorem norm_slot_sub_middle_le (k : Fin n) : ‖(k.val : ℂ) - (n - 1) / 2‖ ≤ (n - 1) / 2 := by
  have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h₀ : (0 : ℝ) ≤ k.val := by positivity
  rw [show (k.val : ℂ) - (n - 1) / 2 = ((k.val - (n - 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Near a hole one is in the middle of the cluster. -/
theorem norm_sub_le_of_near {p : ℂ} {k : Fin n} (h : ‖expand n p - k.val‖ ≤ 1 / 2) :
    ‖p - 4 / 5‖ ≤ 1 / 40 := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (expand n p) k.val ((n - 1) / 2)
  rw [norm_expand_sub_middle] at h₁
  have h₂ := norm_slot_sub_middle_le k
  have h₃ : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-! ### The function of the domain -/

/-- The bump which makes a hole, as a function of the squared distance from its centre. -/
def holeBump (t : ℝ) : ℝ :=
  smoothTransition (7 - 4 * t) * (2 - t)

theorem holeBump_of_le {t : ℝ} (h : t ≤ 3 / 2) : holeBump t = 2 - t := by
  rw [holeBump, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem holeBump_of_ge {t : ℝ} (h : 7 / 4 ≤ t) : holeBump t = 0 := by
  rw [holeBump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem holeBump_lt_one_iff {t : ℝ} : holeBump t < 1 ↔ 1 < t := by
  rcases le_or_gt t (3 / 2) with h | h
  · rw [holeBump_of_le h]
    constructor <;> intro <;> linarith
  rcases le_or_gt (7 / 4) t with h' | h'
  · rw [holeBump_of_ge h']
    constructor <;> intro <;> linarith
  · refine iff_of_true ?_ (by linarith)
    rw [holeBump]
    nlinarith [smoothTransition.le_one (7 - 4 * t), smoothTransition.nonneg (7 - 4 * t)]

theorem holeBump_le_one_iff {t : ℝ} : holeBump t ≤ 1 ↔ 1 ≤ t := by
  rcases le_or_gt t (3 / 2) with h | h
  · rw [holeBump_of_le h]
    constructor <;> intro <;> linarith
  · exact iff_of_true (holeBump_lt_one_iff.2 (by linarith)).le (by linarith)

/-- The cut-off of the cluster: it is `1` up to the distance `1 / 10` from `4 / 5` and `0` from the
distance `3 / 20` on. -/
def clusterCut (p : ℂ) : ℝ :=
  smoothTransition (80 * (9 / 400 - ‖p - 4 / 5‖ ^ 2))

theorem clusterCut_of_le {p : ℂ} (h : ‖p - 4 / 5‖ ≤ 1 / 10) : clusterCut p = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (p - 4 / 5)])

theorem clusterCut_of_ge {p : ℂ} (h : 3 / 20 ≤ ‖p - 4 / 5‖) : clusterCut p = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

/-- **The function of the disc with a cluster of `n` holes.** -/
def discFun (n : ℕ) (p : ℂ) : ℝ :=
  (1 - clusterCut p) * (‖p‖ ^ 2 - 1) +
    clusterCut p * (9 / 25 * (∑ k : Fin n, holeBump (400 * ‖expand n p - k.val‖ ^ 2) - 1))

/-- The function is smooth. -/
theorem contDiff_discFun (n : ℕ) : ContDiff ℝ ∞ (discFun n) := by
  have h₁ : ContDiff ℝ ∞ clusterCut := smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)))
  have h₂ : ContDiff ℝ ∞ holeBump :=
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (contDiff_const.sub contDiff_id)
  exact ((contDiff_const.sub h₁).mul ((contDiff_norm_sq ℝ).sub contDiff_const)).add
    (h₁.mul (contDiff_const.mul ((ContDiff.sum fun k _ => h₂.comp
      (contDiff_const.mul (((contDiff_expand n).sub contDiff_const).norm_sq ℝ))).sub
      contDiff_const)))

/-- Away from the cluster the function is that of the disc. -/
theorem discFun_of_far {p : ℂ} (h : 3 / 20 ≤ ‖p - 4 / 5‖) : discFun n p = ‖p‖ ^ 2 - 1 := by
  rw [discFun, clusterCut_of_ge h]
  ring

/-- Away from a slot its bump vanishes. -/
theorem holeBump_eq_zero {q : ℂ} {k : ℕ} (h : 1 / 15 ≤ ‖q - k‖) :
    holeBump (400 * ‖q - k‖ ^ 2) = 0 :=
  holeBump_of_ge (by nlinarith)

/-- Near a hole the function depends on the distance from its centre only. -/
theorem discFun_of_near {p : ℂ} {k : Fin n} (h : ‖expand n p - k.val‖ ≤ 1 / 2) :
    discFun n p = 9 / 25 * (holeBump (400 * ‖expand n p - k.val‖ ^ 2) - 1) := by
  rw [discFun, clusterCut_of_le ((norm_sub_le_of_near h).trans (by norm_num)),
    Finset.sum_eq_single k (fun j _ hj => holeBump_eq_zero ?_)
      fun hk => absurd (Finset.mem_univ k) hk]
  · ring
  · have := norm_sub_slot_ge h (j := j.val) fun e => hj (Fin.ext e)
    linarith

/-- Away from the holes the function mixes that of the disc with a constant. -/
theorem discFun_of_forall {p : ℂ} (h : ∀ k : Fin n, 1 / 15 ≤ ‖expand n p - k.val‖) :
    discFun n p = (1 - clusterCut p) * (‖p‖ ^ 2 - 1) - 9 / 25 * clusterCut p := by
  rw [discFun, Finset.sum_eq_zero fun k _ => holeBump_eq_zero (h k)]
  ring

/-- The cluster is inside the disc. -/
theorem norm_lt_one_of_lt {p : ℂ} (h : ‖p - 4 / 5‖ < 3 / 20) : ‖p‖ < 1 := by
  have := norm_le_norm_add_norm_sub' p (4 / 5)
  norm_num at this
  linarith

/-- Far from the cluster there are no holes. -/
theorem one_le_of_far {p : ℂ} (h : 3 / 20 ≤ ‖p - 4 / 5‖) (k : Fin n) :
    1 ≤ ‖expand n p - k.val‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (expand n p) k.val ((n - 1) / 2)
  rw [norm_expand_sub_middle] at h₁
  have h₂ := norm_slot_sub_middle_le k
  have h₃ : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- In the cluster, away from the holes, the function is negative. -/
theorem discFun_neg_of_lt {p : ℂ} (hp : ‖p - 4 / 5‖ < 3 / 20)
    (h : ∀ k : Fin n, 1 / 15 ≤ ‖expand n p - k.val‖) : discFun n p < 0 := by
  rw [discFun_of_forall h]
  have h₁ : ‖p‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg p) (norm_lt_one_of_lt hp) two_ne_zero
  have h₂ : 0 ≤ clusterCut p := smoothTransition.nonneg _
  have h₃ : clusterCut p ≤ 1 := smoothTransition.le_one _
  rcases h₂.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    linarith
  · nlinarith

/-- Near a slot the other slots are far. -/
theorem forall_slot_iff {q : ℂ} {k : Fin n} (hq : ‖q - k.val‖ < 1 / 15) {P : ℝ → Prop}
    (hP : ∀ r, 1 / 15 ≤ r → P r) : (∀ j : Fin n, P ‖q - j.val‖) ↔ P ‖q - k.val‖ := by
  refine ⟨fun h => h k, fun h j => ?_⟩
  rcases eq_or_ne j k with rfl | hj
  · exact h
  · exact hP _ (by linarith [norm_sub_slot_ge hq.le (j := j.val) fun e => hj (Fin.ext e)])

/-- **The domain** is the closed disc less the open holes. -/
theorem discFun_nonpos_iff {p : ℂ} :
    discFun n p ≤ 0 ↔ ‖p‖ ≤ 1 ∧ ∀ k : Fin n, 1 / 20 ≤ ‖expand n p - k.val‖ := by
  rcases le_or_gt (3 / 20) ‖p - 4 / 5‖ with hp | hp
  · rw [discFun_of_far hp, sub_nonpos, sq_le_one_iff₀ (norm_nonneg p)]
    exact (and_iff_left fun k => by linarith [one_le_of_far hp k]).symm
  have h₁ := norm_lt_one_of_lt hp
  by_cases hk : ∃ k : Fin n, ‖expand n p - k.val‖ < 1 / 15
  · obtain ⟨k, hk⟩ := hk
    have h₂ := holeBump_le_one_iff (t := 400 * ‖expand n p - k.val‖ ^ 2)
    rw [discFun_of_near (k := k) (by linarith), and_iff_right h₁.le,
      forall_slot_iff hk (P := fun r => 1 / 20 ≤ r) fun r hr => by linarith]
    constructor <;> intro h
    · exact le_of_not_gt fun h' => by nlinarith [h₂.1 (by linarith), norm_nonneg (expand n p - k)]
    · linarith [h₂.2 (by nlinarith)]
  · push Not at hk
    exact iff_of_true (discFun_neg_of_lt hp hk).le ⟨h₁.le, fun k => by linarith [hk k]⟩

/-- **The interior of the domain** is the open disc less the closed holes. -/
theorem discFun_neg_iff {p : ℂ} :
    discFun n p < 0 ↔ ‖p‖ < 1 ∧ ∀ k : Fin n, 1 / 20 < ‖expand n p - k.val‖ := by
  rcases le_or_gt (3 / 20) ‖p - 4 / 5‖ with hp | hp
  · rw [discFun_of_far hp, sub_neg, sq_lt_one_iff₀ (norm_nonneg p)]
    exact (and_iff_left fun k => by linarith [one_le_of_far hp k]).symm
  have h₁ := norm_lt_one_of_lt hp
  by_cases hk : ∃ k : Fin n, ‖expand n p - k.val‖ < 1 / 15
  · obtain ⟨k, hk⟩ := hk
    have h₂ := holeBump_lt_one_iff (t := 400 * ‖expand n p - k.val‖ ^ 2)
    rw [discFun_of_near (k := k) (by linarith), and_iff_right h₁,
      forall_slot_iff hk (P := fun r => 1 / 20 < r) fun r hr => by linarith]
    constructor <;> intro h
    · exact lt_of_not_ge fun h' => by nlinarith [h₂.1 (by linarith), norm_nonneg (expand n p - k)]
    · linarith [h₂.2 (by nlinarith)]
  · push Not at hk
    exact iff_of_true (discFun_neg_of_lt hp hk) ⟨h₁, fun k => by linarith [hk k]⟩

/-- **In the cluster the function is constant** away from the holes. -/
theorem discFun_shrink {q : ℂ} (hq : ‖q - (n - 1) / 2‖ ≤ 2 * (n + 1))
    (h : ∀ k : Fin n, 1 / 15 ≤ ‖q - k.val‖) : discFun n (shrink n q) = -(9 / 25) := by
  have h₁ := norm_expand_sub_middle (n := n) (shrink n q)
  rw [expand_shrink] at h₁
  rw [discFun_of_forall (by simpa using h), clusterCut_of_le]
  · ring
  · have : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- **Near a hole the function is quadratic.** -/
theorem discFun_of_hole {p : ℂ} {k : Fin n} (h : ‖expand n p - k.val‖ ≤ 3 / 50) :
    discFun n p = 9 / 25 * (1 - (400 * (n + 1) * ‖p - shrink n k.val‖) ^ 2) := by
  rw [discFun_of_near (k := k) (by linarith), holeBump_of_le, norm_expand_sub_slot]
  · ring
  · nlinarith [norm_nonneg (expand n p - k.val)]

/-- The closed box about the slots is in the middle of the cluster. -/
theorem norm_sub_middle_lt {q : ℂ} (h₁ : -1 ≤ q.re) (h₂ : q.re ≤ n - 1 / 2) (h₃ : |q.im| ≤ 1) :
    ‖q - (n - 1) / 2‖ < 2 * (n + 1) := by
  have h₀ : (0 : ℝ) ≤ n := by positivity
  have e : ((n : ℂ) - 1) / 2 = (((n - 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h := Complex.norm_le_abs_re_add_abs_im (q - (n - 1) / 2)
  rw [e, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  have h₄ : |q.re - (n - 1) / 2| ≤ (n + 1) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e]
  linarith

/-! ### The planar domain -/

/-- The complex numbers as the plane of the planar domains. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] Plane :=
  Complex.orthonormalBasisOneI.repr

@[simp] theorem toPlane_apply_zero (p : ℂ) : toPlane p 0 = p.re := by
  simp [toPlane]

@[simp] theorem toPlane_apply_one (p : ℂ) : toPlane p 1 = p.im := by
  simp [toPlane]

/-- A function which is near `p` a multiple of the squared distance from `a ≠ p`, up to a constant,
has no critical point at `p`. -/
theorem fderiv_ne_zero_of_eventuallyEq {f : ℂ → ℝ} {a p : ℂ} {c d : ℝ} (hc : c ≠ 0) (hp : p ≠ a)
    (h : f =ᶠ[𝓝 p] fun x => c * ‖x - a‖ ^ 2 + d) : fderiv ℝ f p ≠ 0 := fun h0 => by
  have h₁ := (((hasFDerivAt_id (𝕜 := ℝ) p).sub_const a).norm_sq.const_mul c).add_const d
  have h₂ := congrArg (fun L : ℂ →L[ℝ] ℝ => L (p - a)) (h.fderiv_eq.symm.trans h0)
  simp only [id_eq] at h₁
  rw [h₁.fderiv] at h₂
  have h₃ : ‖p - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  simp [hc, sub_ne_zero.2 hp, -map_sub] at h₂

/-- The boundary of the domain is regular. -/
theorem fderiv_discFun_ne_zero {p : ℂ} (hp : discFun n p = 0) : fderiv ℝ (discFun n) p ≠ 0 := by
  have h₁ := discFun_nonpos_iff.1 hp.le
  by_cases h₂ : ‖p‖ < 1
  · have h₃ : ∃ k : Fin n, ‖expand n p - k.val‖ ≤ 1 / 20 := by
      by_contra h
      push Not at h
      exact (discFun_neg_iff.2 ⟨h₂, h⟩).ne hp
    obtain ⟨k, hk⟩ := h₃
    have hc : Continuous fun x => ‖expand n x - k.val‖ := by
      simp only [norm_expand_sub_slot]
      fun_prop
    refine fderiv_ne_zero_of_eventuallyEq (a := shrink n k.val)
      (c := -(144 * (20 * (n + 1)) ^ 2)) (d := 9 / 25) ?_ ?_ ?_
    · have : (0 : ℝ) < n + 1 := by positivity
      exact neg_ne_zero.2 (by positivity)
    · rintro rfl
      have := h₁.2 k
      rw [expand_shrink, sub_self, norm_zero] at this
      linarith
    · filter_upwards [hc.continuousAt.eventually_lt_const
        (hk.trans_lt (by norm_num : (1 / 20 : ℝ) < 3 / 50))] with x hx
      rw [discFun_of_hole hx.le]
      ring
  · have h₃ : 3 / 20 < ‖p - 4 / 5‖ := by
      by_contra h
      have := norm_le_norm_add_norm_sub' p (4 / 5)
      norm_num at this
      linarith
    have hc : Continuous fun x : ℂ => ‖x - 4 / 5‖ := by fun_prop
    refine fderiv_ne_zero_of_eventuallyEq (a := 0) (c := 1) (d := -1) one_ne_zero ?_ ?_
    · rintro rfl
      simp at h₂
    · filter_upwards [hc.continuousAt.eventually_const_lt h₃] with x hx
      rw [discFun_of_far hx.le]
      simp [sub_eq_add_neg]

/-- **The function of the disc with a cluster of holes defines a compact planar domain** with smooth
boundary. -/
theorem isDefining_discFun (n : ℕ) : IsDefining fun p => discFun n (toPlane.symm p) where
  contDiff := (contDiff_discFun n).comp toPlane.symm.contDiff
  fderiv_ne_zero p hp h := by
    refine fderiv_discFun_ne_zero hp (ContinuousLinearMap.ext fun v => ?_)
    have h₁ : (fderiv ℝ (discFun n) (toPlane.symm p)).comp
        (toPlane.symm.toContinuousLinearEquiv : Plane →L[ℝ] ℂ) = 0 :=
      (toPlane.symm.toContinuousLinearEquiv.comp_right_fderiv (f := discFun n)).symm.trans h
    simpa using congrArg (fun L : Plane →L[ℝ] ℝ => L (toPlane v)) h₁
  isCompact := by
    refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      (isClosed_le ((contDiff_discFun n).comp toPlane.symm.contDiff).continuous continuous_const)
      fun p hp => ?_
    simpa using (discFun_nonpos_iff.1 hp).1

end FurtherProofs.KuperbergHennings

end
