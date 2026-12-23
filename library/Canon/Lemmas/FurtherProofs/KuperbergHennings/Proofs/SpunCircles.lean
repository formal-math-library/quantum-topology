/-
The circles of a Heegaard diagram of the closed 3-manifold of a disc with a cluster of holes.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun

/-!
# Circles over the slits of a page

The vertical line through the centre of a hole of the page meets the page in two segments from the
hole to the outer circle, the slits above and below the hole.  In the closed 3-manifold of the page
the points over a slit at which the last coordinate vanishes form a circle, which bounds a disc on
either side of this surface.

## Main definitions

* `FurtherProofs.KuperbergHennings.holeCentre n k`, `holeRadius n`: the holes.
* `FurtherProofs.KuperbergHennings.slitHeight n k`, `slitRadius n k`: the height of the points of
  a slit and the radius of the circle over them, in a parameter between `-1` and `1`.
* `FurtherProofs.KuperbergHennings.pageSlit σ k`, `slitCircle σ k`: the slit and the circle, above
  the hole `k` for `σ = 1` and below it for `σ = -1`.

## Main results

* `FurtherProofs.KuperbergHennings.mem_range_slitCircle_iff`: the points of the circle.
* `FurtherProofs.KuperbergHennings.exists_disc_slitCircle`: the discs.
-/

open Filter Set Topology Manifold.SpunDomain
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The page is symmetric about the real line. -/
theorem discFun_star (p : ℂ) : discFun n (conj p) = discFun n p := by
  have h₁ : expand n (conj p) = conj (expand n p) := by simp [expand, map_ofNat]
  have h₂ : ‖conj p - 4 / 5‖ = ‖p - 4 / 5‖ := by
    rw [← Complex.norm_conj]
    simp [map_ofNat]
  have h₃ (k : Fin n) : ‖expand n (conj p) - k.val‖ = ‖expand n p - k.val‖ := by
    rw [h₁, ← Complex.norm_conj]
    simp
  simp only [discFun, clusterCut, h₂, h₃, Complex.norm_conj]

/-- The centre of the hole `k`. -/
def holeCentre (n : ℕ) (k : Fin n) : ℝ :=
  (shrink n k.val).re

theorem shrink_slot (k : Fin n) : shrink n k.val = holeCentre n k :=
  Complex.ext rfl (by simp [im_shrink])

theorem abs_holeCentre_sub_le (k : Fin n) : |holeCentre n k - 4 / 5| ≤ 1 / 40 := by
  have h := norm_sub_le_of_near (p := shrink n k.val) (k := k) (by simp)
  rwa [shrink_slot, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Complex.norm_real] at h

/-- The radius of the holes. -/
def holeRadius (n : ℕ) : ℝ :=
  1 / (400 * (n + 1))

theorem holeRadius_pos (n : ℕ) : 0 < holeRadius n := by
  unfold holeRadius
  positivity

theorem holeRadius_le (n : ℕ) : holeRadius n ≤ 1 / 400 := by
  unfold holeRadius
  gcongr
  have : (0 : ℝ) ≤ n := by positivity
  linarith

/-- The height of the point of the outer circle above the centre of the hole `k`. -/
def slitEnd (n : ℕ) (k : Fin n) : ℝ :=
  √(1 - holeCentre n k ^ 2)

theorem slitEnd_sq (k : Fin n) : slitEnd n k ^ 2 = 1 - holeCentre n k ^ 2 := by
  have h := abs_le.1 (abs_holeCentre_sub_le k)
  exact Real.sq_sqrt (by nlinarith)

theorem half_lt_slitEnd (k : Fin n) : 1 / 2 < slitEnd n k := by
  have h := abs_le.1 (abs_holeCentre_sub_le k)
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

/-- The vertical line through the slot `k` goes to that through the hole. -/
theorem shrink_line (k : Fin n) (y : ℝ) :
    shrink n ⟨k.val, y⟩ = ⟨holeCentre n k, y / (20 * (n + 1))⟩ :=
  Complex.ext (by simp [re_shrink, holeCentre]) (im_shrink _)

theorem expand_line (k : Fin n) (y : ℝ) :
    expand n ⟨holeCentre n k, y⟩ = ⟨k.val, 20 * (n + 1) * y⟩ := by
  have h : (20 * (n + 1) : ℝ) ≠ 0 := by positivity
  rw [← expand_shrink (n := n) ⟨k.val, _⟩, shrink_line, mul_div_cancel_left₀ _ h]

/-- The distance from the slot `k` on the line. -/
theorem norm_expand_line (k : Fin n) (y : ℝ) :
    ‖expand n ⟨holeCentre n k, y⟩ - k.val‖ = 20 * (n + 1) * |y| := by
  rw [expand_line, show (⟨k.val, 20 * (n + 1) * y⟩ - k.val : ℂ) =
    ((20 * (n + 1) * y : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 20 * (n + 1))]

/-- The other slots are far from the line. -/
theorem one_le_norm_expand_line {j k : Fin n} (h : j ≠ k) (y : ℝ) :
    1 ≤ ‖expand n ⟨holeCentre n k, y⟩ - j.val‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [expand_line, Complex.sub_re, Complex.natCast_re, le_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    exact Or.inl (by linarith)
  · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    exact Or.inr (by linarith)

/-- Where the line meets the page. -/
theorem discFun_line_nonpos_iff {k : Fin n} {y : ℝ} :
    discFun n ⟨holeCentre n k, y⟩ ≤ 0 ↔ holeRadius n ≤ |y| ∧ |y| ≤ slitEnd n k := by
  have h₀ : (0 : ℝ) < n + 1 := by positivity
  rw [discFun_nonpos_iff, and_comm,
    ← abs_of_pos (by linarith [half_lt_slitEnd k] : 0 < slitEnd n k), ← sq_le_sq, slitEnd_sq,
    ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, holeRadius,
    div_le_iff₀ (by positivity)]
  refine and_congr ⟨fun h => ?_, fun h j => ?_⟩ (by constructor <;> intro <;> linarith)
  · linarith [(norm_expand_line k y).symm.trans_ge (h k)]
  · rcases eq_or_ne j k with rfl | hj
    · rw [norm_expand_line]
      linarith
    · linarith [one_le_norm_expand_line hj y]

/-- Where the line meets the interior of the page. -/
theorem discFun_line_neg_iff {k : Fin n} {y : ℝ} :
    discFun n ⟨holeCentre n k, y⟩ < 0 ↔ holeRadius n < |y| ∧ |y| < slitEnd n k := by
  have h₀ : (0 : ℝ) < n + 1 := by positivity
  rw [discFun_neg_iff, and_comm, ← abs_of_pos (by linarith [half_lt_slitEnd k] : 0 < slitEnd n k),
    ← sq_lt_sq, slitEnd_sq, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mk, holeRadius, div_lt_iff₀ (by positivity)]
  refine and_congr ⟨fun h => ?_, fun h j => ?_⟩ (by constructor <;> intro <;> linarith)
  · linarith [(norm_expand_line k y).symm.trans_gt (h k)]
  · rcases eq_or_ne j k with rfl | hj
    · rw [norm_expand_line]
      linarith
    · linarith [one_le_norm_expand_line hj y]

/-- The slit above the hole `k` is the segment from the outer circle, at `-1`, to the hole, at `1`.
This is the height of the point at `t`. -/
def slitHeight (n : ℕ) (k : Fin n) (t : ℝ) : ℝ :=
  (holeRadius n + slitEnd n k) / 2 - (slitEnd n k - holeRadius n) / 2 * t

/-- Near its zeros on the line above the hole `k` the function of the page is quadratic. -/
theorem eventually_discFun_line {k : Fin n} {y : ℝ} (hy : 0 < y)
    (h : discFun n ⟨holeCentre n k, y⟩ = 0) : ∃ a b : ℝ, a ≠ 0 ∧
      ∀ᶠ x in 𝓝 y, discFun n ⟨holeCentre n k, x⟩ = a * x ^ 2 + b := by
  have h₀ : (0 : ℝ) < n + 1 := by positivity
  have h₁ := discFun_line_nonpos_iff.1 h.le
  have h₂ := mt discFun_line_neg_iff.2 h.not_lt
  rw [abs_of_pos hy] at h₁ h₂
  by_cases hy' : y < slitEnd n k
  · have h₃ : y = holeRadius n := le_antisymm (not_lt.1 fun h => h₂ ⟨h, hy'⟩) h₁.1
    refine ⟨-(9 / 25 * (400 * (n + 1)) ^ 2), 9 / 25, neg_ne_zero.2 (by positivity), ?_⟩
    filter_upwards [(continuous_abs.tendsto y).eventually_lt_const
      (show |y| < 3 / (1000 * (n + 1)) by
        rw [abs_of_pos hy, h₃, holeRadius, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith)] with x hx
    rw [lt_div_iff₀ (by positivity)] at hx
    have h₄ := norm_expand_line k x
    rw [discFun_of_hole (k := k) (by linarith)]
    rw [norm_expand_sub_slot] at h₄
    rw [mul_left_cancel₀ (by positivity) h₄, mul_pow, sq_abs]
    ring
  · refine ⟨1, holeCentre n k ^ 2 - 1, one_ne_zero, ?_⟩
    filter_upwards [eventually_gt_nhds (show 3 / 20 < y by linarith [half_lt_slitEnd k])] with x hx
    rw [discFun_of_far, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    · ring
    · refine hx.le.trans ((le_abs_self x).trans ((le_of_eq ?_).trans (Complex.abs_im_le_norm _)))
      simp

theorem contDiff_discFun_line (k : Fin n) :
    ContDiff ℝ ∞ fun y => discFun n ⟨holeCentre n k, y⟩ :=
  (contDiff_discFun n).comp
    (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))

theorem contDiff_slitHeight (k : Fin n) : ContDiff ℝ ∞ (slitHeight n k) :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

theorem hasDerivAt_slitHeight (k : Fin n) (t : ℝ) :
    HasDerivAt (slitHeight n k) (-((slitEnd n k - holeRadius n) / 2)) t :=
  (((hasDerivAt_id t).const_mul _).const_sub _).congr_deriv (by ring)

theorem slitEnd_lt_one (k : Fin n) : slitEnd n k < 1 := by
  have h := abs_le.1 (abs_holeCentre_sub_le k)
  refine (sq_lt_one_iff₀ (Real.sqrt_nonneg _)).1 ?_
  rw [← slitEnd, slitEnd_sq]
  nlinarith

theorem slitHeight_eq (k : Fin n) (t : ℝ) : slitHeight n k t =
    holeRadius n + (slitEnd n k - holeRadius n) / 2 * (1 - t) := by
  rw [slitHeight]
  ring

theorem slitHeight_eq' (k : Fin n) (t : ℝ) : slitHeight n k t =
    slitEnd n k - (slitEnd n k - holeRadius n) / 2 * (1 + t) := by
  rw [slitHeight]
  ring

/-- The slit is above the centre of the hole. -/
theorem slitHeight_pos (k : Fin n) {t : ℝ} (ht : t ≤ 1) : 0 < slitHeight n k t := by
  rw [slitHeight_eq]
  have h := half_lt_slitEnd k
  have h' := holeRadius_le n
  have := mul_nonneg (by linarith : 0 ≤ (slitEnd n k - holeRadius n) / 2) (sub_nonneg.2 ht)
  linarith [holeRadius_pos n]

/-- The interior of the slit is where the parameter is between `-1` and `1`. -/
theorem discFun_slit_neg_iff {k : Fin n} {t : ℝ} (ht : -holeRadius n < slitHeight n k t) :
    discFun n ⟨holeCentre n k, slitHeight n k t⟩ < 0 ↔ t ^ 2 - 1 < 0 := by
  have h₁ : 0 < (slitEnd n k - holeRadius n) / 2 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  rw [discFun_line_neg_iff, sub_neg, sq_lt_one_iff_abs_lt_one, abs_lt, abs_lt, lt_abs]
  constructor
  · rintro ⟨h₂ | h₂, -, h₃⟩
    · rw [slitHeight_eq, lt_add_iff_pos_right, mul_pos_iff_of_pos_left h₁] at h₂
      rw [slitHeight_eq', sub_lt_self_iff, mul_pos_iff_of_pos_left h₁] at h₃
      constructor <;> linarith
    · linarith
  · rintro ⟨h₂, h₃⟩
    have h₄ : holeRadius n < slitHeight n k t := by
      rw [slitHeight_eq, lt_add_iff_pos_right, mul_pos_iff_of_pos_left h₁]
      linarith
    have h₅ : slitHeight n k t < slitEnd n k := by
      rw [slitHeight_eq', sub_lt_self_iff, mul_pos_iff_of_pos_left h₁]
      linarith
    exact ⟨Or.inl h₄, by linarith [holeRadius_pos n], h₅⟩

/-- The slit is where the parameter is at least `-1` and at most `1`. -/
theorem discFun_slit_nonpos_iff {k : Fin n} {t : ℝ} (ht : -holeRadius n < slitHeight n k t) :
    discFun n ⟨holeCentre n k, slitHeight n k t⟩ ≤ 0 ↔ t ^ 2 - 1 ≤ 0 := by
  have h₁ : 0 < (slitEnd n k - holeRadius n) / 2 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  rw [discFun_line_nonpos_iff, sub_nonpos, sq_le_one_iff_abs_le_one, abs_le, abs_le, le_abs]
  constructor
  · rintro ⟨h₂ | h₂, -, h₃⟩
    · rw [slitHeight_eq, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h₁] at h₂
      rw [slitHeight_eq', sub_le_self_iff, mul_nonneg_iff_of_pos_left h₁] at h₃
      constructor <;> linarith
    · linarith
  · rintro ⟨h₂, h₃⟩
    have h₄ : holeRadius n ≤ slitHeight n k t := by
      rw [slitHeight_eq, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h₁]
      linarith
    have h₅ : slitHeight n k t ≤ slitEnd n k := by
      rw [slitHeight_eq', sub_le_self_iff, mul_nonneg_iff_of_pos_left h₁]
      linarith
    exact ⟨Or.inl h₄, by linarith [holeRadius_pos n], h₅⟩

/-- The ends of the slit are regular. -/
theorem fderiv_discFun_slit_ne_zero {k : Fin n} {t : ℝ} (ht : -holeRadius n < slitHeight n k t)
    (h : discFun n ⟨holeCentre n k, slitHeight n k t⟩ = 0) :
    fderiv ℝ (fun t => discFun n ⟨holeCentre n k, slitHeight n k t⟩) t ≠ 0 := by
  have h₁ : 0 < (slitEnd n k - holeRadius n) / 2 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  have h₂ : 0 < slitHeight n k t := by
    rcases le_abs.1 (discFun_line_nonpos_iff.1 h.le).1 with h | h <;> linarith [holeRadius_pos n]
  obtain ⟨a, b, ha, hab⟩ := eventually_discFun_line h₂ h
  have h₃ := hasDerivAt_slitHeight k t
  have h₄ := (((h₃.pow 2).const_mul a).add_const b).congr_of_eventuallyEq
    (h₃.continuousAt.eventually hab)
  intro h₅
  have h₆ := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h₄.hasFDerivAt.fderiv.symm.trans h₅)
  simp [ha, h₂.ne', h₁.ne'] at h₆

/-- The radius of the circle over the slit. -/
theorem exists_slitRadius (k : Fin n) : ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ t, 0 < R t) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1,
      discFun n ⟨holeCentre n k, slitHeight n k t⟩ = R t ^ 2 * (t ^ 2 - 1) := by
  have h₁ := holeRadius_pos n
  have h₂ := slitEnd_lt_one k
  have h₃ : 0 < (slitEnd n k - holeRadius n) / 2 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  have hzero : ∀ t, -holeRadius n < slitHeight n k t → (t ^ 2 - 1 = 0 ↔
      discFun n ⟨holeCentre n k, slitHeight n k t⟩ = 0) := fun t ht => by
    have h := discFun_slit_neg_iff ht
    have h' := discFun_slit_nonpos_iff ht
    constructor <;> intro e
    · exact (h'.2 e.le).antisymm (not_lt.1 fun h'' => (h.1 h'').ne e)
    · exact (h'.1 e.le).antisymm (not_lt.1 fun h'' => (h.2 h'').ne e)
  have hreg (t : ℝ) (ht : t ^ 2 - 1 = 0) : fderiv ℝ (fun t : ℝ => t ^ 2 - 1) t ≠ 0 := fun h => by
    have h₄ := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (((hasDerivAt_pow 2 t).sub_const 1).hasFDerivAt.fderiv.symm.trans h)
    have h₅ : t = 0 := by simpa using h₄
    simp [h₅] at ht
  obtain ⟨u, hu, hpos, heq⟩ := DefiningQuotient.exists_contDiffOn_pos_mul
    (f := fun t : ℝ => t ^ 2 - 1) (g := fun t => discFun n ⟨holeCentre n k, slitHeight n k t⟩)
    (U := {t | -holeRadius n < slitHeight n k t})
    (isOpen_lt continuous_const (contDiff_slitHeight k).continuous)
    (by fun_prop) ((contDiff_discFun_line k).comp (contDiff_slitHeight k)).contDiffOn
    (fun t _ => hreg t) (fun t => fderiv_discFun_slit_ne_zero)
    (fun t ht => (discFun_slit_neg_iff ht).symm) hzero
  let b : ContDiffBump (0 : ℝ) := ⟨1, 1 + 2 * holeRadius n, one_pos, by linarith⟩
  have hb : ∀ t, -holeRadius n < slitHeight n k (b t * t) := fun t => by
    have h₄ : b t * t < 1 + 2 * holeRadius n := by
      rcases lt_or_ge (dist t 0) (1 + 2 * holeRadius n) with h | h
      · rw [dist_zero_right, Real.norm_eq_abs] at h
        nlinarith [b.nonneg (x := t), b.le_one (x := t), le_abs_self t, abs_nonneg t]
      · rw [b.zero_of_le_dist h]
        linarith
    rw [slitHeight_eq]
    nlinarith
  refine ⟨fun t => √(u (b t * t)), ?_, fun t => Real.sqrt_pos.2 (hpos _ (hb t)), fun t ht => ?_⟩
  · refine ContDiff.sqrt (contDiffOn_univ.1 (hu.comp (b.contDiff.mul contDiff_id).contDiffOn
      fun t _ => hb t)) fun t => (hpos _ (hb t)).ne'
  · have h₄ := hb t
    simp only [b.one_of_mem_closedBall (show t ∈ Metric.closedBall 0 1 by
      simpa [Real.closedBall_eq_Icc] using ht), one_mul] at h₄ ⊢
    rw [Real.sq_sqrt (hpos t h₄).le]
    exact heq t h₄

/-- The radius of the circle over the slit, at the parameter `t`. -/
def slitRadius (n : ℕ) (k : Fin n) : ℝ → ℝ :=
  (exists_slitRadius k).choose

theorem contDiff_slitRadius (k : Fin n) : ContDiff ℝ ∞ (slitRadius n k) :=
  (exists_slitRadius k).choose_spec.1

theorem slitRadius_pos (k : Fin n) (t : ℝ) : 0 < slitRadius n k t :=
  (exists_slitRadius k).choose_spec.2.1 t

theorem discFun_slit (k : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    discFun n ⟨holeCentre n k, slitHeight n k t⟩ = slitRadius n k t ^ 2 * (t ^ 2 - 1) :=
  (exists_slitRadius k).choose_spec.2.2 t ht

/-! ### The discs and the circles -/

theorem toPlane_symm_apply (x y : ℝ) : toPlane.symm !₂[x, y] = ⟨x, y⟩ :=
  toPlane.symm_apply_eq.2 (by ext i; fin_cases i <;> simp)

theorem discFun_units_mul (σ : ℤˣ) (x y : ℝ) : discFun n ⟨x, (σ : ℤ) * y⟩ = discFun n ⟨x, y⟩ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · rw [← discFun_star]
    congr 1
    apply Complex.ext <;> simp

/-- The coordinates of the disc over the slit above, for `σ = 1`, or below, for `σ = -1`, the hole
`k`, on the side `τ`. -/
def slitVal (k : Fin n) (σ : ℤˣ) (τ : ℝ) (z : ℂ) : Ambient :=
  (!₂[holeCentre n k, (σ : ℤ) * slitHeight n k z.re],
    slitRadius n k z.re • !₂[-(σ : ℤ) * z.im, τ * √(1 - ‖z‖ ^ 2)])

theorem spinFun_slitVal (k : Fin n) (σ : ℤˣ) {τ : ℝ} (hτ : τ ^ 2 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    spinFun (fun p => discFun n (toPlane.symm p)) (slitVal k σ τ z) = 0 := by
  have h₂ : ((σ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h₃ : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h₄ : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  rw [spinFun, slitVal, toPlane_symm_apply, discFun_units_mul,
    discFun_slit k (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)), norm_smul, mul_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, neg_sq, h₂, hτ, Real.sq_sqrt (sub_nonneg.2 h₄)]
  rw [h₃]
  ring

/-- The parameters are determined by the point. -/
theorem slitVal_injective {k : Fin n} {σ : ℤˣ} {τ : ℝ} : Function.Injective (slitVal k σ τ) := by
  intro z w h
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  have h₁ : (σ : ℤ) * slitHeight n k z.re = (σ : ℤ) * slitHeight n k w.re :=
    congrArg (fun q : Ambient => q.1 1) h
  have h₂ : slitRadius n k z.re * (-(σ : ℤ) * z.im) = slitRadius n k w.re * (-(σ : ℤ) * w.im) :=
    congrArg (fun q : Ambient => q.2 0) h
  have h₃ : (slitEnd n k - holeRadius n) / 2 ≠ 0 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  have h₄ : z.re = w.re := mul_left_cancel₀ h₃ (sub_right_injective (mul_left_cancel₀ hσ h₁))
  rw [h₄] at h₂
  exact Complex.ext h₄ (mul_left_cancel₀ (neg_ne_zero.2 hσ)
    (mul_left_cancel₀ (slitRadius_pos k _).ne' h₂))

theorem continuous_slitVal (k : Fin n) (σ : ℤˣ) (τ : ℝ) : Continuous (slitVal k σ τ) := by
  have h₁ := (contDiff_slitHeight k).continuous
  have h₂ := (contDiff_slitRadius k).continuous
  unfold slitVal
  fun_prop

/-- The disc over the slit above, for `σ = 1`, or below, for `σ = -1`, the hole `k`, on the side
`τ`. -/
def slitDisc (k : Fin n) (σ : ℤˣ) (τ : ℝ) (hτ : τ ^ 2 = 1) (z : Metric.closedBall (0 : ℂ) 1) :
    (isDefining_discFun n).Carrier :=
  (isDefining_discFun n).point _ (spinFun_slitVal k σ hτ (mem_closedBall_zero_iff.1 z.2))

/-- **The circle over the slit** above, for `σ = 1`, or below, for `σ = -1`, the hole `k`. -/
def slitCircle (σ : ℤˣ) (k : Fin n) (z : Circle) : (isDefining_discFun n).Carrier :=
  (isDefining_discFun n).point _ (spinFun_slitVal k σ (one_pow 2) z.norm_coe.le)

/-- The coordinates of the circle. -/
theorem val_slitCircle (σ : ℤˣ) (k : Fin n) (z : Circle) :
    (isDefining_discFun n).val (slitCircle σ k z) =
      (!₂[holeCentre n k, (σ : ℤ) * slitHeight n k (z : ℂ).re],
        !₂[-(σ : ℤ) * (z : ℂ).im * slitRadius n k (z : ℂ).re, 0]) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [slitCircle, slitVal, mul_comm, z.norm_coe]

theorem isEmbedding_slitDisc (k : Fin n) (σ : ℤˣ) {τ : ℝ} (hτ : τ ^ 2 = 1) :
    IsEmbedding (slitDisc k σ τ hτ) := by
  have h : IsEmbedding fun z : Metric.closedBall (0 : ℂ) 1 => slitVal k σ τ z :=
    (((continuous_slitVal k σ τ).comp continuous_subtype_val).isClosedEmbedding
      (slitVal_injective.comp Subtype.val_injective)).isEmbedding
  exact (isDefining_discFun n).isEmbedding_val.of_comp_iff.1 h

theorem isEmbedding_slitCircle (σ : ℤˣ) (k : Fin n) : IsEmbedding (slitCircle σ k) := by
  have h : Continuous fun z : Circle => slitVal k σ 1 z :=
    (continuous_slitVal k σ 1).comp continuous_subtype_val
  exact (isDefining_discFun n).isEmbedding_val.of_comp_iff.1
    (h.isClosedEmbedding (slitVal_injective.comp Circle.coe_injective)).isEmbedding

/-- The slit above, for `σ = 1`, or below, for `σ = -1`, the hole `k`. -/
def pageSlit (σ : ℤˣ) (k : Fin n) : Set Plane :=
  {p | p 0 = holeCentre n k ∧ 0 < (σ : ℤ) * p 1 ∧ discFun n (toPlane.symm p) ≤ 0}

/-- The function of the page on the line of the slit. -/
theorem discFun_of_apply_eq (σ : ℤˣ) {k : Fin n} {p : Plane} (hp : p 0 = holeCentre n k) :
    discFun n (toPlane.symm p) = discFun n ⟨holeCentre n k, (σ : ℤ) * p 1⟩ := by
  rw [discFun_units_mul, ← hp]
  congr 1
  exact toPlane.symm_apply_eq.2 (by ext i; fin_cases i <;> simp)

theorem mem_pageSlit_iff {σ : ℤˣ} {k : Fin n} {p : Plane} : p ∈ pageSlit σ k ↔
    p 0 = holeCentre n k ∧ holeRadius n ≤ (σ : ℤ) * p 1 ∧ (σ : ℤ) * p 1 ≤ slitEnd n k := by
  refine and_congr_right fun h => ?_
  rw [discFun_of_apply_eq σ h, discFun_line_nonpos_iff]
  constructor
  · rintro ⟨h₂, h₃⟩
    rwa [abs_of_pos h₂] at h₃
  · intro h₂
    have h₃ := (holeRadius_pos n).trans_le h₂.1
    exact ⟨h₃, by rwa [abs_of_pos h₃]⟩

/-- The points of the slit have a parameter between `-1` and `1`. -/
theorem exists_slitHeight_eq {σ : ℤˣ} {k : Fin n} {p : Plane} (hp : p ∈ pageSlit σ k) :
    ∃ t ∈ Icc (-1 : ℝ) 1, (σ : ℤ) * p 1 = slitHeight n k t := by
  have h₀ : 0 < (slitEnd n k - holeRadius n) / 2 := by
    linarith [half_lt_slitEnd k, holeRadius_le n]
  have h₁ := (mem_pageSlit_iff.1 hp).2
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - ((σ : ℤ) * p 1 - holeRadius n) /
      ((slitEnd n k - holeRadius n) / 2) := ⟨_, rfl⟩
  have h₂ : slitHeight n k t = (σ : ℤ) * p 1 := by
    rw [slitHeight_eq, ht, sub_sub_cancel, mul_div_cancel₀ _ h₀.ne', add_sub_cancel]
  rw [← h₂, slitHeight_eq, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h₀, ← slitHeight_eq,
    slitHeight_eq', sub_le_self_iff, mul_nonneg_iff_of_pos_left h₀] at h₁
  exact ⟨t, ⟨by linarith, by linarith⟩, h₂.symm⟩

/-- The disc consists of the points over the slit on one side of the surface. -/
theorem range_slitDisc (k : Fin n) (σ : ℤˣ) {τ : ℝ} (hτ : τ ^ 2 = 1) :
    range (slitDisc k σ τ hτ) = {y | ((isDefining_discFun n).val y).1 ∈ pageSlit σ k ∧
      0 ≤ τ * ((isDefining_discFun n).val y).2 1} := by
  have hσ : ((σ : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  ext y
  have h₀ := (isDefining_discFun n).spinFun_val y
  constructor
  · rintro ⟨z, rfl⟩
    have h₁ := slitRadius_pos k (z : ℂ).re
    refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
    · change 0 < ((σ : ℤ) : ℝ) * ((σ : ℤ) * slitHeight n k (z : ℂ).re)
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact slitHeight_pos k (abs_le.1 ((Complex.abs_re_le_norm z).trans
        (mem_closedBall_zero_iff.1 z.2))).2
    · rw [spinFun] at h₀
      nlinarith [norm_nonneg ((isDefining_discFun n).val (slitDisc k σ τ hτ z)).2]
    · change 0 ≤ τ * (slitRadius n k (z : ℂ).re * (τ * √(1 - ‖(z : ℂ)‖ ^ 2)))
      rw [mul_left_comm, ← mul_assoc τ, ← pow_two, hτ]
      positivity
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, ht, e⟩ := exists_slitHeight_eq h₁
    have h₃ := slitRadius_pos k t
    set x := (isDefining_discFun n).val y with hx
    rw [spinFun, discFun_of_apply_eq σ h₁.1, e, discFun_slit k ht, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h₀
    have h₄ : 1 - ‖(⟨t, -((σ : ℤ) * (x.2 0 / slitRadius n k t))⟩ : ℂ)‖ ^ 2 =
        (τ * x.2 1 / slitRadius n k t) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, neg_mul_neg, ← pow_two, ← pow_two,
        mul_pow, hσ, one_mul, div_pow, div_pow, mul_pow, hτ, one_mul]
      field_simp
      linarith
    refine ⟨⟨_, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1
      (sub_nonneg.1 (h₄ ▸ sq_nonneg _)))⟩, (isDefining_discFun n).val_injective ?_⟩
    change slitVal k σ τ ⟨t, -((σ : ℤ) * (x.2 0 / slitRadius n k t))⟩ = x
    rw [slitVal, h₄, Real.sqrt_sq (by positivity), ← e]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
    · exact h₁.1.symm
    · change (σ : ℤ) * ((σ : ℤ) * x.1 1) = x.1 1
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
    · change slitRadius n k t * (-((σ : ℤ) : ℝ) * -((σ : ℤ) * (x.2 0 / slitRadius n k t))) = x.2 0
      rw [neg_mul_neg, ← mul_assoc ((σ : ℤ) : ℝ), ← pow_two, hσ, one_mul, mul_div_cancel₀ _ h₃.ne']
    · change slitRadius n k t * (τ * (τ * x.2 1 / slitRadius n k t)) = x.2 1
      rw [mul_div_assoc', ← mul_assoc, ← pow_two, hτ, one_mul, mul_div_cancel₀ _ h₃.ne']

/-- **The circle over a slit bounds a disc** on either side of the surface: the points over the slit
on this side. -/
theorem exists_disc_slitCircle (σ : ℤˣ) (k : Fin n) {τ : ℝ} (hτ : τ ^ 2 = 1) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → (isDefining_discFun n).Carrier, IsEmbedding F ∧
      range F = {y | ((isDefining_discFun n).val y).1 ∈ pageSlit σ k ∧
        0 ≤ τ * ((isDefining_discFun n).val y).2 1} ∧
      (∀ z, ((isDefining_discFun n).val (F z)).2 1 = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = slitCircle σ k u := by
  refine ⟨slitDisc k σ τ hτ, isEmbedding_slitDisc k σ hτ, range_slitDisc k σ hτ, fun z => ?_,
    fun z u hz => (isDefining_discFun n).val_injective ?_⟩
  · have h₁ : τ ≠ 0 := by
      rintro rfl
      norm_num at hτ
    have h₂ : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    change slitRadius n k (z : ℂ).re * (τ * √(1 - ‖(z : ℂ)‖ ^ 2)) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (slitRadius_pos k _).ne', mul_eq_zero, or_iff_right h₁,
      Real.sqrt_eq_zero (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h₂)), sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · change slitVal k σ τ z = slitVal k σ 1 u
    simp [slitVal, hz, u.norm_coe]

/-- The circle consists of the points of the surface over the slit. -/
theorem mem_range_slitCircle_iff {σ : ℤˣ} {k : Fin n} {y : (isDefining_discFun n).Carrier}
    (hy : ((isDefining_discFun n).val y).2 1 = 0) : y ∈ range (slitCircle σ k) ↔
      ((isDefining_discFun n).val y).1 0 = holeCentre n k ∧
        0 < (σ : ℤ) * ((isDefining_discFun n).val y).1 1 := by
  obtain ⟨F, -, h₁, h₂, h₃⟩ := exists_disc_slitCircle σ k (one_pow 2 : (1 : ℝ) ^ 2 = 1)
  have h₄ : discFun n (toPlane.symm ((isDefining_discFun n).val y).1) ≤ 0 := by
    have := (isDefining_discFun n).spinFun_val y
    rw [spinFun] at this
    nlinarith [norm_nonneg ((isDefining_discFun n).val y).2]
  have h₅ : y ∈ range F ↔ ((isDefining_discFun n).val y).1 0 = holeCentre n k ∧
      0 < (σ : ℤ) * ((isDefining_discFun n).val y).1 1 := by
    rw [h₁, mem_ofPred_eq, hy, mul_zero, and_iff_left le_rfl, pageSlit, mem_ofPred_eq, ← and_assoc,
      and_iff_left h₄]
  refine Iff.trans ⟨?_, ?_⟩ h₅
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, h₃ _ u rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((h₂ z).1 hy)⟩, (h₃ z _ rfl).symm⟩

end FurtherProofs.KuperbergHennings
