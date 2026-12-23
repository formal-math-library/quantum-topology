/-
The first homology of the fibre of the trefoil.
-/
import Canon.Lemmas.Knot.TrefoilFibre.Surface
import Canon.Lemmas.SingularHomology.SheetGrid
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The first homology of the fibre of the trefoil

At a point of the surface `z²` and `w³` are not both outside the slit plane, as their sum is real
and not negative.  Where `z²` lies in the slit plane, `z` is near one of the two square roots of
unity, and where `w³` does, `w` is near one of the three cube roots.  This covers the surface by two
families of pairwise disjoint open sets, the *sheets*.  The points of a sheet, and of the
intersection of two sheets, can be moved to one point by moving `z²` and `w³` on segments and
bringing the vector back to the unit sphere by a weighted dilation `(s³ z, s² w)`.  So the sheets
and their intersections are contractible, and the first homology of the surface has rank at most
`(2 - 1) (3 - 1)`.

## Main results

* `TrefoilFibre.pathConnectedSpace_fibre`: the surface is path connected.
* `TrefoilFibre.finite_homology_and_card_le`: its first homology with coefficients in `ZMod 2` has
  at most four elements.
-/

open Set Function

noncomputable section

namespace TrefoilFibre

/-! ### Weighted dilations -/

/-- The weighted dilations. -/
def dilate (s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := ((s ^ 3 : ℝ) * p.1, (s ^ 2 : ℝ) * p.2)

theorem poly_dilate (s : ℝ) (p : ℂ × ℂ) : poly (dilate s p) = (s ^ 6 : ℝ) * poly p := by
  simp only [poly, dilate]
  push_cast
  ring

/-- The squared length of a dilated vector. -/
def dilateSq (s : ℝ) (p : ℂ × ℂ) : ℝ := s ^ 6 * ‖p.1‖ ^ 2 + s ^ 4 * ‖p.2‖ ^ 2

theorem norm_dilate (s : ℝ) (p : ℂ × ℂ) :
    ‖(dilate s p).1‖ ^ 2 + ‖(dilate s p).2‖ ^ 2 = dilateSq s p := by
  simp only [dilate, dilateSq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem dilateSq_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {p : ℂ × ℂ} (hp : p ≠ 0) :
    dilateSq s p < dilateSq t p := by
  have h6 : s ^ 6 < t ^ 6 := pow_lt_pow_left₀ hst hs (by norm_num)
  have h4 : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ hst hs (by norm_num)
  by_cases h : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h h2)
    have := norm_pos_iff.2 h2
    simp only [dilateSq, h, norm_zero]
    nlinarith [pow_pos this 2]
  · have := norm_pos_iff.2 h
    simp only [dilateSq]
    nlinarith [pow_pos this 2, sq_nonneg ‖p.2‖]

theorem exists_dilateSq_eq_one {p : ℂ × ℂ} (hp : p ≠ 0) : ∃ s : ℝ, 0 < s ∧ dilateSq s p = 1 := by
  have hc : Continuous fun s => dilateSq s p := by
    unfold dilateSq
    fun_prop
  have h0 : dilateSq 0 p = 0 := by simp [dilateSq]
  obtain ⟨t, ht, h1⟩ : ∃ t : ℝ, 0 ≤ t ∧ 1 ≤ dilateSq t p := by
    have h := dilateSq_lt le_rfl one_pos hp
    rw [h0] at h
    set t := 1 + (dilateSq 1 p)⁻¹
    have ht : 1 ≤ t := le_add_of_nonneg_right (inv_pos.2 h).le
    have h1 : t * dilateSq 1 p = dilateSq 1 p + 1 := by
      rw [add_mul, one_mul, inv_mul_cancel₀ h.ne']
    have h6 := le_self_pow₀ ht (n := 6) (by norm_num)
    have h4 := le_self_pow₀ ht (n := 4) (by norm_num)
    refine ⟨t, zero_le_one.trans ht, ?_⟩
    simp only [dilateSq, one_pow, one_mul] at h1 h ⊢
    nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖p.1‖),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖p.2‖)]
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by rw [h0]; exact zero_le_one, h1⟩)
  refine ⟨s, hs.1.lt_of_ne fun h => ?_, hs1⟩
  rw [← h] at hs1
  exact zero_ne_one (h0.symm.trans hs1)

/-- The dilation that brings a vector to the unit sphere. -/
def scale (p : {p : ℂ × ℂ // p ≠ 0}) : ℝ := (exists_dilateSq_eq_one p.2).choose

theorem scale_pos (p : {p : ℂ × ℂ // p ≠ 0}) : 0 < scale p :=
  (exists_dilateSq_eq_one p.2).choose_spec.1

theorem dilateSq_scale (p : {p : ℂ × ℂ // p ≠ 0}) : dilateSq (scale p) p = 1 :=
  (exists_dilateSq_eq_one p.2).choose_spec.2

theorem lt_scale_iff (p : {p : ℂ × ℂ // p ≠ 0}) {s : ℝ} (hs : 0 ≤ s) :
    s < scale p ↔ dilateSq s p < 1 := by
  refine ⟨fun h => (dilateSq_lt hs h p.2).trans_eq (dilateSq_scale p), fun h => ?_⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact ((dilateSq_lt (scale_pos p).le h1 p.2).trans h).ne (dilateSq_scale p)
  · exact h.ne (h1 ▸ dilateSq_scale p)

theorem scale_lt_iff (p : {p : ℂ × ℂ // p ≠ 0}) {s : ℝ} (hs : 0 ≤ s) :
    scale p < s ↔ 1 < dilateSq s p := by
  refine ⟨fun h => (dilateSq_scale p).symm.trans_lt (dilateSq_lt (scale_pos p).le h p.2),
    fun h => ?_⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact (h.trans (dilateSq_lt hs h1 p.2)).ne' (dilateSq_scale p)
  · exact h.ne' (h1 ▸ dilateSq_scale p)

theorem scale_eq_one (p : {p : ℂ × ℂ // p ≠ 0}) (hp : ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 = 1) :
    scale p = 1 := by
  have h : dilateSq 1 p = 1 := by simpa [dilateSq] using hp
  exact le_antisymm (not_lt.1 fun h1 => ((lt_scale_iff p zero_le_one).1 h1).ne h)
    (not_lt.1 fun h1 => ((scale_lt_iff p zero_le_one).1 h1).ne' h)

theorem continuous_scale : Continuous scale := by
  have hc : ∀ s : ℝ, Continuous fun p : {p : ℂ × ℂ // p ≠ 0} => dilateSq s p := fun s => by
    unfold dilateSq
    fun_prop
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨lowerSemicontinuous_iff_isOpen_preimage.2 fun s => ?_,
      upperSemicontinuous_iff_isOpen_preimage.2 fun s => ?_⟩
  · rcases lt_or_ge s 0 with hs | hs
    · rw [show scale ⁻¹' Ioi s = univ from
        eq_univ_of_forall fun p => hs.trans (scale_pos p)]
      exact isOpen_univ
    · rw [show scale ⁻¹' Ioi s = {p : {p : ℂ × ℂ // p ≠ 0} | dilateSq s p < 1} from
        Set.ext fun p => lt_scale_iff p hs]
      exact isOpen_lt (hc s) continuous_const
  · rcases lt_or_ge s 0 with hs | hs
    · rw [show scale ⁻¹' Iio s = ∅ from
        eq_empty_of_forall_notMem fun p hp => (hs.trans (scale_pos p)).not_gt hp]
      exact isOpen_empty
    · rw [show scale ⁻¹' Iio s = {p : {p : ℂ × ℂ // p ≠ 0} | 1 < dilateSq s p} from
        Set.ext fun p => scale_lt_iff p hs]
      exact isOpen_lt continuous_const (hc s)

/-! ### Roots -/

/-- The principal `n`-th root. -/
def nthRoot (n : ℕ) (v : ℂ) : ℂ := Complex.exp (Complex.log v / n)

/-- The open sector of the principal `n`-th roots. -/
def sector (n : ℕ) : Set ℂ := {v | v ∈ Complex.slitPlane ∧ |Complex.arg v| < Real.pi / n}

theorem abs_arg_lt_pi {v : ℂ} (hv : v ∈ Complex.slitPlane) : |Complex.arg v| < Real.pi :=
  lt_of_le_of_ne (Complex.abs_arg_le_pi v) fun h => by
    rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
    · exact Complex.slitPlane_arg_ne_pi hv h1
    · exact (Complex.neg_pi_lt_arg v).ne' h1

theorem nthRoot_pow {n : ℕ} (hn : n ≠ 0) {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    nthRoot n v ^ n = v := by
  rw [nthRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn),
    Complex.exp_log (Complex.slitPlane_ne_zero hv)]

theorem nthRoot_mem {n : ℕ} (hn : n ≠ 0) {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    nthRoot n v ∈ sector n := by
  have hn' : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h := abs_arg_lt_pi hv
  have him : (Complex.log v / n).im = Complex.arg v / n := by
    rw [Complex.div_natCast_im, Complex.log_im]
  have hlt : |Complex.arg v / n| < Real.pi / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_lt_div_of_pos_right h hn'
  have hle : Real.pi / n ≤ Real.pi := div_le_self Real.pi_pos.le hn1
  have harg : Complex.arg (nthRoot n v) = Complex.arg v / n := by
    rw [← him, ← Complex.log_im (nthRoot n v), nthRoot, Complex.log_exp]
    · rw [him]
      exact (neg_le_neg hle).trans_lt (abs_lt.1 hlt).1
    · rw [him]
      exact (abs_lt.1 hlt).2.le.trans hle
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h1 => ?_, Complex.exp_ne_zero _⟩, harg ▸ hlt⟩
  rw [← harg, h1, abs_of_pos Real.pi_pos] at hlt
  exact hlt.not_ge hle

theorem nthRoot_pow_self {n : ℕ} (hn : n ≠ 0) {v : ℂ} (hv : v ∈ sector n) :
    v ^ n ∈ Complex.slitPlane ∧ nthRoot n (v ^ n) = v := by
  have hn' : (0 : ℝ) < n := by positivity
  have h0 := Complex.slitPlane_ne_zero hv.1
  have him : ((n : ℂ) * Complex.log v).im = n * Complex.arg v := by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.log_im]
  have hlt : |(n : ℝ) * Complex.arg v| < Real.pi := by
    rw [abs_mul, Nat.abs_cast, mul_comm]
    exact (lt_div_iff₀ hn').1 hv.2
  have hlog : Complex.log (v ^ n) = n * Complex.log v := by
    conv_lhs => rw [← Complex.exp_log h0, ← Complex.exp_nat_mul]
    exact Complex.log_exp (by rw [him]; exact (abs_lt.1 hlt).1)
      (by rw [him]; exact (abs_lt.1 hlt).2.le)
  constructor
  · refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, pow_ne_zero n h0⟩
    rw [← Complex.log_im, hlog, him]
    exact ((abs_lt.1 hlt).2).ne
  · rw [nthRoot, hlog, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn), Complex.exp_log h0]

theorem continuousOn_nthRoot (n : ℕ) : ContinuousOn (nthRoot n) Complex.slitPlane := fun _ hv =>
  ((continuousAt_clog hv).div_const _).cexp.continuousWithinAt

theorem isOpen_sector (n : ℕ) : IsOpen (sector n) :=
  (Complex.continuousOn_arg.abs).isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Iio

theorem one_mem_sector {n : ℕ} (hn : n ≠ 0) : (1 : ℂ) ∈ sector n :=
  ⟨Complex.one_mem_slitPlane, by
    rw [Complex.arg_one, abs_zero]
    have : (0 : ℝ) < n := by positivity
    positivity⟩

theorem nthRoot_one (n : ℕ) : nthRoot n 1 = 1 := by
  rw [nthRoot, Complex.log_one, zero_div, Complex.exp_zero]

theorem mul_mem_sector {n : ℕ} {v : ℂ} {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * v ∈ sector n ↔ v ∈ sector n := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  simp only [sector, mem_ofPred_eq, Complex.mem_slitPlane_iff_arg, Complex.arg_real_mul v hr,
    mul_ne_zero_iff, hr', ne_eq, not_false_eq_true, true_and]

theorem add_mem_slitPlane {v : ℂ} (hv : v ∈ Complex.slitPlane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : (a : ℂ) * v + b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hv ⊢
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.add_im,
    Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  rcases ha.lt_or_eq with h | h
  · rcases hv with hv | hv
    · exact Or.inl (by positivity)
    · exact Or.inr (mul_ne_zero h.ne' hv)
  · exact Or.inl (by rw [← h] at hab ⊢; linarith)

/-! ### Sheets -/

/-- The point of the surface on the orbit of a vector under the dilations. -/
def toFibre (p : ℂ × ℂ) (h0 : p ≠ 0) (hp : (poly p).im = 0 ∧ 0 ≤ (poly p).re) : fibre :=
  ⟨dilate (scale ⟨p, h0⟩) p, (norm_dilate _ _).trans (dilateSq_scale _), by
    rw [poly_dilate, Complex.im_ofReal_mul, hp.1, mul_zero], by
    rw [poly_dilate, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) hp.2⟩

/-- A part `A` of the surface is contractible if its points can be moved to one vector `q` of `ℂ²`
through vectors with dilations in `A`, such that the value of `z² + w³` moves to `1` on a
segment. -/
theorem contractibleSpace_of_path {A : Set fibre} (Γ : unitInterval × A → ℂ × ℂ)
    (hΓ : Continuous Γ) (h0 : ∀ a, Γ a ≠ 0) (s : unitInterval → ℝ) (hs : ∀ t, 0 ≤ s t ∧ 0 ≤ 1 - s t)
    (hpoly : ∀ a, poly (Γ a) = s a.1 * poly a.2.1 + (1 - s a.1 : ℝ))
    (hmem : ∀ a hp, toFibre (Γ a) (h0 a) hp ∈ A) (hzero : ∀ x : A, Γ (0, x) = x) (q : ℂ × ℂ)
    (hone : ∀ x : A, Γ (1, x) = q) (hq0 : q ≠ 0) (hq : poly q = 1)
    (hqA : ∀ hp, toFibre q hq0 hp ∈ A) : ContractibleSpace A := by
  have hp : ∀ a, (poly (Γ a)).im = 0 ∧ 0 ≤ (poly (Γ a)).re := fun a => by
    rw [hpoly, Complex.add_im, Complex.add_re, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
      Complex.ofReal_im, Complex.ofReal_re, a.2.1.2.2.1]
    exact ⟨by ring, add_nonneg (mul_nonneg (hs a.1).1 a.2.1.2.2.2) (hs a.1).2⟩
  have hqp : (poly q).im = 0 ∧ 0 ≤ (poly q).re := by simp [hq]
  have : Nonempty A := ⟨⟨_, hqA hqp⟩⟩
  let r : unitInterval × A → ℝ := fun a => scale ⟨Γ a, h0 a⟩
  have hr : Continuous r := continuous_scale.comp (hΓ.subtype_mk _)
  let g : unitInterval × A → A := fun a => ⟨toFibre (Γ a) (h0 a) (hp a), hmem a (hp a)⟩
  have hg : Continuous g := by
    have h : Continuous fun a => dilate (r a) (Γ a) := by
      unfold dilate
      fun_prop
    exact (h.subtype_mk _).subtype_mk _
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, hqA hqp⟩, ⟨⟨⟨g, hg⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · have h1 : r (0, x) = 1 := scale_eq_one _ (by
      show ‖(Γ (0, x)).1‖ ^ 2 + ‖(Γ (0, x)).2‖ ^ 2 = 1
      rw [hzero]
      exact x.1.2.1)
    refine Subtype.ext (Subtype.ext ?_)
    show dilate (r (0, x)) (Γ (0, x)) = x
    rw [h1, hzero]
    simp [dilate]
  · refine Subtype.ext (Subtype.ext ?_)
    show dilate (scale ⟨Γ (1, x), h0 _⟩) (Γ (1, x)) = dilate (scale ⟨q, hq0⟩) q
    rw [show (⟨Γ (1, x), h0 _⟩ : {p : ℂ × ℂ // p ≠ 0}) = ⟨q, hq0⟩ from Subtype.ext (hone x), hone]

/-- The part of the surface where the first coordinate is near the direction `d`. -/
def sheetFst (d : ℂ) : Set fibre := {x | d⁻¹ * x.1.1 ∈ sector 2}

/-- The part of the surface where the second coordinate is near the direction `c`. -/
def sheetSnd (c : ℂ) : Set fibre := {x | c⁻¹ * x.1.2 ∈ sector 3}

theorem toFibre_mem_sheetFst {p : ℂ × ℂ} (h0 : p ≠ 0)
    (hp : (poly p).im = 0 ∧ 0 ≤ (poly p).re) {d v : ℂ} (hd : d ≠ 0) (h : p.1 = d * v)
    (hv : v ∈ sector 2) : toFibre p h0 hp ∈ sheetFst d := by
  have h1 : d⁻¹ * (toFibre p h0 hp).1.1 = (scale ⟨p, h0⟩ ^ 3 : ℝ) * v := by
    show d⁻¹ * ((scale ⟨p, h0⟩ ^ 3 : ℝ) * p.1) = _
    rw [h]
    field_simp
  show d⁻¹ * _ ∈ sector 2
  rwa [h1, mul_mem_sector (pow_pos (scale_pos _) 3)]

theorem toFibre_mem_sheetSnd {p : ℂ × ℂ} (h0 : p ≠ 0)
    (hp : (poly p).im = 0 ∧ 0 ≤ (poly p).re) {c v : ℂ} (hc : c ≠ 0) (h : p.2 = c * v)
    (hv : v ∈ sector 3) : toFibre p h0 hp ∈ sheetSnd c := by
  have h1 : c⁻¹ * (toFibre p h0 hp).1.2 = (scale ⟨p, h0⟩ ^ 2 : ℝ) * v := by
    show c⁻¹ * ((scale ⟨p, h0⟩ ^ 2 : ℝ) * p.2) = _
    rw [h]
    field_simp
  show c⁻¹ * _ ∈ sector 3
  rwa [h1, mul_mem_sector (pow_pos (scale_pos _) 2)]

theorem one_sub_pow_mem (n : ℕ) (t : unitInterval) :
    0 ≤ (1 - t : ℝ) ^ n ∧ 0 ≤ 1 - (1 - t : ℝ) ^ n :=
  have ht := sub_nonneg.2 t.2.2
  ⟨pow_nonneg ht n, sub_nonneg.2 (pow_le_one₀ ht (sub_le_self _ t.2.1))⟩

theorem contractibleSpace_sheetFst {d : ℂ} (hd : d ^ 2 = 1) : ContractibleSpace (sheetFst d) := by
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd
  let s : unitInterval → ℝ := fun t => (1 - t) ^ 3
  let u : unitInterval × sheetFst d → ℂ := fun a =>
    s a.1 * (d⁻¹ * a.2.1.1.1) ^ 2 + (1 - s a.1 : ℝ)
  have hu : ∀ a, u a ∈ Complex.slitPlane := fun a =>
    add_mem_slitPlane (nthRoot_pow_self two_ne_zero a.2.2).1 (one_sub_pow_mem 3 a.1).1
      (one_sub_pow_mem 3 a.1).2 (by norm_num)
  have hr := (continuousOn_nthRoot 2).comp_continuous (f := u) (by fun_prop) hu
  refine contractibleSpace_of_path
    (fun a => (d * nthRoot 2 (u a), (1 - a.1 : ℝ) * a.2.1.1.2))
    ((continuous_const.mul hr).prodMk (by fun_prop))
    (fun a h => mul_ne_zero hd0 (Complex.exp_ne_zero _) (congrArg Prod.fst h)) s
    (one_sub_pow_mem 3) (fun a => ?_)
    (fun a hp => toFibre_mem_sheetFst _ hp hd0 rfl (nthRoot_mem two_ne_zero (hu a)))
    (fun x => ?_) (d, 0) (fun x => ?_) (fun h => hd0 (congrArg Prod.fst h)) (by simp [poly, hd])
    (fun hp => toFibre_mem_sheetFst _ hp hd0 (mul_one d).symm (one_mem_sector two_ne_zero))
  · simp only [poly, mul_pow, nthRoot_pow two_ne_zero (hu a)]
    simp only [u, s, mul_pow, inv_pow, hd]
    push_cast
    ring
  · have h2 : u (0, x) = (d⁻¹ * x.1.1.1) ^ 2 := by simp [u, s]
    simp only [h2, (nthRoot_pow_self two_ne_zero x.2).2, mul_inv_cancel_left₀ hd0]
    simp
  · have h2 : u (1, x) = 1 := by simp [u, s]
    simp only [h2, nthRoot_one]
    simp

theorem contractibleSpace_sheetSnd {c : ℂ} (hc : c ^ 3 = 1) : ContractibleSpace (sheetSnd c) := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let s : unitInterval → ℝ := fun t => (1 - t) ^ 2
  let u : unitInterval × sheetSnd c → ℂ := fun a =>
    s a.1 * (c⁻¹ * a.2.1.1.2) ^ 3 + (1 - s a.1 : ℝ)
  have hu : ∀ a, u a ∈ Complex.slitPlane := fun a =>
    add_mem_slitPlane (nthRoot_pow_self three_ne_zero a.2.2).1 (one_sub_pow_mem 2 a.1).1
      (one_sub_pow_mem 2 a.1).2 (by norm_num)
  have hr := (continuousOn_nthRoot 3).comp_continuous (f := u) (by fun_prop) hu
  refine contractibleSpace_of_path
    (fun a => ((1 - a.1 : ℝ) * a.2.1.1.1, c * nthRoot 3 (u a)))
    (Continuous.prodMk (by fun_prop) (continuous_const.mul hr))
    (fun a h => mul_ne_zero hc0 (Complex.exp_ne_zero _) (congrArg Prod.snd h)) s
    (one_sub_pow_mem 2) (fun a => ?_)
    (fun a hp => toFibre_mem_sheetSnd _ hp hc0 rfl (nthRoot_mem three_ne_zero (hu a)))
    (fun x => ?_) (0, c) (fun x => ?_) (fun h => hc0 (congrArg Prod.snd h)) (by simp [poly, hc])
    (fun hp => toFibre_mem_sheetSnd _ hp hc0 (mul_one c).symm (one_mem_sector three_ne_zero))
  · simp only [poly, mul_pow, nthRoot_pow three_ne_zero (hu a)]
    simp only [u, s, mul_pow, inv_pow, hc]
    push_cast
    ring
  · have h2 : u (0, x) = (c⁻¹ * x.1.1.2) ^ 3 := by simp [u, s]
    simp only [h2, (nthRoot_pow_self three_ne_zero x.2).2, mul_inv_cancel_left₀ hc0]
    simp
  · have h2 : u (1, x) = 1 := by simp [u, s]
    simp only [h2, nthRoot_one]
    simp

theorem contractibleSpace_inter {d c : ℂ} (hd : d ^ 2 = 1) (hc : c ^ 3 = 1) :
    ContractibleSpace ↥(sheetFst d ∩ sheetSnd c) := by
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let s : unitInterval → ℝ := fun t => (1 - t) ^ 1
  let u : unitInterval × ↥(sheetFst d ∩ sheetSnd c) → ℂ := fun a =>
    s a.1 * (d⁻¹ * a.2.1.1.1) ^ 2 + ((1 - s a.1) / 2 : ℝ)
  let v : unitInterval × ↥(sheetFst d ∩ sheetSnd c) → ℂ := fun a =>
    s a.1 * (c⁻¹ * a.2.1.1.2) ^ 3 + ((1 - s a.1) / 2 : ℝ)
  have hs : ∀ t, 0 ≤ (1 - s t) / 2 ∧ 0 < s t + (1 - s t) / 2 := fun t =>
    ⟨div_nonneg (one_sub_pow_mem 1 t).2 zero_le_two, by linarith [(one_sub_pow_mem 1 t).1]⟩
  have hu : ∀ a, u a ∈ Complex.slitPlane := fun a =>
    add_mem_slitPlane (nthRoot_pow_self two_ne_zero a.2.2.1).1 (one_sub_pow_mem 1 a.1).1
      (hs a.1).1 (hs a.1).2
  have hv : ∀ a, v a ∈ Complex.slitPlane := fun a =>
    add_mem_slitPlane (nthRoot_pow_self three_ne_zero a.2.2.2).1 (one_sub_pow_mem 1 a.1).1
      (hs a.1).1 (hs a.1).2
  have h2 : (2⁻¹ : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  refine contractibleSpace_of_path
    (fun a => (d * nthRoot 2 (u a), c * nthRoot 3 (v a)))
    ((continuous_const.mul ((continuousOn_nthRoot 2).comp_continuous (f := u) (by fun_prop)
      hu)).prodMk (continuous_const.mul ((continuousOn_nthRoot 3).comp_continuous (f := v)
        (by fun_prop) hv)))
    (fun a h => mul_ne_zero hd0 (Complex.exp_ne_zero _) (congrArg Prod.fst h)) s
    (one_sub_pow_mem 1) (fun a => ?_)
    (fun a hp => ⟨toFibre_mem_sheetFst _ hp hd0 rfl (nthRoot_mem two_ne_zero (hu a)),
      toFibre_mem_sheetSnd _ hp hc0 rfl (nthRoot_mem three_ne_zero (hv a))⟩)
    (fun x => ?_) (d * nthRoot 2 2⁻¹, c * nthRoot 3 2⁻¹) (fun x => ?_)
    (fun h => mul_ne_zero hd0 (Complex.exp_ne_zero _) (congrArg Prod.fst h)) ?_
    (fun hp => ⟨toFibre_mem_sheetFst _ hp hd0 rfl (nthRoot_mem two_ne_zero h2),
      toFibre_mem_sheetSnd _ hp hc0 rfl (nthRoot_mem three_ne_zero h2)⟩)
  · simp only [poly, mul_pow, nthRoot_pow two_ne_zero (hu a), nthRoot_pow three_ne_zero (hv a)]
    simp only [u, v, s, mul_pow, inv_pow, hd, hc]
    push_cast
    ring
  · have h3 : u (0, x) = (d⁻¹ * x.1.1.1) ^ 2 := by simp [u, s]
    have h4 : v (0, x) = (c⁻¹ * x.1.1.2) ^ 3 := by simp [v, s]
    simp only [h3, h4, (nthRoot_pow_self two_ne_zero x.2.1).2,
      (nthRoot_pow_self three_ne_zero x.2.2).2, mul_inv_cancel_left₀ hd0, mul_inv_cancel_left₀ hc0]
  · have h3 : u (1, x) = 2⁻¹ := by simp [u, s]
    have h4 : v (1, x) = 2⁻¹ := by simp [v, s]
    simp only [h3, h4]
  · simp only [poly, mul_pow, nthRoot_pow two_ne_zero h2, nthRoot_pow three_ne_zero h2, hd, hc]
    norm_num

/-! ### The grid of sheets -/

theorem isOpen_sheetFst (d : ℂ) : IsOpen (sheetFst d) :=
  (isOpen_sector 2).preimage (f := fun x : fibre => d⁻¹ * x.1.1) (by fun_prop)

theorem isOpen_sheetSnd (c : ℂ) : IsOpen (sheetSnd c) :=
  (isOpen_sector 3).preimage (f := fun x : fibre => c⁻¹ * x.1.2) (by fun_prop)

/-- Two roots of unity near which a number lies are equal. -/
theorem eq_of_mem_sector {n : ℕ} (hn : n ≠ 0) {a b v : ℂ} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h1 : a⁻¹ * v ∈ sector n) (h2 : b⁻¹ * v ∈ sector n) : a = b := by
  have h3 := (nthRoot_pow_self hn h1).2
  have h4 := (nthRoot_pow_self hn h2).2
  rw [mul_pow, inv_pow, ha] at h3
  rw [mul_pow, inv_pow, hb] at h4
  exact inv_injective (mul_right_cancel₀
    (right_ne_zero_of_mul (Complex.slitPlane_ne_zero h1.1)) (h3.symm.trans h4))

/-- A number whose `n`-th power lies in the slit plane is near a root of unity. -/
theorem exists_mem_sector {n : ℕ} (hn : n ≠ 0) {v : ℂ} (hv : v ^ n ∈ Complex.slitPlane) :
    ∃ a : ℂ, a ^ n = 1 ∧ a⁻¹ * v ∈ sector n := by
  have h0 : nthRoot n (v ^ n) ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := fun h => Complex.slitPlane_ne_zero hv (by rw [h, zero_pow hn])
  refine ⟨v / nthRoot n (v ^ n), ?_, ?_⟩
  · rw [div_pow, nthRoot_pow hn hv, div_self (pow_ne_zero n hv0)]
  · rw [inv_div, div_mul_cancel₀ _ hv0]
    exact nthRoot_mem hn hv

theorem exists_mem_sheet (x : fibre) :
    (∃ d : ℂ, d ^ 2 = 1 ∧ x ∈ sheetFst d) ∨ ∃ c : ℂ, c ^ 3 = 1 ∧ x ∈ sheetSnd c := by
  by_cases h : x.1.1 ^ 2 ∈ Complex.slitPlane
  · exact Or.inl (exists_mem_sector two_ne_zero h)
  refine Or.inr (exists_mem_sector three_ne_zero ?_)
  obtain ⟨h1, h2⟩ : (x.1.1 ^ 2).re ≤ 0 ∧ (x.1.1 ^ 2).im = 0 := by
    simpa [Complex.mem_slitPlane_iff] using h
  have h3 : (x.1.1 ^ 2 + x.1.2 ^ 3).im = 0 := x.2.2.1
  have h4 : 0 ≤ (x.1.1 ^ 2 + x.1.2 ^ 3).re := x.2.2.2
  rw [Complex.add_im, h2, zero_add] at h3
  rw [Complex.add_re] at h4
  refine Or.inl ((neg_nonneg.2 h1).trans (by linarith) |>.lt_of_ne fun h5 => ?_)
  have h6 : x.1.2 ^ 3 = 0 := Complex.ext h5.symm h3
  have h7 : x.1.1 ^ 2 = 0 := Complex.ext (by rw [← h5] at h4; simp; linarith) h2
  have h8 := x.2.1
  rw [pow_eq_zero_iff three_ne_zero] at h6
  rw [pow_eq_zero_iff two_ne_zero] at h7
  simp [h6, h7] at h8

theorem card_ne_one {n : ℕ} (hn : n ≠ 0) (a : Polynomial.nthRootsFinset n (1 : ℂ)) :
    Nat.card {b // b ≠ a} = n - 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Set.card_ne_eq a).trans (congrArg (· - 1)
    ((Fintype.card_coe _).trans (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset))

/-- The first homology of the surface with coefficients in `ZMod 2` has at most four elements. -/
theorem finite_homology_and_card_le :
    Finite (AlgebraicTopology.singularHomology (ZMod 2) 1 fibre) ∧
      Nat.card (AlgebraicTopology.singularHomology (ZMod 2) 1 fibre) ≤ 4 := by
  have hd : ∀ d : Polynomial.nthRootsFinset 2 (1 : ℂ), (d : ℂ) ^ 2 = 1 := fun d =>
    (Polynomial.mem_nthRootsFinset two_pos 1).1 d.2
  have hc : ∀ c : Polynomial.nthRootsFinset 3 (1 : ℂ), (c : ℂ) ^ 3 = 1 := fun c =>
    (Polynomial.mem_nthRootsFinset three_pos 1).1 c.2
  obtain ⟨f, hf⟩ := AlgebraicTopology.exists_injective_of_sheets_ne
    (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
    (fun d : Polynomial.nthRootsFinset 2 (1 : ℂ) => sheetFst d)
    (fun c : Polynomial.nthRootsFinset 3 (1 : ℂ) => sheetSnd c) (fun d => isOpen_sheetFst d)
    (fun c => isOpen_sheetSnd c)
    (fun d d' _ h h' => Subtype.ext (eq_of_mem_sector two_ne_zero (hd d) (hd d') h h'))
    (fun c c' _ h h' => Subtype.ext (eq_of_mem_sector three_ne_zero (hc c) (hc c') h h'))
    (fun d => contractibleSpace_sheetFst (hd d)) (fun c => contractibleSpace_sheetSnd (hc c))
    (fun d c => isPathConnected_iff_pathConnectedSpace.2
      (have := contractibleSpace_inter (hd d) (hc c); inferInstance))
    (eq_univ_of_forall fun x => by
      rcases exists_mem_sheet x with ⟨d, h, hx⟩ | ⟨c, h, hx⟩
      · exact Or.inl (mem_iUnion.2 ⟨⟨d, (Polynomial.mem_nthRootsFinset two_pos 1).2 h⟩, hx⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨c, (Polynomial.mem_nthRootsFinset three_pos 1).2 h⟩, hx⟩))
    ⟨1, Polynomial.one_mem_nthRootsFinset two_pos⟩
    ⟨1, Polynomial.one_mem_nthRootsFinset three_pos⟩
  refine ⟨Finite.of_injective _ hf, (Nat.card_le_card_of_injective _ hf).trans_eq ?_⟩
  refine Nat.card_fun.trans ?_
  rw [Nat.card_prod, card_ne_one two_ne_zero, card_ne_one three_ne_zero]
  refine (congrArg (· ^ _) (Nat.card_ulift _)).trans ?_
  rw [Nat.card_zmod]
  rfl

theorem joined_of_mem_sheets {d c : ℂ} (hd : d ^ 2 = 1) (hc : c ^ 3 = 1) {x y : fibre}
    (hx : x ∈ sheetFst d) (hy : y ∈ sheetSnd c) : Joined x y := by
  have := contractibleSpace_sheetFst hd
  have := contractibleSpace_sheetSnd hc
  have := contractibleSpace_inter hd hc
  obtain ⟨z, hz⟩ : Nonempty ↥(sheetFst d ∩ sheetSnd c) := inferInstance
  exact ((isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn x hx z hz.1).joined.trans
    ((isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn z hz.2 y hy).joined

/-- The surface is path connected. -/
theorem pathConnectedSpace_fibre : PathConnectedSpace fibre := by
  have := contractibleSpace_inter (one_pow 2) (one_pow 3)
  obtain ⟨b, hb⟩ : Nonempty ↥(sheetFst 1 ∩ sheetSnd 1) := inferInstance
  have h : ∀ x, Joined x b := fun x => by
    rcases exists_mem_sheet x with ⟨d, hd, hx⟩ | ⟨c, hc, hx⟩
    · exact joined_of_mem_sheets hd (one_pow 3) hx hb.2
    · exact (joined_of_mem_sheets (one_pow 2) hc hb.1 hx).symm
  exact ⟨⟨b⟩, fun x y => (h x).trans (h y).symm⟩

end TrefoilFibre

end
