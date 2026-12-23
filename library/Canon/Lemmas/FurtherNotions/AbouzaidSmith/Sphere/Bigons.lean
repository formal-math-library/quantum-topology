/-
The holomorphic discs between the sphere of Hermitian matrices and the bent sphere.
-/
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Poles
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.StripFunctions

/-!
# Discs over the bigon

The first diagonal entry of a holomorphic disc between the two spheres is a disc of the plane
between the segment from `-1` to `1` and the upper half of the unit circle.  So it is constant, or a
translate of the bigon.  The entries off the diagonal are then multiples of the square root of
`1 - w ^ 2` by inverse phases.

## Main definitions and results

* `FurtherNotions.AbouzaidSmith.Sphere.sphereDisc`: the disc over the bigon with a given phase.
* `FurtherNotions.AbouzaidSmith.Sphere.eq_pole_of_ends`,
  `FurtherNotions.AbouzaidSmith.Sphere.not_isWhitneyDisk_reversed`,
  `FurtherNotions.AbouzaidSmith.Sphere.exists_eq_translate`: all holomorphic discs.
-/

open Set Metric HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.Orientation
open SymplecticKhovanov (Slice fibre symmetricPoints)
open scoped Topology

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-! ### The entries off the diagonal -/

/-- The square root of `1 - w ^ 2`. -/
def sideEntry (w : ℂ) : ℂ := (1 - w ^ 2) ^ (2⁻¹ : ℂ)

theorem sideEntry_sq (w : ℂ) : sideEntry w ^ 2 = 1 - w ^ 2 := by
  have h := Complex.cpow_nat_inv_pow (1 - w ^ 2) (n := 2) two_ne_zero
  exact_mod_cast h

theorem continuousOn_sideEntry : ContinuousOn sideEntry (closedBall 0 1) := fun w hw => by
  have h1 : 0 ≤ (1 - w ^ 2).re := by
    have h2 := (Complex.re_le_norm (w ^ 2)).trans (norm_pow w 2).le
    have h3 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  exact ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl h1) (by norm_num)).comp
    (f := fun w : ℂ => 1 - w ^ 2) (by fun_prop)).continuousWithinAt

theorem differentiableAt_sideEntry {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : 0 < w.im) :
    DifferentiableAt ℂ sideEntry w := by
  refine DifferentiableAt.cpow_const (by fun_prop) (Or.inl ?_)
  have h1 := Complex.sq_norm w
  rw [Complex.normSq_apply] at h1
  have h2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re]
  nlinarith

/-! ### The bigon on the strip -/

/-- The bigon at a point of the strip, at the time moved by `a`. -/
def movedBigon (a : ℝ) (q : ℝ × ℝ) : ℂ := bigonStrip (q.1, q.2 + a)

theorem stripForm_translate_bigonDisk (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripForm (translate a bigonDisk) q = movedBigon a q := by
  rw [NICE.stripForm_translate a _ hq]
  have h := congrFun (bigonMap_stripPoint (p := (q.1, q.2 + a)) ⟨hq.1, trivial⟩) 0
  rw [diskExtension_planeDisk, stripPoint_eq_stripMap] at h
  exact h

/-- The exponential of which the bigon is a function. -/
theorem norm_halfExp (q : ℝ × ℝ) : ‖halfExp (endCoord q)‖ = Real.exp (-(Real.pi / 2) * q.2) := by
  rw [halfExp_endCoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    endRotation, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem one_add_bigonStrip {q : ℝ × ℝ} (hq : q ∈ strip) :
    1 + bigonStrip q = 2 / (1 + halfExp (endCoord q)) := by
  have h := one_add_halfExp_ne_zero hq
  rw [bigonStrip, bigonFunction]
  field_simp
  ring

theorem one_sub_bigonStrip {q : ℝ × ℝ} (hq : q ∈ strip) :
    1 - bigonStrip q = halfExp (endCoord q) * (1 + bigonStrip q) := by
  have h := one_add_halfExp_ne_zero hq
  rw [bigonStrip, bigonFunction]
  field_simp
  ring

theorem one_sub_bigonStrip_sq {q : ℝ × ℝ} (hq : q ∈ strip) : 1 - bigonStrip q ^ 2 =
    4 * halfExp (endCoord q) / (1 + halfExp (endCoord q)) ^ 2 := by
  have h := one_add_halfExp_ne_zero hq
  rw [bigonStrip, bigonFunction]
  field_simp
  ring

/-- On the strip the bigon does not reach its corners. -/
theorem one_sub_bigonStrip_sq_ne_zero {q : ℝ × ℝ} (hq : q ∈ strip) : 1 - bigonStrip q ^ 2 ≠ 0 := by
  rw [one_sub_bigonStrip_sq hq]
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (pow_ne_zero 2 (one_add_halfExp_ne_zero hq))

/-- The bigon comes near its corners at a bounded rate. -/
theorem norm_inv_le {q : ℝ × ℝ} (hq : q ∈ strip) :
    ‖(1 - bigonStrip q ^ 2)⁻¹‖ ≤ Real.exp (Real.pi / 2 * |q.2|) := by
  have h := one_add_halfExp_ne_zero hq
  have h2 : ‖1 + halfExp (endCoord q)‖ ≤ 1 + ‖halfExp (endCoord q)‖ := by
    simpa using norm_add_le (1 : ℂ) (halfExp (endCoord q))
  have h3 : 0 < ‖halfExp (endCoord q)‖ := by rw [norm_halfExp]; exact Real.exp_pos _
  rw [one_sub_bigonStrip_sq hq, inv_div, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  have h4 : 1 ≤ Real.exp (Real.pi / 2 * |q.2|) := Real.one_le_exp (by positivity)
  have h5 : ‖halfExp (endCoord q)‖ ≤ Real.exp (Real.pi / 2 * |q.2|) := by
    rw [norm_halfExp, Real.exp_le_exp]
    nlinarith [neg_abs_le q.2, Real.pi_pos]
  have h6 : 1 ≤ Real.exp (Real.pi / 2 * |q.2|) * ‖halfExp (endCoord q)‖ := by
    rw [norm_halfExp, ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [le_abs_self q.2, Real.pi_pos]
  nlinarith

/-! ### The discs between the spheres -/

/-- The point over `w` whose entries off the diagonal have the phases `c` and `c⁻¹`. -/
def bigonPoint (c : Circle) (w : ℂ) : Slice 1 :=
  entries.symm (c * sideEntry w, (c⁻¹ : Circle) * sideEntry w, w)

theorem entries_bigonPoint (c : Circle) (w : ℂ) :
    entries (bigonPoint c w) = (c * sideEntry w, (c⁻¹ : Circle) * sideEntry w, w) :=
  entries.apply_symm_apply _

theorem bigonPoint_quadric (c : Circle) (w : ℂ) : (entries (bigonPoint c w)).2.2 ^ 2 +
    (entries (bigonPoint c w)).1 * (entries (bigonPoint c w)).2.1 = 1 := by
  rw [entries_bigonPoint]
  have h : (c : ℂ) * (c⁻¹ : Circle) = 1 := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  linear_combination (sideEntry w) ^ 2 * h + sideEntry_sq w

theorem norm_bigonPoint (c : Circle) (w : ℂ) :
    ‖(entries (bigonPoint c w)).1‖ = ‖(entries (bigonPoint c w)).2.1‖ := by
  rw [entries_bigonPoint, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe]

/-- The disc over the bigon. -/
def sphereDisc (c : Circle) : C(closedBall (0 : ℂ) 1, Slice 1) where
  toFun z := bigonPoint c (bigonDisk z)
  continuous_toFun := by
    have h : Continuous fun z : closedBall (0 : ℂ) 1 => sideEntry (bigonDisk z) :=
      continuousOn_sideEntry.comp_continuous bigonDisk.continuous fun z =>
        mem_closedBall_zero_iff.2 (bigonMap_mem_upperHalfDisc (mem_closedBall_zero_iff.1 z.2)).1
    exact entries.symm.continuous.comp ((continuous_const.mul h).prodMk
      ((continuous_const.mul h).prodMk bigonDisk.continuous))

theorem sphereDisc_apply (c : Circle) (z : closedBall (0 : ℂ) 1) :
    sphereDisc c z = bigonPoint c (bigonMap z) := rfl

theorem bigonPoint_pole (c : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    bigonPoint c σ = pole σ := by
  have h : sideEntry σ = 0 := by
    have h1 := sideEntry_sq σ
    rcases hσ with rfl | rfl <;> simpa using h1
  rw [bigonPoint, pole, h, mul_zero, mul_zero]

theorem isWhitneyDisk_sphereDisc (c : Circle) :
    IsWhitneyDisk roundSphere bentSphere (pole (-1)) (pole 1) (sphereDisc c) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigonDisk_punctured
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [← bigonPoint_pole c (Or.inr rfl)]
    exact congrArg (bigonPoint c) ((h1 z hz).trans (by norm_num))
  · rw [← bigonPoint_pole c (Or.inl rfl)]
    exact congrArg (bigonPoint c) ((h2 z hz).trans (by norm_num))
  · refine mem_roundSphere_iff.2 ⟨⟨bigonPoint_quadric _ _, norm_bigonPoint _ _⟩, ?_⟩
    rw [sphereDisc_apply, entries_bigonPoint]
    exact ⟨h3 z hz hr, (bigonMap_mem_upperHalfDisc hz.le).1⟩
  · refine mem_bentSphere_iff.2 ⟨⟨bigonPoint_quadric _ _, norm_bigonPoint _ _⟩, ?_⟩
    rw [sphereDisc_apply, entries_bigonPoint]
    exact ⟨(h4 z hz hr).1, (bigonMap_mem_upperHalfDisc hz.le).2.1⟩

theorem differentiableOn_sphereDisc (c : Circle) :
    DifferentiableOn ℂ (diskExtension (sphereDisc c)) (ball 0 1) := by
  have h : DifferentiableOn ℂ (fun z => bigonPoint c (bigonMap z)) (ball 0 1) := fun z hz => by
    obtain ⟨h1, -, h2⟩ := bigonMap_mem_upperHalfDisc (mem_ball_zero_iff.1 hz).le
    have h3 := differentiableOn_bigonMap z hz
    have h4 := (differentiableAt_sideEntry h1 (h2 (mem_ball_zero_iff.1 hz))).comp_differentiableWithinAt
      z h3
    exact entries.symm.differentiableAt.comp_differentiableWithinAt z
      ((h4.const_mul _).prodMk ((h4.const_mul _).prodMk h3))
  exact h.congr fun z hz => StripDisc.diskExtension_apply (ball_subset_closedBall hz)

theorem sphereDisc_mem_fibre (c : Circle) (z : closedBall (0 : ℂ) 1) :
    sphereDisc c z ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ) :=
  mem_fibre_iff.2 (bigonPoint_quadric _ _)

section Classification

variable {u : C(closedBall (0 : ℂ) 1, Slice 1)} {p q : Slice 1}

/-- Holomorphic functions of the disc are holomorphic on the strip. -/
theorem diffContOnCl_comp_stripMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    DiffContOnCl ℂ (f ∘ stripMap) (Complex.re ⁻¹' Ioo 0 1) := by
  have hE : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℂ stripMap w := fun w hw =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)).differentiableAt
  constructor
  · exact hd.comp (fun w hw => (hE w (Ioo_subset_Icc_self hw)).differentiableWithinAt)
      fun w hw => StripDisc.stripMap_mem_ball hw
  · rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    exact hc.comp (fun w hw => (hE w hw).continuousAt.continuousWithinAt)
      fun w hw => StripDisc.stripMap_mem_closedBall hw

/-- The discs over the bigon on the strip. -/
theorem stripForm_translate_sphereDisc (a : ℝ) (c : Circle) {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripForm (translate a (sphereDisc c)) q = bigonPoint c (movedBigon a q) := by
  have h := stripForm_translate_bigonDisk a hq
  have h1 : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    StripDisc.stripMap_mem_closedBall (by simpa using hq.1)
  rw [stripForm, StripDisc.diskExtension_apply h1] at h ⊢
  exact congrArg (bigonPoint c) h

theorem diskExtension_stripMap {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    (w : ℂ) : diskExtension u (stripMap w) = stripForm u (w.re, w.im) := by
  rw [stripForm, Complex.re_add_im]

/-- Translates of holomorphic maps are holomorphic. -/
theorem differentiableOn_translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : C(closedBall (0 : ℂ) 1, V)} (hd : DifferentiableOn ℂ (diskExtension u) (ball 0 1)) (a : ℝ) :
    DifferentiableOn ℂ (diskExtension (translate a u)) (ball 0 1) := by
  have hc := abs_shiftParam_lt a
  have hmaps : MapsTo (diskTranslationFun (shiftParam a)) (ball (0 : ℂ) 1) (ball 0 1) :=
    fun z hz => mem_ball_zero_iff.2 (norm_diskTranslationFun_lt hc (mem_ball_zero_iff.1 hz))
  refine (hd.comp (fun z hz => (hasDerivAt_diskTranslationFun _ (one_add_I_mul_ne_zero hc
    (mem_ball_zero_iff.1 hz).le)).differentiableAt.differentiableWithinAt) hmaps).congr
      fun z hz => ?_
  rw [Function.comp_apply, StripDisc.diskExtension_apply (ball_subset_closedBall hz),
    StripDisc.diskExtension_apply (ball_subset_closedBall (hmaps hz))]
  rfl

/-- The entries off the diagonal, on the strip. -/
theorem diffContOnCl_sideEntry (a : ℝ) : DiffContOnCl ℂ
    (fun w : ℂ => sideEntry (movedBigon a (w.re, w.im))) (Complex.re ⁻¹' Ioo 0 1) := by
  have h := diffContOnCl_comp_stripMap (entries.differentiable.comp_differentiableOn
      (differentiableOn_translate (differentiableOn_sphereDisc 1) a)).fst
    (continuous_fst.comp_continuousOn
      (entries.continuous.comp_continuousOn StripDisc.continuousOn_diskExtension))
  have h1 : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → sideEntry (movedBigon a (w.re, w.im)) =
      (entries (diskExtension (translate a (sphereDisc 1)) (stripMap w))).1 := fun w hw => by
    rw [diskExtension_stripMap, stripForm_translate_sphereDisc a 1 (q := (w.re, w.im)) ⟨hw, trivial⟩,
      entries_bigonPoint, Circle.coe_one, one_mul]
  refine ⟨h.1.congr fun w hw => h1 w (Ioo_subset_Icc_self hw), h.2.congr fun w hw => h1 w ?_⟩
  rwa [Complex.closure_preimage_re, closure_Ioo zero_ne_one] at hw

theorem sideEntry_movedBigon_ne_zero (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) :
    sideEntry (movedBigon a q) ≠ 0 := fun h => by
  have h2 := sideEntry_sq (movedBigon a q)
  rw [h, zero_pow two_ne_zero] at h2
  exact one_sub_bigonStrip_sq_ne_zero (q := (q.1, q.2 + a)) ⟨hq.1, trivial⟩ h2.symm

/-- They tend to zero at a bounded rate. -/
theorem norm_inv_sideEntry_le (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ‖(sideEntry (movedBigon a q) ^ 2)⁻¹‖ ≤
        Real.exp (Real.pi / 2 * |a|) * Real.exp (Real.pi / 2 * |q.2|) ∧
      ‖(sideEntry (movedBigon a q))⁻¹‖ ≤
        Real.exp (Real.pi / 2 * |a|) * Real.exp (Real.pi / 2 * |q.2|) := by
  have h : ‖(sideEntry (movedBigon a q) ^ 2)⁻¹‖ ≤
      Real.exp (Real.pi / 2 * |a|) * Real.exp (Real.pi / 2 * |q.2|) := by
    rw [sideEntry_sq, ← Real.exp_add, ← mul_add]
    refine (norm_inv_le (q := (q.1, q.2 + a)) ⟨hq.1, trivial⟩).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left ((abs_add_le q.2 a).trans (add_comm _ _).le) (by positivity)
  refine ⟨h, ?_⟩
  rw [← inv_pow, norm_pow] at h
  have h3 : 1 ≤ Real.exp (Real.pi / 2 * |a|) := Real.one_le_exp (by positivity)
  have h4 : 1 ≤ Real.exp (Real.pi / 2 * |q.2|) := Real.one_le_exp (by positivity)
  by_contra! h5
  nlinarith [one_le_mul_of_one_le_of_one_le h3 h4]

/-- The first diagonal entry of a disc. -/
def diagonalDisc (u : C(closedBall (0 : ℂ) 1, Slice 1)) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (entries (u z)).2.2, by fun_prop⟩

theorem diskExtension_diagonalDisc (z : ℂ) :
    diskExtension (diagonalDisc u) z = (entries (diskExtension u z)).2.2 := by
  unfold diskExtension
  split_ifs <;> rfl

/-- The first diagonal entry of a disc between the spheres is a disc of the plane. -/
theorem isWhitneyDisk_diagonalDisc (hw : IsWhitneyDisk roundSphere bentSphere p q u) :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (entries p).2.2
      (entries q).2.2 (diagonalDisc u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun z hz => congrArg (fun Q => (entries Q).2.2) (h1 z hz),
    fun z hz => congrArg (fun Q => (entries Q).2.2) (h2 z hz),
    fun z hz hr => (mem_roundSphere_iff.1 (h3 z hz hr)).2.1, fun z hz hr => ?_⟩
  obtain ⟨-, h5, h6⟩ := mem_bentSphere_iff.1 (h4 z hz hr)
  refine ⟨h5, fun h => ?_⟩
  have h7 : (0 : ℝ) ≤ (-Complex.I).im := h ▸ h6
  norm_num at h7

/-- The entries of the discs on the strip. -/
theorem mem_fibre_diskExtension (hf : ∀ z, u z ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (z : ℂ) : (entries (diskExtension u z)).2.2 ^ 2 +
      (entries (diskExtension u z)).1 * (entries (diskExtension u z)).2.1 = 1 := by
  unfold diskExtension
  split_ifs <;> exact mem_fibre_iff.1 (hf _)

variable (hd : DifferentiableOn ℂ (diskExtension u) (ball 0 1))
include hd

theorem differentiableOn_diagonalDisc :
    DifferentiableOn ℂ (diskExtension (diagonalDisc u)) (ball 0 1) :=
  ((entries.differentiable.comp_differentiableOn hd).snd.snd).congr
    fun z _ => diskExtension_diagonalDisc z

/-- There are no discs from the pole `1` to the pole `-1`. -/
theorem not_isWhitneyDisk_reversed :
    ¬ IsWhitneyDisk roundSphere bentSphere (pole 1) (pole (-1)) u := fun hw => by
  have h := isWhitneyDisk_diagonalDisc hw
  rw [entries_pole, entries_pole] at h
  exact not_differentiableOn_of_isWhitneyDisk_reversed (by simpa using h)
    (differentiableOn_diagonalDisc hd)

variable (hf : ∀ z, u z ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ))
include hf

/-- **Discs with equal ends** are constant. -/
theorem eq_pole_of_ends {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hw : IsWhitneyDisk roundSphere bentSphere (pole σ) (pole σ) u) (z : closedBall (0 : ℂ) 1) :
    u z = pole σ := by
  obtain ⟨hα, hβ, h1, h2⟩ := boundary_of_isWhitneyDisk (isWhitneyDisk_diagonalDisc hw)
  have hv : ∀ z ∈ closedBall (0 : ℂ) 1, (entries (diskExtension u z)).2.2 = σ := fun z hz => by
    have h3 := FloerTheory.StripExamples.eq_of_corner (A := {w | w.im = 0}) (fun w => Or.inl)
      (continuousOn_diskExtension _) (differentiableOn_diagonalDisc hd) hα hβ (h2.trans h1.symm) z hz
    rw [h1, diskExtension_diagonalDisc, entries_pole] at h3
    exact h3
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hxy : ∀ z ∈ closedBall (0 : ℂ) 1,
      (entries (diskExtension u z)).1 * (entries (diskExtension u z)).2.1 = 0 := fun z hz => by
    have h3 := mem_fibre_diskExtension hf z
    rw [hv z hz, hσ2] at h3
    exact left_eq_add.1 h3.symm
  have hn : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(entries (diskExtension u z)).1‖ = ‖(entries (diskExtension u z)).2.1‖ := fun z hz => by
    rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hz.le)]
    rcases le_total 0 z.re with hr | hr
    · exact (mem_roundSphere_iff.1 (hw.2.2.1 _ hz hr)).1.2
    · exact (mem_bentSphere_iff.1 (hw.2.2.2 _ hz hr)).1.2
  have h0 : ∀ z : ℂ, ‖z‖ = 1 → diskExtension u z = pole σ := fun z hz => by
    have hz' := mem_closedBall_zero_iff.2 hz.le
    have h3 := hxy z hz'
    have h4 : (entries (diskExtension u z)).1 = 0 ∧ (entries (diskExtension u z)).2.1 = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact ⟨h, norm_eq_zero.1 ((hn z hz).symm.trans (by rw [h, norm_zero]))⟩
      · exact ⟨norm_eq_zero.1 ((hn z hz).trans (by rw [h, norm_zero])), h⟩
    refine entries.injective ?_
    rw [entries_pole]
    exact Prod.ext h4.1 (Prod.ext h4.2 (hv z hz'))
  have h5 := Complex.eqOn_closure_of_eqOn_frontier (f := diskExtension u) (g := fun _ => pole σ)
    isBounded_ball ⟨hd, by
      rw [closure_ball _ one_ne_zero]
      exact StripDisc.continuousOn_diskExtension⟩ diffContOnCl_const fun z hz => by
        rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
        exact h0 z hz
  rw [closure_ball _ one_ne_zero] at h5
  exact (StripDisc.diskExtension_apply z.2).symm.trans (h5 z.2)

/-- **Discs between the poles** are translates of those over the bigon. -/
theorem exists_eq_translate (hw : IsWhitneyDisk roundSphere bentSphere (pole (-1)) (pole 1) u) :
    ∃ (a : ℝ) (c : Circle), u = translate a (sphereDisc c) := by
  have h1 := isWhitneyDisk_diagonalDisc hw
  rw [entries_pole, entries_pole] at h1
  obtain ⟨a, ha⟩ := GLUB.exists_translate_eq (isTranslate_bigonDisk_of_differentiableOn
    (by simpa using h1) (differentiableOn_diagonalDisc hd))
  have hw' : ∀ c, IsWhitneyDisk roundSphere bentSphere (pole (-1)) (pole 1)
      (translate a (sphereDisc c)) := fun c =>
    (isWhitneyDisk_sphereDisc c).comp_diskTranslation (abs_shiftParam_lt a)
  -- the entries on the strip
  let F : ℂ → ℂ × ℂ × ℂ := fun w => entries (diskExtension u (stripMap w))
  let S : ℂ → ℂ := fun w => sideEntry (movedBigon a (w.re, w.im))
  have hF : DiffContOnCl ℂ F (Complex.re ⁻¹' Ioo 0 1) := diffContOnCl_comp_stripMap
    (entries.differentiable.comp_differentiableOn hd)
    (entries.continuous.comp_continuousOn StripDisc.continuousOn_diskExtension)
  have hcl : closure (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = Complex.re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hq : ∀ {w : ℂ}, w.re ∈ Icc (0 : ℝ) 1 → (w.re, w.im) ∈ strip := fun h => ⟨h, trivial⟩
  have hS0 : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → S w ≠ 0 := fun w hw =>
    sideEntry_movedBigon_ne_zero a (hq hw)
  have hFv : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → (F w).2.2 = movedBigon a (w.re, w.im) :=
    fun w hw => by
      have h := stripForm_translate_bigonDisk a (hq hw)
      rw [ha, ← diskExtension_stripMap, diskExtension_diagonalDisc] at h
      exact h
  have hprod : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → (F w).1 * (F w).2.1 = S w ^ 2 := fun w hw => by
    have h := mem_fibre_diskExtension hf (stripMap w)
    show _ = sideEntry (movedBigon a (w.re, w.im)) ^ 2
    rw [sideEntry_sq, ← hFv w hw]
    linear_combination h
  have hSi := (diffContOnCl_sideEntry a).inv fun w hw => hS0 w (by rwa [hcl] at hw)
  obtain ⟨C, hC⟩ : ∃ C, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖F w‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (entries.continuous.comp_continuousOn
        (StripDisc.continuousOn_diskExtension (u := u)))).isBounded.exists_norm_le
    exact ⟨C, fun w hw => hC _ ⟨_, StripDisc.stripMap_mem_closedBall hw, rfl⟩⟩
  have hnorm : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ∀ b : ℂ, ‖b‖ ≤ ‖F w‖ → ‖(S w)⁻¹ * b‖ ≤
      Real.exp (Real.pi / 2 * |a|) * C * Real.exp (Real.pi / 2 * |w.im|) := fun w hw b hb => by
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (norm_inv_sideEntry_le a (hq hw)).2 (hb.trans (hC w hw)) (norm_nonneg _)
      (by positivity)
  obtain ⟨c, hc⟩ := exists_eq_of_norm_eq_one_on_edges (g := fun w => (S w)⁻¹ * (F w).1)
    (h := fun w => (S w)⁻¹ * (F w).2.1) (c := Real.pi / 2)
    (B := Real.exp (Real.pi / 2 * |a|) * C) (hSi.smul ⟨hF.1.fst, hF.2.fst⟩)
    (hSi.smul ⟨hF.1.snd.fst, hF.2.snd.fst⟩)
    (fun w hw => by
      have h2 := hS0 w hw
      have h3 := hprod w hw
      field_simp
      exact h3)
    (fun w hw => hnorm w (Ioo_subset_Icc_self hw) _ (norm_fst_le _))
    (fun w hw => hnorm w (Ioo_subset_Icc_self hw) _ ((norm_fst_le _).trans (norm_snd_le _)))
    fun w he => by
      have hw1 : w.re ∈ Icc (0 : ℝ) 1 := by rcases he with h | h <;> simp [h]
      have h2 : ‖(F w).1‖ = ‖(F w).2.1‖ := by
        show ‖(entries (diskExtension u (stripMap w))).1‖ =
          ‖(entries (diskExtension u (stripMap w))).2.1‖
        rw [diskExtension_stripMap]
        rcases he with h | h <;> rw [h]
        exacts [(mem_bentSphere_iff.1 (StripDisc.stripForm_mem_of_zero hw _)).1.2,
          (mem_roundSphere_iff.1 (StripDisc.stripForm_mem_of_one hw _)).1.2]
      have h3 := congrArg norm (hprod w hw1)
      rw [norm_mul, ← h2, norm_pow, ← sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h3
      rw [norm_mul, h3, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hS0 w hw1))]
  refine ⟨a, c, GLUB.eq_of_stripForm_eq hw (hw' c) fun q hq' => entries.injective ?_⟩
  have hq1 : (Complex.mk q.1 q.2).re ∈ Icc (0 : ℝ) 1 := hq'.1
  have h2 := hc _ hq1
  have h3 := hprod _ hq1
  have h4 := hS0 _ hq1
  have h6 : F ⟨q.1, q.2⟩ = entries (stripForm u q) := by
    show entries (diskExtension u (stripMap _)) = _
    rw [diskExtension_stripMap]
  have h7 : (F ⟨q.1, q.2⟩).1 = c * S ⟨q.1, q.2⟩ := by
    rw [← h2]
    field_simp
  rw [← h6, stripForm_translate_sphereDisc a c hq', entries_bigonPoint]
  refine Prod.ext h7 (Prod.ext ?_ (hFv _ hq1))
  rw [h7] at h3
  show (F ⟨q.1, q.2⟩).2.1 = (c⁻¹ : Circle) * S ⟨q.1, q.2⟩
  have h8 : (c : ℂ) ≠ 0 := c.coe_ne_zero
  rw [Circle.coe_inv, eq_inv_mul_iff_mul_eq₀ h8]
  exact mul_left_cancel₀ h4 (by linear_combination h3)

end Classification

end FurtherNotions.AbouzaidSmith.Sphere
