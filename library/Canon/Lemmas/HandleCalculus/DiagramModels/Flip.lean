/-
The homeomorphism of the standard surface of genus two given by a flip of the hexagon.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.ChordDoubles
import Canon.Lemmas.HandleCalculus.DiagramModels.Hexagon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The flip of the surface of genus two

The surface is four copies of the hexagon, told apart by the signs of `y` and `z`.  A
homeomorphism of the hexagon that exchanges rim and axis therefore gives one of the surface that
exchanges the two signs.  It carries a circle of the upper sheet that is symmetric in `y` to the
double of an arc with both ends on the rim, which bounds a disc in either half of the boundary of
the four-dimensional model.

## Main results

* `HandleCalculus.DiagramModels.flipHomeomorph`: the homeomorphism of the surface.
* `HandleCalculus.DiagramModels.exists_disc_of_symm`: the flip of a symmetric circle bounds a disc
  in either half.
-/

open Set Metric Topology Filter Function
open Surface.StandardModel
open HandleCalculus.Model (half)

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The property of a homeomorphism of the hexagon to exchange rim and axis. -/
def IsHexFlip (h : hexagon ≃ₜ hexagon) : Prop :=
  ∀ p : hexagon,
    (profile 2 (h p : ℝ × ℝ).1 (h p : ℝ × ℝ).2 = 0 ↔ (p : ℝ × ℝ).2 = 0) ∧
      ((h p : ℝ × ℝ).2 = 0 ↔ profile 2 (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 = 0)

/-- The inverse of a flip is a flip. -/
theorem IsHexFlip.symm {h : hexagon ≃ₜ hexagon} (hh : IsHexFlip h) : IsHexFlip h.symm :=
  fun p => by
    have := hh (h.symm p)
    rw [h.apply_symm_apply] at this
    exact ⟨this.2.symm, this.1.symm⟩

/-- The profile is even in `y`. -/
theorem profile_two_neg (x y : ℝ) : profile 2 x (-y) = profile 2 x y := by
  simp only [profile_two_eq, neg_sq]

/-- The profile at the absolute value of `y`. -/
theorem profile_two_abs (x y : ℝ) : profile 2 x |y| = profile 2 x y := by
  simp only [profile_two_eq, sq_abs]

/-- The point of the hexagon under a point of the surface. -/
def absPoint (q : carrier 2) : hexagon :=
  ⟨((q : E3) 0, |(q : E3) 1|), abs_nonneg _, by
    have hq : (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) := q.2
    rw [profile_two_abs, ← hq]
    positivity⟩

/-- The point of the hexagon depends continuously on the point of the surface. -/
theorem continuous_absPoint : Continuous absPoint := by
  unfold absPoint
  fun_prop

/-- The profile over a point of the surface. -/
theorem sqrt_profile_absPoint (q : carrier 2) :
    √(profile 2 (absPoint q : ℝ × ℝ).1 (absPoint q : ℝ × ℝ).2) = |(q : E3) 2| := by
  show √(profile 2 ((q : E3) 0) |(q : E3) 1|) = _
  rw [profile_two_abs, ← show (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) from q.2,
    Real.sqrt_sq_eq_abs]

/-- The flip of the surface: move in the hexagon and exchange the two signs. -/
def flipMap (h : hexagon ≃ₜ hexagon) (q : carrier 2) : carrier 2 :=
  ⟨!₂[(h (absPoint q) : ℝ × ℝ).1,
      if 0 ≤ (q : E3) 2 then (h (absPoint q) : ℝ × ℝ).2 else -(h (absPoint q) : ℝ × ℝ).2,
      if 0 ≤ (q : E3) 1
        then √(profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2)
        else -√(profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2)], by
    show _ ^ 2 = profile 2 _ _
    simp only [Matrix.cons_val]
    split_ifs <;> simp [profile_two_neg, Real.sq_sqrt (h (absPoint q)).2.2]⟩

section Flip

variable {h : hexagon ≃ₜ hexagon} (hh : IsHexFlip h)
include hh

/-- The flip is continuous: where a sign changes, what it multiplies vanishes. -/
theorem continuous_flipMap : Continuous (flipMap h) := by
  have hp : Continuous fun q : carrier 2 => (h (absPoint q) : ℝ × ℝ) :=
    continuous_subtype_val.comp (h.continuous.comp continuous_absPoint)
  have hP : Continuous fun q : carrier 2 =>
      √(profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2) := by
    simp only [profile_two_eq]
    fun_prop
  have h1 : Continuous fun q : carrier 2 =>
      if 0 ≤ (q : E3) 2 then (h (absPoint q) : ℝ × ℝ).2 else -(h (absPoint q) : ℝ × ℝ).2 := by
    refine Continuous.if_le hp.snd hp.snd.neg continuous_const (by fun_prop) fun q hq => ?_
    have : (h (absPoint q) : ℝ × ℝ).2 = 0 := (hh _).2.2 (by
      show profile 2 ((q : E3) 0) |(q : E3) 1| = 0
      rw [profile_two_abs, ← show (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) from q.2,
        ← hq, zero_pow two_ne_zero])
    rw [this, neg_zero]
  have h2 : Continuous fun q : carrier 2 =>
      if 0 ≤ (q : E3) 1
        then √(profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2)
        else -√(profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2) := by
    refine Continuous.if_le hP hP.neg continuous_const (by fun_prop) fun q hq => ?_
    have : profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2 = 0 :=
      (hh _).1.2 (by simp [absPoint, ← hq])
    rw [this, Real.sqrt_zero, neg_zero]
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)) _
  fin_cases l
  exacts [hp.fst, h1, h2]

/-- The flip of the inverse undoes the flip. -/
theorem flipMap_symm_flipMap (q : carrier 2) : flipMap h.symm (flipMap h q) = q := by
  have ha : absPoint (flipMap h q) = h (absPoint q) := by
    apply Subtype.ext
    refine Prod.ext (by simp [absPoint, flipMap]) ?_
    simp only [absPoint, flipMap, PiLp.toLp_apply, Matrix.cons_val]
    split_ifs
    exacts [abs_of_nonneg (h (absPoint q)).2.1, (abs_neg _).trans (abs_of_nonneg
      (h (absPoint q)).2.1)]
  have hy : 0 ≤ ((flipMap h q : E3)) 2 ↔ 0 ≤ (q : E3) 1 := by
    simp only [flipMap, PiLp.toLp_apply, Matrix.cons_val]
    split_ifs with h0
    · simp [h0]
    · have : profile 2 (h (absPoint q) : ℝ × ℝ).1 (h (absPoint q) : ℝ × ℝ).2 ≠ 0 := fun e =>
        h0 (le_of_eq (abs_eq_zero.1 ((hh _).1.1 e)).symm)
      simp only [h0, iff_false, not_le, Left.neg_neg_iff, Real.sqrt_pos]
      exact (h (absPoint q)).2.2.lt_of_ne' this
  have hz : 0 ≤ ((flipMap h q : E3)) 1 ↔ 0 ≤ (q : E3) 2 := by
    simp only [flipMap, PiLp.toLp_apply, Matrix.cons_val]
    split_ifs with h0
    · simp [h0, (h (absPoint q)).2.1]
    · have : (h (absPoint q) : ℝ × ℝ).2 ≠ 0 := fun e => by
        have := (hh _).2.1 e
        rw [show profile 2 (absPoint q : ℝ × ℝ).1 (absPoint q : ℝ × ℝ).2 =
          profile 2 ((q : E3) 0) |(q : E3) 1| from rfl, profile_two_abs,
          ← show (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) from q.2] at this
        exact h0 (le_of_eq (pow_eq_zero_iff two_ne_zero |>.1 this).symm)
      simp only [h0, iff_false, not_le, Left.neg_neg_iff]
      exact (h (absPoint q)).2.1.lt_of_ne' this
  apply Subtype.ext
  ext l
  fin_cases l
  · show (h.symm (absPoint (flipMap h q)) : ℝ × ℝ).1 = _
    rw [ha, h.symm_apply_apply]
    rfl
  · show (if 0 ≤ ((flipMap h q : E3)) 2 then _ else _) = _
    rw [ha, h.symm_apply_apply]
    by_cases h0 : 0 ≤ (q : E3) 1
    · rw [if_pos (hy.2 h0)]
      exact abs_of_nonneg h0
    · rw [if_neg (h0 ∘ hy.1)]
      simp [absPoint, abs_of_neg (not_le.1 h0)]
  · show (if 0 ≤ ((flipMap h q : E3)) 1 then _ else _) = _
    rw [ha, h.symm_apply_apply, sqrt_profile_absPoint]
    by_cases h0 : 0 ≤ (q : E3) 2
    · rw [if_pos (hz.2 h0)]
      exact abs_of_nonneg h0
    · rw [if_neg (h0 ∘ hz.1), abs_of_neg (not_le.1 h0), neg_neg]
      rfl

/-- **The flip of the surface.** -/
def flipHomeomorph : carrier 2 ≃ₜ carrier 2 where
  toFun := flipMap h
  invFun := flipMap h.symm
  left_inv := flipMap_symm_flipMap hh
  right_inv q := by simpa using flipMap_symm_flipMap hh.symm q
  continuous_toFun := continuous_flipMap hh
  continuous_invFun := continuous_flipMap hh.symm

end Flip

/-- The point of the upper semicircle over `a`. -/
def upperPoint (a : ℝ) : Circle :=
  Circle.exp (Real.arccos a)

/-- The coordinates of the point of the upper semicircle. -/
theorem upperPoint_re_im {a : ℝ} (ha : |a| ≤ 1) :
    (upperPoint a : ℂ).re = a ∧ (upperPoint a : ℂ).im = √(1 - a ^ 2) := by
  rw [upperPoint, Circle.coe_exp]
  exact ⟨by rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos (abs_le.1 ha).1 (abs_le.1 ha).2],
    by rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos]⟩

/-- The inverse of a point of the circle is its mirror image. -/
theorem inv_re_im (u : Circle) :
    ((u⁻¹ : Circle) : ℂ).re = (u : ℂ).re ∧ ((u⁻¹ : Circle) : ℂ).im = -(u : ℂ).im := by
  rw [Circle.coe_inv_eq_conj]
  exact ⟨Complex.conj_re _, Complex.conj_im _⟩

/-- A point of the circle is the point of the upper semicircle or its inverse. -/
theorem upperPoint_re (u : Circle) :
    upperPoint (u : ℂ).re = u ∨ upperPoint (u : ℂ).re = u⁻¹ := by
  obtain ⟨h1, h2⟩ := upperPoint_re_im (abs_re_le_one u)
  have h3 : (upperPoint (u : ℂ).re : ℂ).im = |(u : ℂ).im| := by
    rw [h2, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith [re_sq_add_im_sq u]
  rcases le_total 0 (u : ℂ).im with h | h
  · exact Or.inl (Circle.ext (Complex.ext h1 (h3.trans (abs_of_nonneg h))))
  · refine Or.inr (Circle.ext (Complex.ext ?_ ?_))
    · rw [h1, (inv_re_im u).1]
    · rw [h3, abs_of_nonpos h, (inv_re_im u).2]

/-- **The flip of a symmetric circle of the upper sheet bounds a disc in either half.** -/
theorem exists_disc_of_symm {h : hexagon ≃ₜ hexagon} (hh : IsHexFlip h) {C : Circle → carrier 2}
    (hC : Continuous C) (hinj : Injective C) (hz : ∀ u, 0 < (C u : E3) 2)
    (hsym : ∀ u, (C u⁻¹ : E3) 0 = (C u : E3) 0 ∧ (C u⁻¹ : E3) 1 = -(C u : E3) 1)
    (hy : ∀ u, 0 ≤ (C u : E3) 1 ↔ 0 ≤ (u : ℂ).im) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ F : closedBall (0 : ℂ) 1 → frontier (Trisection.model 2), IsEmbedding F ∧
      range F ⊆ half 2 s ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ half 2 (-s) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = toModel 2 (flipMap h (C u)) := by
  have hzero : ∀ u, (C u : E3) 1 = 0 ↔ (u : ℂ).im = 0 := fun u => by
    have h1 := hy u
    have h2 := hy u⁻¹
    rw [(hsym u).2, (inv_re_im u).2, neg_nonneg, neg_nonneg] at h2
    exact ⟨fun e => le_antisymm (h2.1 e.le) (h1.1 e.ge),
      fun e => le_antisymm (h2.2 e.le) (h1.2 e.ge)⟩
  have hball : ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ 1 ∧
      (z : ℂ).im ^ 2 ≤ 1 - (z : ℂ).re ^ 2 ∧
      (‖(z : ℂ)‖ = 1 ↔ (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2) := fun z => by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at h2
    refine ⟨(Complex.abs_re_le_norm _).trans h1, by nlinarith [norm_nonneg (z : ℂ)],
      fun e => by rw [e] at h2; linarith,
      fun e => (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)⟩
  let k : closedBall (0 : ℂ) 1 → hexagon := fun z => h (absPoint (C (upperPoint (z : ℂ).re)))
  have hkc : Continuous k := h.continuous.comp (continuous_absPoint.comp (hC.comp
    (Circle.exp.continuous.comp (Real.continuous_arccos.comp
      (Complex.continuous_re.comp continuous_subtype_val)))))
  let P : closedBall (0 : ℂ) 1 → ℝ := fun z => profile 2 (k z : ℝ × ℝ).1 (k z : ℝ × ℝ).2
  have hP0 : ∀ z, 0 ≤ P z := fun z => (k z).2.2
  have hPc : Continuous P := by
    simp only [P, profile_two_eq]
    fun_prop
  have hPz : ∀ z, P z = 0 ↔ (z : ℂ).re ^ 2 = 1 := fun z => by
    obtain ⟨-, e⟩ := upperPoint_re_im (hball z).1
    rw [(hh _).1, show (absPoint (C (upperPoint (z : ℂ).re)) : ℝ × ℝ).2 =
      |(C (upperPoint (z : ℂ).re) : E3) 1| from rfl, abs_eq_zero, hzero, e,
      Real.sqrt_eq_zero (by nlinarith [(hball z).2.1, sq_nonneg (z : ℂ).im])]
    constructor <;> intro e' <;> linarith
  let β : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    (z : ℂ).im * (√(P z) / √(1 - (z : ℂ).re ^ 2))
  have hβ2 : ∀ z, β z ^ 2 ≤ P z ∧ (β z ^ 2 = P z ↔ ‖(z : ℂ)‖ = 1) := fun z => by
    rw [(hball z).2.2]
    have h0 : 0 ≤ 1 - (z : ℂ).re ^ 2 := (sq_nonneg _).trans (hball z).2.1
    rcases (h0.lt_or_eq) with hlt | heq
    · have hP : 0 < P z := (hP0 z).lt_of_ne' fun e => by linarith [(hPz z).1 e]
      have e : β z ^ 2 = P z * ((z : ℂ).im ^ 2 / (1 - (z : ℂ).re ^ 2)) := by
        simp only [β, mul_pow, div_pow, Real.sq_sqrt (hP0 z), Real.sq_sqrt h0]
        ring
      rw [e]
      refine ⟨mul_le_of_le_one_right hP.le ((div_le_one hlt).2 (hball z).2.1), ?_⟩
      rw [mul_eq_left₀ hP.ne', div_eq_one_iff_eq hlt.ne']
    · have hb : (z : ℂ).im = 0 := by nlinarith [(hball z).2.1, sq_nonneg (z : ℂ).im]
      have hP : P z = 0 := (hPz z).2 (by linarith)
      simp [β, hb, hP, ← heq]
  have hβc : Continuous β := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hP : P z = 0
    · have hb0 : β z = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (hP ▸ (hβ2 z).1) (sq_nonneg _))
      show Tendsto β (𝓝 z) (𝓝 (β z))
      rw [hb0]
      refine squeeze_zero_norm (fun y => ?_) ((Real.continuous_sqrt.comp hPc).tendsto' z 0
        (by simp [hP]))
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hβ2 y).1
    · have hne : √(1 - (z : ℂ).re ^ 2) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne
        ((sq_nonneg _).trans (hball z).2.1) fun e => hP ((hPz z).2 (by linarith)))).ne'
      exact (by fun_prop : Continuous fun y : closedBall (0 : ℂ) 1 => (y : ℂ).im).continuousAt.mul
        ((Real.continuous_sqrt.comp hPc).continuousAt.div (by fun_prop) hne)
  let p : closedBall (0 : ℂ) 1 → E4 := fun z =>
    !₂[(k z : ℝ × ℝ).1, (k z : ℝ × ℝ).2, β z, s * √(P z - β z ^ 2)]
  have hp : ∀ z, p z ∈ frontier (Trisection.model 2) := fun z => by
    rw [Model.frontier_model]
    show Model.height 2 (p z) = 0
    simp [Model.height, p, mul_pow, hs, Real.sq_sqrt (sub_nonneg.2 (hβ2 z).1), P]
  have hpc : Continuous p := by
    simp only [p]
    fun_prop
  have hlast : ∀ z, p z 3 = 0 ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    rw [← (hβ2 z).2]
    simp only [p, Matrix.cons_val, mul_eq_zero, hs0, false_or,
      Real.sqrt_eq_zero (sub_nonneg.2 (hβ2 z).1)]
    exact sub_eq_zero.trans eq_comm
  refine ⟨fun z => ⟨p z, hp z⟩, ?_, ?_, fun z => ?_, fun z u e => ?_⟩
  · refine ((hpc.subtype_mk _).isClosedEmbedding fun z z' e => ?_).isEmbedding
    have e' : ∀ l : Fin 4, p z l = p z' l := fun l => by
      rw [show p z = p z' from congrArg Subtype.val e]
    have hk : k z = k z' := Subtype.ext
      (Prod.ext (by simpa [p] using e' 0) (by simpa [p] using e' 1))
    obtain ⟨hr, hi⟩ := upperPoint_re_im (hball z).1
    obtain ⟨hr', hi'⟩ := upperPoint_re_im (hball z').1
    have ha := congrArg (Subtype.val : hexagon → ℝ × ℝ) (h.injective hk)
    have hnn : ∀ w : closedBall (0 : ℂ) 1, 0 ≤ (C (upperPoint (w : ℂ).re) : E3) 1 := fun w => by
      rw [hy, (upperPoint_re_im (hball w).1).2]
      exact Real.sqrt_nonneg _
    obtain ⟨hx, hyy⟩ := Prod.ext_iff.1 ha
    simp only [absPoint, abs_of_nonneg (hnn z), abs_of_nonneg (hnn z')] at hx hyy
    have hCC : C (upperPoint (z : ℂ).re) = C (upperPoint (z' : ℂ).re) := by
      have h2 : ((C (upperPoint (z : ℂ).re) : E3)) 2 = (C (upperPoint (z' : ℂ).re) : E3) 2 := by
        refine (sq_eq_sq₀ (hz _).le (hz _).le).1 ?_
        rw [show _ = profile 2 _ _ from (C (upperPoint (z : ℂ).re)).2,
          show _ = profile 2 _ _ from (C (upperPoint (z' : ℂ).re)).2, hx, hyy]
      apply Subtype.ext
      ext l
      fin_cases l
      exacts [hx, hyy, h2]
    have hre : (z : ℂ).re = (z' : ℂ).re := by rw [← hr, hinj hCC, hr']
    refine Subtype.ext (Complex.ext hre ?_)
    by_cases hP : P z = 0
    · have hP' : P z' = 0 := by simpa [P, ← hk] using hP
      have h0 : (z : ℂ).im = 0 := by nlinarith [(hball z).2.1, (hPz z).1 hP]
      have h0' : (z' : ℂ).im = 0 := by nlinarith [(hball z').2.1, (hPz z').1 hP']
      rw [h0, h0']
    · have hβ : β z = β z' := by simpa [p] using e' 2
      have hne : √(P z) / √(1 - (z : ℂ).re ^ 2) ≠ 0 := div_ne_zero
        (Real.sqrt_pos.2 ((hP0 z).lt_of_ne' hP)).ne' (Real.sqrt_pos.2 (lt_of_le_of_ne
          ((sq_nonneg _).trans (hball z).2.1) fun e => hP ((hPz z).2 (by linarith)))).ne'
      refine mul_right_cancel₀ hne ?_
      simpa [β, P, ← hk, ← hre] using hβ
  · rintro _ ⟨z, rfl⟩
    show 0 ≤ s * p z 3
    simp only [p, Matrix.cons_val, ← mul_assoc, ← sq, hs, one_mul]
    exact Real.sqrt_nonneg _
  · rw [← hlast z]
    show 0 ≤ -s * p z 3 ↔ p z 3 = 0
    refine ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩
    simp only [p, Matrix.cons_val] at h0 ⊢
    rw [← mul_assoc, neg_mul, ← sq, hs] at h0
    exact mul_eq_zero.2 (Or.inr (by linarith [Real.sqrt_nonneg (P z - β z ^ 2)]))
  · have h1 := (hlast z).2 (by rw [e, Circle.norm_coe])
    have hk : k z = h (absPoint (C u)) := by
      simp only [k, e]
      rcases upperPoint_re u with e' | e' <;> rw [e']
      congr 1
      exact Subtype.ext (Prod.ext (hsym u).1 (by simp [absPoint, (hsym u).2]))
    have h3 : β z = if 0 ≤ (C u : E3) 1 then √(P z) else -√(P z) := by
      have hP : √(P z) ^ 2 = β z ^ 2 := by
        rw [Real.sq_sqrt (hP0 z), ((hβ2 z).2.2 (by rw [e, Circle.norm_coe]))]
      by_cases h0 : 0 ≤ (C u : E3) 1
      · rw [if_pos h0]
        refine ((sq_eq_sq₀ (Real.sqrt_nonneg _) ?_).1 hP).symm
        exact mul_nonneg (by rw [e]; exact (hy u).1 h0) (by positivity)
      · rw [if_neg h0]
        have hneg : β z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (by rw [e]; exact (not_le.1 (mt (hy u).2 h0)).le) (by positivity)
        linarith [(sq_eq_sq₀ (Real.sqrt_nonneg _) (neg_nonneg.2 hneg)).1 (by rw [neg_sq]; exact hP)]
    refine Subtype.ext ?_
    ext l
    fin_cases l
    exacts [by simp [p, toModel, flipMap, hk],
      by simp [p, toModel, flipMap, hk, (hz u).le],
      by simp [p, toModel, flipMap, h3, P, hk],
      by simpa [toModel] using h1]

end HandleCalculus.DiagramModels

end
