/-
Radial maps of the plane for the square norm.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Radial maps for the square norm

A map of the plane is corrected along the rays so that it keeps the square norm
`max |re| |im|`.  Corrected rotations turn the square about its centre and corrected diagonal
maps spread the middle of two of its sides over the whole sides.

## Main definitions

* `HandleCalculus.DiagramModels.squareNorm`: the square norm.
* `HandleCalculus.DiagramModels.normTo p w`: the multiple of `w` of the square norm of `p`.
* `HandleCalculus.DiagramModels.turn`, `HandleCalculus.DiagramModels.stretch`.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The square norm of the plane. -/
def squareNorm (q : ℂ) : ℝ := max |q.re| |q.im|

theorem squareNorm_nonneg (q : ℂ) : 0 ≤ squareNorm q :=
  le_max_of_le_left (abs_nonneg _)

theorem squareNorm_le_iff {q : ℂ} {r : ℝ} : squareNorm q ≤ r ↔ |q.re| ≤ r ∧ |q.im| ≤ r :=
  max_le_iff

theorem squareNorm_lt_iff {q : ℂ} {r : ℝ} : squareNorm q < r ↔ |q.re| < r ∧ |q.im| < r :=
  max_lt_iff

theorem squareNorm_eq_zero_iff {q : ℂ} : squareNorm q = 0 ↔ q = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := squareNorm_le_iff.1 h.le
    exact Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)
  · rintro rfl
    simp [squareNorm]

theorem squareNorm_pos_iff {q : ℂ} : 0 < squareNorm q ↔ q ≠ 0 :=
  (squareNorm_nonneg q).lt_iff_ne.trans (ne_comm.trans squareNorm_eq_zero_iff.not)

@[fun_prop]
theorem continuous_squareNorm : Continuous squareNorm :=
  (Complex.continuous_re.abs).max Complex.continuous_im.abs

theorem squareNorm_smul (r : ℝ) (q : ℂ) : squareNorm (r • q) = |r| * squareNorm q := by
  simp [squareNorm, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg r)]

theorem squareNorm_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (q : ℂ) :
    squareNorm (r • q) = r * squareNorm q := by
  rw [squareNorm_smul, abs_of_nonneg hr]

@[simp]
theorem squareNorm_neg (q : ℂ) : squareNorm (-q) = squareNorm q := by
  simp [squareNorm]

theorem squareNorm_eq_abs_re {q : ℂ} (h : |q.im| ≤ |q.re|) : squareNorm q = |q.re| :=
  max_eq_left h

theorem convex_squareNorm_lt (r : ℝ) : Convex ℝ {q : ℂ | squareNorm q < r} := by
  have : {q : ℂ | squareNorm q < r} = Complex.re ⁻¹' Ioo (-r) r ∩ Complex.im ⁻¹' Ioo (-r) r := by
    ext q
    simp [squareNorm_lt_iff, abs_lt]
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

theorem convex_squareNorm_le (r : ℝ) : Convex ℝ {q : ℂ | squareNorm q ≤ r} := by
  have : {q : ℂ | squareNorm q ≤ r} = Complex.re ⁻¹' Icc (-r) r ∩ Complex.im ⁻¹' Icc (-r) r := by
    ext q
    simp [squareNorm_le_iff, abs_le]
  rw [this]
  exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

theorem isClosed_squareNorm_le (r : ℝ) : IsClosed {q : ℂ | squareNorm q ≤ r} :=
  isClosed_le continuous_squareNorm continuous_const

theorem isOpen_squareNorm_lt (r : ℝ) : IsOpen {q : ℂ | squareNorm q < r} :=
  isOpen_lt continuous_squareNorm continuous_const

theorem isBounded_squareNorm_le (r : ℝ) : Bornology.IsBounded {q : ℂ | squareNorm q ≤ r} := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * r)).subset fun q hq => ?_
  obtain ⟨h1, h2⟩ := squareNorm_le_iff.1 (mem_ofPred_eq ▸ hq)
  have := Complex.norm_le_abs_re_add_abs_im q
  rw [mem_closedBall_zero_iff]
  linarith

theorem norm_le_two_mul_squareNorm (q : ℂ) : ‖q‖ ≤ 2 * squareNorm q := by
  have := Complex.norm_le_abs_re_add_abs_im q
  obtain ⟨h1, h2⟩ := squareNorm_le_iff.1 (le_refl (squareNorm q))
  linarith

/-- The multiple of `w` whose square norm is that of `p`. -/
def normTo (p w : ℂ) : ℂ := (squareNorm p / squareNorm w) • w

theorem squareNorm_normTo {p w : ℂ} (h : w = 0 → p = 0) :
    squareNorm (normTo p w) = squareNorm p := by
  by_cases hw : w = 0
  · subst hw
    simp [normTo, squareNorm_eq_zero_iff.2 (h rfl), squareNorm_eq_zero_iff]
  · rw [normTo, squareNorm_smul_of_nonneg (div_nonneg (squareNorm_nonneg _) (squareNorm_nonneg _)),
      div_mul_cancel₀ _ (squareNorm_pos_iff.2 hw).ne']

theorem normTo_of_eq {p w : ℂ} (h : squareNorm w = squareNorm p) : normTo p w = w := by
  by_cases hw : w = 0
  · simp [normTo, hw]
  · rw [normTo, h, div_self (h ▸ (squareNorm_pos_iff.2 hw).ne'), one_smul]

theorem normTo_congr {p p' : ℂ} (h : squareNorm p = squareNorm p') : normTo p = normTo p' := by
  funext w
  rw [normTo, normTo, h]

theorem normTo_smul {r : ℝ} (hr : 0 < r) (p w : ℂ) : normTo p (r • w) = normTo p w := by
  rw [normTo, normTo, squareNorm_smul_of_nonneg hr.le, smul_smul, div_mul_eq_div_div_swap]
  congr 1
  field_simp

/-- A continuous choice of a multiple of the square norm of `f a` is continuous. -/
theorem continuous_normTo {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, g a = 0 → f a = 0) :
    Continuous fun a => normTo (f a) (g a) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : g a = 0
  · have h0 : normTo (f a) (g a) = 0 := by simp [normTo, ha]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun b => 2 * squareNorm (f b)) (fun b => ?_) ?_
    · have := norm_le_two_mul_squareNorm (normTo (f b) (g b))
      rwa [squareNorm_normTo (h b)] at this
    · have := ((continuous_squareNorm.comp hf).const_mul 2).tendsto a
      simpa [h a ha, squareNorm] using this
  · have : squareNorm (g a) ≠ 0 := (squareNorm_pos_iff.2 ha).ne'
    unfold normTo
    exact ((continuous_squareNorm.comp hf).continuousAt.div
      (continuous_squareNorm.comp hg).continuousAt this).smul hg.continuousAt

/-- The rotation by the angle `s`, corrected to keep the square norm. -/
def turn (s : ℝ) (p : ℂ) : ℂ := normTo p (Complex.exp (s * Complex.I) * p)

theorem squareNorm_turn (s : ℝ) (p : ℂ) : squareNorm (turn s p) = squareNorm p :=
  squareNorm_normTo fun h => by simpa [Complex.exp_ne_zero] using h

theorem continuous_turn : Continuous fun a : ℝ × ℂ => turn a.1 a.2 :=
  continuous_normTo continuous_snd (by fun_prop) fun a h => by
    simpa [Complex.exp_ne_zero] using h

theorem turn_turn (s t : ℝ) (p : ℂ) : turn s (turn t p) = turn (s + t) p := by
  by_cases hp : p = 0
  · simp [turn, normTo, hp]
  · have hw : Complex.exp (t * Complex.I) * p ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hp
    have hr : 0 < squareNorm p / squareNorm (Complex.exp (t * Complex.I) * p) :=
      div_pos (squareNorm_pos_iff.2 hp) (squareNorm_pos_iff.2 hw)
    rw [turn, normTo_congr (squareNorm_turn t p), turn,
      show normTo p (Complex.exp (t * Complex.I) * p) = (squareNorm p /
        squareNorm (Complex.exp (t * Complex.I) * p)) • (Complex.exp (t * Complex.I) * p) from rfl,
      mul_smul_comm, normTo_smul hr, turn, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf

theorem turn_zero (p : ℂ) : turn 0 p = p := by
  simpa [turn] using normTo_of_eq (p := p) (w := p) rfl

theorem turn_pi_div_two (p : ℂ) : turn (π / 2) p = Complex.I * p := by
  rw [turn, show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; rfl,
    Complex.exp_pi_div_two_mul_I]
  exact normTo_of_eq (by simp [squareNorm, max_comm])

theorem turn_neg_pi_div_two (p : ℂ) : turn (-(π / 2)) p = -(Complex.I * p) := by
  rw [turn, show ((-(π / 2) : ℝ) : ℂ) * Complex.I = -(π / 2 * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_mul]
  exact normTo_of_eq (by simp [squareNorm, max_comm])

theorem turn_pi (p : ℂ) : turn π p = -p := by
  rw [turn, Complex.exp_pi_mul_I, neg_one_mul]
  exact normTo_of_eq (squareNorm_neg p)

/-- The diagonal map with the factor `k` on the imaginary part, corrected to keep the square
norm. -/
def stretch (k : ℝ) (p : ℂ) : ℂ := normTo p ⟨p.re, k * p.im⟩

theorem diagonal_eq_zero {k : ℝ} (hk : k ≠ 0) {p : ℂ} (h : (⟨p.re, k * p.im⟩ : ℂ) = 0) : p = 0 := by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  exact Complex.ext h1 ((mul_eq_zero.1 h2).resolve_left hk)

theorem squareNorm_stretch {k : ℝ} (hk : k ≠ 0) (p : ℂ) :
    squareNorm (stretch k p) = squareNorm p :=
  squareNorm_normTo (diagonal_eq_zero hk)

theorem continuous_stretch {k : ℝ} (hk : k ≠ 0) : Continuous (stretch k) := by
  refine continuous_normTo continuous_id ?_ fun p => diagonal_eq_zero hk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im))

theorem stretch_stretch {k l : ℝ} (hk : k ≠ 0) (p : ℂ) :
    stretch l (stretch k p) = stretch (l * k) p := by
  by_cases hp : p = 0
  · subst hp
    apply Complex.ext <;> simp [stretch, normTo]
  · have hw : (⟨p.re, k * p.im⟩ : ℂ) ≠ 0 := fun h => hp (diagonal_eq_zero hk h)
    have hr : 0 < squareNorm p / squareNorm (⟨p.re, k * p.im⟩ : ℂ) :=
      div_pos (squareNorm_pos_iff.2 hp) (squareNorm_pos_iff.2 hw)
    have e : (⟨(stretch k p).re, l * (stretch k p).im⟩ : ℂ) =
        (squareNorm p / squareNorm (⟨p.re, k * p.im⟩ : ℂ)) • (⟨p.re, l * k * p.im⟩ : ℂ) := by
      apply Complex.ext <;> simp [stretch, normTo]
      ring
    rw [stretch, normTo_congr (squareNorm_stretch hk p), e, normTo_smul hr, stretch]

theorem stretch_one (p : ℂ) : stretch 1 p = p := by
  have : (⟨p.re, 1 * p.im⟩ : ℂ) = p := by simp
  rw [stretch, this]
  exact normTo_of_eq rfl

/-- The middle of the right side is spread linearly. -/
theorem stretch_two_right {y : ℝ} (hy : |y| ≤ 1 / 2) :
    stretch 2 (⟨1, y⟩ : ℂ) = ⟨1, 2 * y⟩ := by
  refine normTo_of_eq ?_
  rw [squareNorm_eq_abs_re (q := (⟨1, 2 * y⟩ : ℂ)) (by simp [abs_mul]; linarith),
    squareNorm_eq_abs_re (q := (⟨1, y⟩ : ℂ)) (by simp; linarith)]

end HandleCalculus.DiagramModels

end
