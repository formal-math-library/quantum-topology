/-
The cyclic order of the projective line through determinants.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The cyclic order of the projective line by determinants

A tuple of lines of the plane is positively ordered exactly when it has representing vectors whose
determinants, in the order of the indices, are all negative.  So `SL₂(ℝ)` keeps the cyclic order.

## Main statements

* `GarsideBaxter.Anosov.isInPositiveOrder_iff_exists_angle`: the cyclic order by angles.
* `GarsideBaxter.Anosov.isInPositiveOrder_iff`: the criterion.
* `GarsideBaxter.Anosov.isInPositiveOrder_comp`,
  `GarsideBaxter.Anosov.isInPositiveOrder_cons_last`: subtuples, and rotation of the indices.
-/

open Matrix FockGoncharov Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.Anosov

/-- The area spanned by two vectors of the plane. -/
def crossValue (v w : Fin 2 → ℝ) : ℝ :=
  v 0 * w 1 - v 1 * w 0

/-- A matrix multiplies the area by its determinant. -/
theorem crossValue_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    crossValue (M *ᵥ v) (M *ᵥ w) = M.det * crossValue v w := by
  simp [crossValue, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- A non-zero vector of the plane in polar coordinates. -/
theorem exists_eq_smul_sin_cos {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    ∃ r φ : ℝ, 0 < r ∧ w 0 = r * Real.sin φ ∧ w 1 = r * Real.cos φ := by
  have hz : (⟨w 1, w 0⟩ : ℂ) ≠ 0 := fun h => hw <| funext fun i => by
    fin_cases i
    · exact congrArg Complex.im h
    · exact congrArg Complex.re h
  refine ⟨_, Complex.arg ⟨w 1, w 0⟩, norm_pos_iff.2 hz,
    (Complex.norm_mul_sin_arg ⟨w 1, w 0⟩).symm, (Complex.norm_mul_cos_arg ⟨w 1, w 0⟩).symm⟩

/-- Cyclic order by angles, the form in which proofs use the definition. -/
theorem isInPositiveOrder_iff_exists_angle {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} :
    IsInPositiveOrder x ↔ ∃ θ : Fin n → ℝ, StrictMono θ ∧
      (∀ i j, θ j < θ i + Real.pi) ∧ ∀ i, x i = circlePoint (θ i) :=
  Iff.rfl

/-- **Cyclic order by determinants.** -/
theorem isInPositiveOrder_iff {n : ℕ} (x : Fin n → ℙ ℝ (Fin 2 → ℝ)) :
    IsInPositiveOrder x ↔ ∃ w : Fin n → Fin 2 → ℝ, (∀ i, ∃ h, x i = mk ℝ (w i) h) ∧
      ∀ i j, i < j → crossValue (w i) (w j) < 0 := by
  rw [isInPositiveOrder_iff_exists_angle]
  constructor
  · rintro ⟨θ, hθ, hspan, hx⟩
    refine ⟨fun i => ![Real.sin (θ i), Real.cos (θ i)], fun i => ⟨_, hx i⟩, fun i j hij => ?_⟩
    have h : 0 < Real.sin (θ j - θ i) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (hθ hij)) (by linarith [hspan i j])
    rw [Real.sin_sub] at h
    simp [crossValue]
    linarith
  · rintro ⟨w, hw, hdet⟩
    rcases n with _ | n
    · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    choose hne hx using hw
    obtain ⟨r, φ, hr, h0, h1⟩ := exists_eq_smul_sin_cos (hne 0)
    set a : Fin (n + 1) → ℝ := fun i => w i 0 * Real.sin φ + w i 1 * Real.cos φ with ha
    set b : Fin (n + 1) → ℝ := fun i => w i 0 * Real.cos φ - w i 1 * Real.sin φ with hb
    have hpos : ∀ i, i ≠ 0 → 0 < b i := fun i hi => by
      have h := hdet 0 i (Fin.pos_iff_ne_zero.2 hi)
      rw [crossValue, h0, h1] at h
      simp only [hb]
      nlinarith
    have hcross : ∀ i j, crossValue (w i) (w j) = b i * a j - a i * b j := fun i j => by
      simp only [crossValue, ha, hb]
      linear_combination (w i 1 * w j 0 - w i 0 * w j 1) * Real.sin_sq_add_cos_sq φ
    let θ : Fin (n + 1) → ℝ := fun i =>
      if i = 0 then φ else φ + Real.pi / 2 - Real.arctan (a i / b i)
    have hlo : ∀ i, φ ≤ θ i ∧ θ i < φ + Real.pi := fun i => by
      by_cases hi : i = 0
      · simp [θ, hi, Real.pi_pos]
      · simp only [θ, if_neg hi]
        constructor <;>
          linarith [Real.arctan_lt_pi_div_two (a i / b i),
            Real.neg_pi_div_two_lt_arctan (a i / b i)]
    refine ⟨θ, fun i j hij => ?_, fun i j => by linarith [(hlo i).1, (hlo j).2], fun i => ?_⟩
    · have hj : j ≠ 0 := (Fin.pos_iff_ne_zero).1 (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp only [θ, if_neg hj]
      by_cases hi : i = 0
      · rw [if_pos hi]
        linarith [Real.arctan_lt_pi_div_two (a j / b j)]
      · rw [if_neg hi]
        have h : a j / b j < a i / b i := by
          rw [div_lt_div_iff₀ (hpos j hj) (hpos i hi)]
          linarith [hdet i j hij, hcross i j]
        linarith [Real.arctan_strictMono h]
    · rw [hx i, circlePoint, mk_eq_mk_iff']
      by_cases hi : i = 0
      · subst hi
        refine ⟨r, funext fun k => ?_⟩
        fin_cases k <;> simp [θ, h0, h1]
      · refine ⟨b i * Real.sqrt (1 + (a i / b i) ^ 2), funext fun k => ?_⟩
        have hb0 := (hpos i hi).ne'
        have hs : (0 : ℝ) < Real.sqrt (1 + (a i / b i) ^ 2) := Real.sqrt_pos.2 (by positivity)
        have e : Real.sin (θ i) = Real.sin φ * (a i / b i / Real.sqrt (1 + (a i / b i) ^ 2)) +
            Real.cos φ * (1 / Real.sqrt (1 + (a i / b i) ^ 2)) ∧
            Real.cos (θ i) = Real.cos φ * (a i / b i / Real.sqrt (1 + (a i / b i) ^ 2)) -
            Real.sin φ * (1 / Real.sqrt (1 + (a i / b i) ^ 2)) := by
          simp only [θ, if_neg hi, ← Real.sin_arctan, ← Real.cos_arctan]
          rw [show φ + Real.pi / 2 - Real.arctan (a i / b i) =
            (φ - Real.arctan (a i / b i)) + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
            Real.cos_add_pi_div_two, Real.cos_sub, Real.sin_sub]
          constructor <;> ring
        fin_cases k <;> simp [e.1, e.2] <;> field_simp <;> simp only [ha, hb]
        · linear_combination (w i 0) * Real.sin_sq_add_cos_sq φ
        · linear_combination (w i 1) * Real.sin_sq_add_cos_sq φ

/-- `SL₂(ℝ)` keeps the cyclic order. -/
theorem IsInPositiveOrder.smul {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) (M : SL(2, ℝ)) : IsInPositiveOrder fun i => M • x i := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  refine (isInPositiveOrder_iff _).2 ⟨fun i => (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w i,
    fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨h, e⟩ := hw i
    exact ⟨_, by rw [e]; rfl⟩
  · rw [crossValue_mulVec, M.2, one_mul]
    exact hdet i j hij

/-- A subtuple of a positively ordered tuple is positively ordered. -/
theorem isInPositiveOrder_comp {n k : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) {f : Fin k → Fin n} (hf : StrictMono f) :
    IsInPositiveOrder (x ∘ f) := by
  obtain ⟨θ, hθ, hspan, hθx⟩ := isInPositiveOrder_iff_exists_angle.1 hx
  exact isInPositiveOrder_iff_exists_angle.2 ⟨θ ∘ f, hθ.comp hf, fun i j => hspan _ _,
    fun i => hθx _⟩

/-- The cyclic order passes from `x₀, …, xₙ` to `xₙ, x₀, …`. -/
theorem isInPositiveOrder_cons_last {n : ℕ} {x : Fin (n + 1) → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) :
    IsInPositiveOrder (Fin.cons (x (Fin.last n)) (x ∘ Fin.castSucc) : Fin (n + 1) → _) := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  refine (isInPositiveOrder_iff _).2
    ⟨Fin.cons (-w (Fin.last n)) (w ∘ Fin.castSucc), fun i => ?_, fun i j hij => ?_⟩
  · cases i using Fin.cases with
    | zero =>
      obtain ⟨h, e⟩ := hw (Fin.last n)
      exact ⟨neg_ne_zero.2 h, e.trans ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by simp⟩)⟩
    | succ i => simpa using hw i.castSucc
  · cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have h := hdet j.castSucc (Fin.last n) (Fin.castSucc_lt_last j)
        simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, crossValue, Pi.neg_apply]
        simp only [crossValue] at h
        linarith
      | succ i => exact hdet _ _ (by simpa using hij)

/-- The cyclic order passes from `a, x₀, …, xₙ` to `x₀, …, xₙ, a`. -/
theorem isInPositiveOrder_snoc_of_cons {n : ℕ} {a : ℙ ℝ (Fin 2 → ℝ)}
    {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder (Fin.cons a x : Fin (n + 1) → _)) :
    IsInPositiveOrder (Fin.snoc x a : Fin (n + 1) → _) := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff _).1 hx
  refine (isInPositiveOrder_iff _).2
    ⟨Fin.snoc (w ∘ Fin.succ) (-w 0), fun i => ?_, fun i j hij => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      obtain ⟨h, e⟩ := hw 0
      exact ⟨by simpa using h, by
        simpa using e.trans ((mk_eq_mk_iff' ℝ _ _ h (neg_ne_zero.2 h)).2 ⟨-1, by simp⟩)⟩
    | cast i => simpa using hw i.succ
  · cases i using Fin.lastCases with
    | last => exact absurd hij (not_lt.2 (Fin.le_last j))
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have h := hdet 0 i.succ (Fin.succ_pos i)
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply, crossValue,
          Pi.neg_apply] at h ⊢
        linarith
      | cast j => simpa using hdet i.succ j.succ (by simpa using hij)

end GarsideBaxter.Anosov
