/-
The Kontsevich integral of descending strands in the plane `y = 0` does not depend on the height
of the box.
-/
import Canon.Lemmas.Kontsevich.PlanarStrandsProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The height of the box of descending strands

The strands of `TangleB.planarStrands` descend at constant speed through a box of height `h`.
Stretching the box multiplies the levels by a constant and divides the forms of the chords by
the same constant, so the iterated integrals of the forms over the decreasing sequences of
levels do not change: the Kontsevich integral of the strands is the same for every height.

## Main results

* `Kontsevich.levelForm_mul`: the forms of the chords in the box of height `h`.
* `Kontsevich.stringLinkIntegral.coefficient_planarStrands_height`: the coefficients do not
  depend on the height, in every degree.
* `Kontsevich.stringLinkIntegral.term_planarStrands_height`: nor does the Kontsevich integral.
-/

open Set MeasureTheory

open scoped Pointwise

noncomputable section

namespace Kontsevich

open TangleB

/-- The form of a chord at the level `h σ` of the box of height `h` is the form at the level `σ`
of the box of height one, divided by `h`. -/
theorem levelForm_mul {n : ℕ} (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ → ℝ) (i i' : Fin n) (σ : ℝ) :
    levelForm h x i i' (h * σ) = h⁻¹ * levelForm 1 x i i' σ := by
  unfold levelForm
  rw [mul_div_cancel_left₀ σ hh.ne', div_one, div_right_comm _ (-h), div_right_comm _ (-1 : ℝ)]
  field_simp

namespace stringLinkIntegral

variable {n : ℕ} {x : Fin n → ℝ → ℝ} (hx : IsStrandPositions x)

/-- The decreasing sequences of regular levels of the box of height `h` are the multiples by `h`
of those of the box of height one. -/
theorem smul_levels_planarStrands (h : ℝ) (hh : 0 < h) (d : ℕ) :
    h • {τ : Fin d → ℝ | StrictAnti τ ∧
        ∀ j, IsRegularLevel (planarStrands 1 one_pos x hx) (τ j)} =
      {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)} := by
  have hi : 0 < h⁻¹ := inv_pos.2 hh
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hh.ne']
  simp only [Set.mem_ofPred_eq, isRegularLevel_planarStrands, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨hanti, hreg⟩
    refine ⟨fun i j hij => ?_, fun j => ⟨?_, ?_⟩⟩
    · have h1 := hanti hij
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact lt_of_mul_lt_mul_left h1 hi.le
    · exact pos_of_mul_pos_right (hreg j).1 hi.le
    · have h1 := (hreg j).2
      rwa [inv_mul_lt_iff₀ hh, mul_one] at h1
  · rintro ⟨hanti, hreg⟩
    refine ⟨fun i j hij => ?_, fun j => ⟨mul_pos hi (hreg j).1, ?_⟩⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_lt_mul_of_pos_left (hanti hij) hi
    · rw [inv_mul_lt_iff₀ hh, mul_one]
      exact (hreg j).2

/-- **The coefficients do not depend on the height of the box.**  In every degree, a chord
diagram has the same coefficient in the Kontsevich integral of the strands of
`TangleB.planarStrands` for all heights of the box: the levels of the box of height `h` are `h`
times those of the box of height one, and the forms of the chords are divided by `h`. -/
theorem coefficient_planarStrands_height (h h' : ℝ) (hh : 0 < h) (hh' : 0 < h') (d : ℕ)
    (W : Fin n → List (Fin d × Bool)) :
    coefficient (planarStrands h hh x hx) d W = coefficient (planarStrands h' hh' x hx) d W := by
  have key : ∀ (h : ℝ) (hh : 0 < h), coefficient (planarStrands h hh x hx) d W =
      coefficient (planarStrands 1 one_pos x hx) d W := by
    intro h hh
    by_cases hW : ∃ c : Fin d → Fin n × Fin n, (∀ j, (c j).1 < (c j).2) ∧ W = chordsWord c
    · obtain ⟨c, hc, rfl⟩ := hW
      rw [coefficient_planarStrands_chordsWord h hh hx hc,
        coefficient_planarStrands_chordsWord 1 one_pos hx hc]
      congr 1
      have h1 := Measure.setIntegral_comp_smul_of_pos volume
        (fun τ : Fin d → ℝ => ∏ j, (levelForm h x (c j).1 (c j).2 (τ j) : ℂ))
        {τ : Fin d → ℝ | StrictAnti τ ∧
          ∀ j, IsRegularLevel (planarStrands 1 one_pos x hx) (τ j)} hh
      rw [smul_levels_planarStrands hx h hh d, Module.finrank_fin_fun, Complex.real_smul] at h1
      have h2 : ∀ σ : Fin d → ℝ, ∏ j, (levelForm h x (c j).1 (c j).2 ((h • σ) j) : ℂ) =
          ((h⁻¹ : ℝ) : ℂ) ^ d * ∏ j, (levelForm 1 x (c j).1 (c j).2 (σ j) : ℂ) := by
        intro σ
        simp only [Pi.smul_apply, smul_eq_mul, levelForm_mul h hh, Complex.ofReal_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [h2] at h1
      rw [integral_const_mul] at h1
      have h3 : (((h ^ d)⁻¹ : ℝ) : ℂ) = ((h⁻¹ : ℝ) : ℂ) ^ d := by
        push_cast
        rw [inv_pow]
      rw [h3] at h1
      exact (mul_left_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.2 (inv_ne_zero hh.ne')))
        h1).symm
    · simp only [not_exists, not_and] at hW
      rw [coefficient_planarStrands_eq_zero h hh hx fun c hc => hW c hc,
        coefficient_planarStrands_eq_zero 1 one_pos hx fun c hc => hW c hc]
  rw [key h hh, key h' hh']

/-- **The Kontsevich integral of descending strands does not depend on the height of the box.**
The strands of `TangleB.planarStrands` with the same positions in boxes of two heights have the
same Kontsevich integral, in every degree. -/
theorem term_planarStrands_height (h h' : ℝ) (hh : 0 < h) (hh' : 0 < h') :
    term (planarStrands h hh x hx) 0 = term (planarStrands h' hh' x hx) 0 := by
  rw [term_planarStrands, term_planarStrands]
  funext d
  unfold unframedTerm
  simp only [coefficient_planarStrands_height hx h h' hh hh']

end stringLinkIntegral

end Kontsevich

end
