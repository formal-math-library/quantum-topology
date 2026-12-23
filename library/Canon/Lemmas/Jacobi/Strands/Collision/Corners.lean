/-
Segments near the corners of the spaces of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Associator

/-!
# Segments near the corners

Feet that increase along the first axis stay distinct on the triangle of three of them.  A family
of feet with far lines on which every piece either meets two rates or moves radially has trivial
holonomy in the limit.

## Main results

* `Jacobi.Strands.injective_axisFeet_triangle`
* `Jacobi.Strands.pieceDensity_eq_zero_of_radial`
* `Jacobi.Strands.termTendsto_one_of_far`
-/

open MeasureTheory Set Filter Function
open scoped Topology Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ}

/-- Increasing feet on the axis stay distinct on the triangle of three of them. -/
theorem injective_axisFeet_triangle {x y z : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hz : StrictMono z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Injective (axisFeet x + a • (axisFeet y - axisFeet x) + b • (axisFeet z - axisFeet x)) := by
  have hw : StrictMono fun i => x i + a * (y i - x i) + b * (z i - x i) := by
    intro i j hij
    have e : ∀ k, x k + a * (y k - x k) + b * (z k - x k) =
        (1 - a - b) * x k + a * y k + b * z k := fun k => by ring
    simp only [e]
    have h1 := mul_le_mul_of_nonneg_left (hy hij).le ha
    have h2 := mul_le_mul_of_nonneg_left (hz hij).le hb
    rcases hab.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left (hx hij) (show 0 < 1 - a - b by linarith)
      linarith
    · rcases ha.lt_or_eq with h' | h'
      · have := mul_lt_mul_of_pos_left (hy hij) h'
        rw [show 1 - a - b = 0 by linarith, zero_mul, zero_mul]
        linarith
      · have := mul_lt_mul_of_pos_left (hz hij) (show 0 < b by linarith)
        rw [show 1 - a - b = 0 by linarith, zero_mul, zero_mul]
        linarith
  intro i j hij
  refine hw.injective ?_
  have e := congrFun hij 0
  simpa [axisFeet] using e

/-- A piece whose lines move by one homothety, a translation and a shift of the parameter has
weight zero. -/
theorem pieceDensity_eq_zero_of_radial {p v q : Feet n} (P : Piece n) {μ c₀ : ℝ} {c : Fin 2 → ℝ}
    (hp : ∀ l j, p (P.col l) j = q (P.col l) j + c₀ * (μ * q (P.col l) j) + c j)
    (hv : ∀ l j, v (P.col l) j = μ * q (P.col l) j) :
    pieceDensity p v P = 0 := by
  set p₁ : Feet n := fun i j => q i j + c₀ * (μ * q i j) + c j
  set v₁ : Feet n := fun i j => μ * q i j
  have h : IsAffineMove q v₁ p₁ v₁ 1 1 c₀ c 0 := by
    constructor <;> simp [p₁, v₁, add_assoc]
  rw [(pieceDensity_congr (p' := p₁) (v' := v₁) P (fun l => funext (hp l))
    fun l => funext (hv l)).1]
  refine funext fun u => (h.indicator_weightDensity_eq u).trans ?_
  rw [admissibleSlopes_radial (μ := μ) fun i j => rfl, indicator_empty]
  rfl

/-- **Far lines with trivial holonomy.** -/
theorem termTendsto_one_of_far (p v q : Feet n) {A B : ℝ → ℝ} {a b : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hrad : ∀ P : Piece n, (∀ k k', q (P.col k) = q (P.col k')) →
      ∀ c : ℝ, pieceDensity (p + c • q) v P = 0) :
    TermTendsto (fun c : ℝ => holonomy (p + c • q) v (A c) (B c)) atTop 1 := by
  refine termTendsto_of_tendsto (p := fun c => p + c • q) (v := fun _ => v)
    (fun L => if L = [] then 1 else 0) (fun L => ?_) fun d => ?_
  · match L with
    | [] => simp [iterated_nil]
    | P :: M =>
      rw [if_neg (List.cons_ne_nil P M)]
      by_cases hfar : ∃ k k', q (P.col k) ≠ q (P.col k')
      · exact tendsto_iterated_far (a := a - 1) (b := b + 1) p q v
          (hA.eventually (Ici_mem_nhds (by linarith)))
          (hB.eventually (Iic_mem_nhds (by linarith))) ⟨P, List.mem_cons_self .., hfar⟩
      · push Not at hfar
        exact tendsto_const_nhds.congr' (.of_forall fun c =>
          (iterated_eq_zero_of_mem (List.mem_cons_self ..) (hrad P hfar c) _ _).symm)
  · rw [GradedCompletion.component_one]
    rcases eq_or_ne d 0 with rfl | hd
    · rw [if_pos rfl, Finset.sum_eq_single ([] : List (Piece n))]
      · simp
      · intro L _ hne
        rw [if_neg hne, zero_smul]
      · simp
    · rw [if_neg hd]
      refine (Finset.sum_eq_zero fun L hL => ?_).symm
      rw [if_neg, zero_smul]
      rintro rfl
      simp at hL
      exact hd hL.symm

end Jacobi.Strands

end
