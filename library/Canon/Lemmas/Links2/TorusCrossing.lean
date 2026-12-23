/-
Crossing charts of the circles of a grid on the torus of two angles.
-/
import Canon.Lemmas.Links2.TorusArcs
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Crossing charts of the circles of a grid on a torus

Around every common point of two of the `2n` circles over the division points of the two
coordinates, the torus of two angles has a chart onto the unit disc in which the circles are the
real and the imaginary axis.

## Main results

* `Published2.TorusArcs.exists_isCrossingChart`: such a chart on a surface onto which the torus is
  embedded.
-/

namespace Published2.TorusArcs

open HeegaardFloer Real Set Topology Metric

/-- Around every common point of two of the circles the torus has a chart onto the unit disc whose
inverse turns the two angles by at most `π / n`. -/
theorem exists_chart {n : ℕ} (hn : n ≠ 0) (i j : ℝ) : ∃ c : OpenPartialHomeomorph AngleTorus ℂ,
    c.target = ball 0 1 ∧ ∀ z, c.symm z = AngleTorus.mk (Circle.exp (2 * π * (i + z.re / 2) / n))
      (Circle.exp (2 * π * (j + z.im / 2) / n)) := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)
  have hπ : ((π / n : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  let p := AngleTorus.mk (Circle.exp (2 * π * i / n)) (Circle.exp (2 * π * j / n))
  let e : OpenPartialHomeomorph AngleTorus ℂ :=
    (AngleTorus.chart p).transHomeomorph (Homeomorph.mulLeft₀ _ hπ).symm
  have he : ∀ z, e.symm z = AngleTorus.mk (Circle.exp (2 * π * (i + z.re / 2) / n))
      (Circle.exp (2 * π * (j + z.im / 2) / n)) := fun z => by
    change (AngleTorus.chart p).symm ((π / n : ℝ) * z) = _
    rw [AngleTorus.chart_symm_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    change AngleTorus.mk (Circle.exp (2 * π * i / n) * _) (Circle.exp (2 * π * j / n) * _) = _
    rw [← Circle.exp_add, ← Circle.exp_add]
    congr 2 <;> ring
  have ht : ball 0 1 ⊆ e.target := fun z hz => by
    have h : ∀ x : ℝ, |x| ≤ ‖z‖ → π / n * x ∈ Ioo (-π) π := fun x hx => by
      have h₁ := abs_lt.1 (hx.trans_lt (mem_ball_zero_iff.1 hz))
      have h₂ : π / n ≤ π := div_le_self pi_pos.le hn₁
      have h₃ : 0 < π / n := by positivity
      constructor <;> nlinarith [h₁.1, h₁.2]
    change ((π / n : ℝ) * z).re ∈ Ioo (-π) π ∧ ((π / n : ℝ) * z).im ∈ Ioo (-π) π
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨h _ (Complex.abs_re_le_norm z), h _ (Complex.abs_im_le_norm z)⟩
  refine ⟨(e.symm.restrOpen (ball 0 1) isOpen_ball).symm, ?_, fun z => he z⟩
  exact inter_eq_right.2 ht

/-- Near the division point `j` there is no other division point. -/
theorem exists_exp_eq_iff {n : ℕ} (j : Fin n) {x : ℝ} (hx : |x| < 1) :
    (∃ k : Fin n, Circle.exp (2 * π * k / n) = Circle.exp (2 * π * (j + x / 2) / n)) ↔ x = 0 := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨m, hm⟩ := (exp_eq_exp_iff j.pos.ne').1 h
    have h₁ : x = ((2 * ((k : ℕ) - (j : ℕ) - m * n) : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [h₁, ← Int.cast_abs] at hx
    have h₂ : |(2 * ((k : ℕ) - (j : ℕ) - m * n) : ℤ)| < 1 := by exact_mod_cast hx
    rw [h₁, Int.abs_lt_one_iff.1 h₂, Int.cast_zero]
  · rintro rfl
    exact ⟨j, by simp⟩

/-- On a surface `S` onto which the torus is embedded, the images `A` and `B` of the circles over
the division points of the second and of the first coordinate have a crossing chart at each common
point, whose inverse turns the two angles by at most `π / n`. -/
theorem exists_isCrossingChart {M : Type*} [TopologicalSpace M] {n : ℕ} (i j : Fin n)
    {ι : AngleTorus → M} (hι : IsEmbedding ι) {S A B : Set M} (hS : range ι = S)
    (hA : ∀ q, ι q ∈ A ↔ ∃ k : Fin n, Circle.exp (2 * π * k / n) = q.2)
    (hB : ∀ q, ι q ∈ B ↔ ∃ k : Fin n, Circle.exp (2 * π * k / n) = q.1) :
    ∃ c, Manifold3.IsCrossingChart S A B
        (ι (AngleTorus.mk (Circle.exp (2 * π * i / n)) (Circle.exp (2 * π * j / n)))) c ∧
      ∀ z, (c.symm z : M) = ι (AngleTorus.mk (Circle.exp (2 * π * (i + z.re / 2) / n))
        (Circle.exp (2 * π * (j + z.im / 2) / n))) := by
  obtain ⟨c, hc, hc'⟩ := exists_chart i.pos.ne' i j
  subst hS
  refine ⟨hι.toHomeomorph.symm.transOpenPartialHomeomorph c, ⟨hc, ?_, fun z hz => ?_⟩,
    fun z => congrArg ι (hc' z)⟩
  · change ι (c.symm 0) = _
    rw [hc']
    simp
  · have h := fun x hx => lt_of_le_of_lt (b := ‖z‖) (a := |x|) hx (mem_ball_zero_iff.1 hz)
    change (ι (c.symm z) ∈ A ↔ _) ∧ (ι (c.symm z) ∈ B ↔ _)
    rw [hA, hB, hc']
    exact ⟨exists_exp_eq_iff j (h _ (Complex.abs_im_le_norm z)),
      exists_exp_eq_iff i (h _ (Complex.abs_re_le_norm z))⟩

end Published2.TorusArcs
