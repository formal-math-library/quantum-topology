import Canon.Lemmas.Knot.RectSurface.Rail
import Canon.Published3.Knot.RectangularCurve

/-!
# Rails and rectangular diagrams

A rail of a closed curve in space (`Knot.SpineModel.Rail.IsRailOf`) divides its parameter into
intervals on which the curve runs alternately over a vertical and a horizontal line of the plane.
The official notion is a curve with a rectangular diagram (`Published3.IsRectangularCurve`).

The official notion also asks that the lines are different and that the vertical arcs pass over the
horizontal ones, conditions which the spine data with rails satisfy too.  A rail has, besides, a
nonzero speed along the arcs and a height that rises where a vertical arc begins and falls where one
ends.  With these conditions the two notions agree for differentiable curves.
-/

open Set Function
open Knot.SpineModel

namespace Published3.Links.RectangularCurve

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- If the product of a function with a number is strictly increasing, then the function is strictly
increasing or strictly decreasing. -/
private theorem strictMonoOn_or_strictAntiOn {f : ℝ → ℝ} {a : ℝ} {S : Set ℝ}
    (h : StrictMonoOn (fun u => a * f u) S) : StrictMonoOn f S ∨ StrictAntiOn f S := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact Or.inr fun u hu v hv huv => (mul_lt_mul_left_of_neg ha).1 (h hu hv huv)
  · exact Or.inl fun u hu v hv huv => by simpa using h hu hv huv
  · exact Or.inl fun u hu v hv huv => (mul_lt_mul_iff_right₀ ha).1 (h hu hv huv)

/-- A function that runs from `x` to another value `y` without turning back, with nonzero
derivative, has a derivative of the sign of `y - x`. -/
private theorem sub_mul_deriv_pos {f : ℝ → ℝ} {a b x y θ : ℝ}
    (h : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) (hx : f a = x) (hy : f b = y)
    (hxy : x ≠ y) (hθ : θ ∈ Ioo a b) (h0 : deriv f θ ≠ 0) : 0 < (y - x) * deriv f θ := by
  have hab : a ≤ b := (hθ.1.trans hθ.2).le
  have hd : derivWithin f (Icc a b) θ = deriv f θ :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)
  rcases h with h | h
  · have h1 : x < y := lt_of_le_of_ne
      (hx ▸ hy ▸ h.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab) hxy
    exact mul_pos (sub_pos.2 h1) (lt_of_le_of_ne (hd ▸ h.monotoneOn.derivWithin_nonneg) h0.symm)
  · have h1 : y < x := lt_of_le_of_ne
      (hx ▸ hy ▸ h.antitoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab) hxy.symm
    exact mul_pos_of_neg_of_neg (sub_neg.2 h1)
      (lt_of_le_of_ne (hd ▸ h.antitoneOn.derivWithin_nonpos) h0)

/-- A rectangular diagram has at least two vertical arcs. -/
private theorem one_lt {n : ℕ} {s t : ZMod n → ℝ} {τ : ℤ → ℝ}
    (h : IsRectangularCurve s t τ c) : 1 < n := by
  rcases n with - | - | n
  · simpa using h.corner_add 0
  · have h0 : τ (2 * 0) < τ (2 * 0 + 1) := h.strictMono (by omega)
    have h1 : c (τ (2 * 0)) 1 = t ((-1 : ℤ) : ZMod 1) :=
      (h.horizontal (-1)).1 _ ⟨h.strictMono.monotone (by omega), h.strictMono.monotone (by omega)⟩
    have h2 : c (τ (2 * 0 + 1)) 1 = t ((0 : ℤ) : ZMod 1) :=
      (h.horizontal 0).1 _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩
    have h3 : c (τ (2 * 0)) 1 = c (τ (2 * 0 + 1)) 1 := by
      rw [h1, h2]
      exact congrArg t (Subsingleton.elim (α := Fin 1) _ _)
    rcases (h.vertical 0).2 with hm | hm
    · exact absurd h3 (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0).ne
    · exact absurd h3 (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0).ne'
  · omega

/-- **Rails and rectangular diagrams.**  Let `c` be a differentiable closed curve, and let the lines
of `r` be different and the vertical arcs pass over the horizontal ones.  Then `r` is a rail of `c`
exactly when `c` has the rectangular diagram with the lines and the corners of `r`, runs along its
arcs with nonzero speed, rises where a vertical arc begins and falls where one ends. -/
theorem isRailOf_iff (hc : Differentiable ℝ c) (hp : Periodic c (2 * Real.pi))
    {s t : ZMod r.m → ℝ} (hX : ∀ q : ℤ, r.X q = s q) (hY : ∀ q : ℤ, r.Y q = t q)
    (hs : Injective s) (ht : Injective t)
    (hover : ∀ j k : ℤ, (j : ZMod r.m) ≠ k → (j : ZMod r.m) ≠ k + 1 →
      ∀ u ∈ r.vertI j, ∀ v ∈ r.horI k, c u 0 = c v 0 → c u 1 = c v 1 → c v 2 < c u 2) :
    r.IsRailOf c ↔ IsRectangularCurve s t r.τ c ∧
      (∀ q, ∀ θ ∈ Ioo (r.τ (2 * q)) (r.τ (2 * q + 1)), deriv c θ 1 ≠ 0) ∧
      (∀ q, ∀ θ ∈ Ioo (r.τ (2 * q + 1)) (r.τ (2 * q + 2)), deriv c θ 0 ≠ 0) ∧
      ∀ q, 0 < deriv c (r.τ (2 * q)) 2 ∧ deriv c (r.τ (2 * q + 1)) 2 < 0 := by
  constructor
  · intro h
    refine ⟨⟨hs, ht, hc.continuous, hp, h.strictMono, h.period,
      fun k => ⟨fun u hu => (h.vertical k u hu).trans (hX k),
        strictMonoOn_or_strictAntiOn (h.strictMonoOn_vertI hc k)⟩,
      fun k => ⟨fun u hu => (h.horizontal k u hu).trans (hY k),
        strictMonoOn_or_strictAntiOn (h.strictMonoOn_horI hc k)⟩, hover⟩,
      fun q θ hθ => right_ne_zero_of_mul (h.deriv_vertical q θ hθ).ne',
      fun q θ hθ => right_ne_zero_of_mul (h.deriv_horizontal q θ hθ).ne',
      fun q => ⟨h.up q, h.down q⟩⟩
  · rintro ⟨h, h1, h0, h2⟩
    have hone : (1 : ZMod r.m) ≠ 0 := by
      have : Fact (1 < r.m) := ⟨one_lt h⟩
      exact one_ne_zero
    have hd (i : Fin 3) (u : ℝ) : deriv (fun u => c u i) u = deriv c u i :=
      (Rail.hasDerivAt_coord (hc u) i).deriv
    refine ⟨zero_lt_one.trans (one_lt h), h.strictMono, h.corner_add, fun q => ?_, fun q => ?_,
      fun q θ hθ => ((h.vertical q).1 θ hθ).trans (hX q).symm,
      fun q θ hθ => ((h.horizontal q).1 θ hθ).trans (hY q).symm, fun q θ hθ => ?_,
      fun q θ hθ => ?_, fun q => (h2 q).1, fun q => (h2 q).2⟩
    · rw [hX, hX]
      simp
    · rw [hY, hY]
      simp
    · rw [← hd 1]
      refine sub_mul_deriv_pos (h.vertical q).2 ?_ ?_ ?_ hθ (by rw [hd]; exact h1 q θ hθ)
      · rw [hY]
        exact (h.horizontal (q - 1)).1 _ ⟨h.strictMono.monotone (by omega),
          h.strictMono.monotone (by omega)⟩
      · rw [hY]
        exact (h.horizontal q).1 _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩
      · rw [hY, hY]
        intro e
        exact hone (by simpa using ht e)
    · rw [← hd 0]
      refine sub_mul_deriv_pos (h.horizontal q).2 ?_ ?_ ?_ hθ (by rw [hd]; exact h0 q θ hθ)
      · rw [hX]
        exact (h.vertical q).1 _ ⟨h.strictMono.monotone (by omega), le_rfl⟩
      · rw [hX]
        exact (h.vertical (q + 1)).1 _ ⟨h.strictMono.monotone (by omega),
          h.strictMono.monotone (by omega)⟩
      · rw [hX, hX]
        intro e
        exact hone (by simpa using hs e)

end Published3.Links.RectangularCurve
