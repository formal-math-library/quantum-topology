/-
The holonomy of moving lines along the polygon of a word.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Jacobi.Ring.Family
import Canon.Lemmas.Jacobi.Ring.SumTerm
import Canon.Lemmas.Jacobi.Strands.BraidWord.Cable

/-!
# The holonomy of moving lines along the polygon of a word

The series of a family of densities on the pieces over an interval has the iterated integrals as
coefficients, and consecutive intervals multiply.  Suppose that on each interval where the lines
follow one straight segment of feet in a fixed frame the integrals are those of the segment.  Then
over an interval where they follow the polygon of a word the series is the cabled holonomy of the
word, and an interval with no integral adds nothing.

## Main definitions

* `Jacobi.ThinRing.pieceSeries`: the series of a family of densities over an interval.
* `Jacobi.ThinRing.frameFeet`: feet in a frame of the plane across the lines.
* `Jacobi.ThinRing.IsSegmentwise`: the integrals on straight parts are those of segments.

## Main results

* `Jacobi.ThinRing.pieceSeries_mul`
* `Jacobi.ThinRing.pieceSeries_turnPath`
* `Jacobi.ThinRing.pieceSeries_window`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.ThinRing

open Strands Braid BraidGroup

variable {n : ℕ} {X : Piece n → Type*} [∀ P, MeasureSpace (X P)] (g π : ∀ P, X P → ℝ)

theorem pieceTerm_mem (a b : ℝ) (d : ℕ) :
    pieceTerm g π a b d ∈ TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval) d := by
  refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ ?_
  rw [Set.Finite.mem_toFinset] at hL
  rw [← show (L.map Piece.degree).sum = d from hL]
  exact SetLike.list_prod_map_mem_graded L _ _ fun P _ => P.value_mem

/-- The series of a family of densities on the pieces over an interval of parameters. -/
def pieceSeries (a b : ℝ) : StrandSeries n :=
  ⟨PowerSeries.mk fun d => pieceTerm g π a b d, fun d => by
    rw [PowerSeries.coeff_mk]
    exact pieceTerm_mem g π a b d⟩

/-- The terms of the series. -/
theorem component_pieceSeries (a b : ℝ) (d : ℕ) :
    GradedCompletion.component _ d (pieceSeries g π a b) = pieceTerm g π a b d := by
  change PowerSeries.coeff d (PowerSeries.mk fun d => pieceTerm g π a b d) = _
  rw [PowerSeries.coeff_mk]

variable {g π}

/-- **Consecutive intervals multiply.** -/
theorem pieceSeries_mul (h : IsDensityFamily g π) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    pieceSeries g π a c * pieceSeries g π c b = pieceSeries g π a b :=
  GradedCompletion.ext fun d => by
    rw [GradedCompletion.component_mul]
    simp only [component_pieceSeries]
    exact sum_antidiagonal_iterated_mul h hac hcb d

/-- Equal integrals give the holonomy. -/
theorem pieceSeries_eq_holonomy {a b a' b' : ℝ} {p v : Feet n}
    (h : ∀ L, iterated g π L a b = iterated (pieceDensity p v) (pieceParameter p v) L a' b') :
    pieceSeries g π a b = holonomy p v a' b' :=
  GradedCompletion.ext fun d => by
    rw [component_pieceSeries, component_holonomy, pieceTerm, holonomyTerm]
    exact Finset.sum_congr rfl fun L _ => by rw [h L]

/-- An interval where the integral of every list with an entry vanishes adds nothing. -/
theorem pieceSeries_eq_one {a b : ℝ} (h : ∀ P L, iterated g π (P :: L) a b = 0) :
    pieceSeries g π a b = 1 := by
  rw [← holonomy_self (0 : Feet n) 0 0]
  refine pieceSeries_eq_holonomy fun L => ?_
  cases L with
  | nil => rfl
  | cons P L => rw [h, iterated_cons_eq_zero _ _ le_rfl]

/-- A point across the lines from its two coordinates in a frame. -/
def frameFeet (e₁ e₂ : Space) (x : Fin 2 → ℝ) : Space := x 0 • e₁ + x 1 • e₂

variable (g π) in
/-- On the intervals in `W` where the lines follow a segment of feet in the frame, with an
increasing share, the integrals are those of the segment. -/
def IsSegmentwise (A : Fin n → ℝ → Space) (e₁ e₂ : Space) (W : Set ℝ) : Prop :=
  ∀ (P Q : Feet n) (a b : ℝ) (lam : ℝ → ℝ), a < b → Icc a b ⊆ W → ContinuousOn lam (Icc a b) →
    DifferentiableOn ℝ lam (Ioo a b) → StrictMonoOn lam (Icc a b) → lam a = 0 → lam b = 1 →
    (∀ u ∈ Ioo a b, ∀ k, A k u = frameFeet e₁ e₂ (P k + lam u • (Q k - P k))) →
    ∀ L, iterated g π L a b = iterated (pieceDensity P (Q - P)) (pieceParameter P (Q - P)) L 0 1

/-- The smooth transition in an affine parameter that runs over `[0, 1]`. -/
theorem strictMonoOn_transition {a b : ℝ} (hab : a < b) :
    StrictMonoOn (fun u => Real.smoothTransition ((u - a) / (b - a))) (Icc a b) :=
  fun x hx y hy hxy => Real.smoothTransition_lt_of_lt
    (div_nonneg (by linarith [hx.1]) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith [hy.2])
    (div_lt_div_of_pos_right (by linarith) (by linarith))

variable {A : Fin n → ℝ → Space} {e₁ e₂ : Space} {W : Set ℝ}

/-- The series over a straight part. -/
theorem pieceSeries_transition (hseg : IsSegmentwise g π A e₁ e₂ W) {a b : ℝ} (hab : a < b)
    (hW : Icc a b ⊆ W) (P Q : Feet n)
    (hA : ∀ u ∈ Ioo a b, ∀ k, A k u =
      frameFeet e₁ e₂ (P k + Real.smoothTransition ((u - a) / (b - a)) • (Q k - P k))) :
    pieceSeries g π a b = segment P Q := by
  have hsm : ContDiff ℝ 1 fun u => Real.smoothTransition ((u - a) / (b - a)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine pieceSeries_eq_holonomy (hseg P Q a b _ hab hW hsm.continuous.continuousOn
    (hsm.differentiable one_ne_zero).differentiableOn (strictMonoOn_transition hab) ?_ ?_ hA)
  · simp
  · simp [div_self (sub_pos.2 hab).ne']

/-- The feet of a point of the plane. -/
theorem feet_eq_of_re_im (z v : ℂ) (r : ℝ) :
    ![(z + r • (v - z)).re, (z + r • (v - z)).im] =
      ![z.re, z.im] + r • (![v.re, v.im] - ![z.re, z.im]) := by
  ext j
  fin_cases j <;> simp

/-- **Along the polygon of a word the series is the holonomy of the word.** -/
theorem pieceSeries_turnPath (h : IsDensityFamily g π) (hseg : IsSegmentwise g π A e₁ e₂ W)
    {s : ℝ} (hs : 0 < s) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : Fin n → Fin n) (α : ℝ),
      Icc α (α + s * w.length) ⊆ W →
      (∀ u ∈ Icc α (α + s * w.length), ∀ k, A k u = frameFeet e₁ e₂
        ![(Polygon.turnPath w (e k) ((u - α) / s)).re,
          (Polygon.turnPath w (e k) ((u - α) / s)).im]) →
      pieceSeries g π α (α + s * w.length) = cable (fun k => some (e k)) (halfTurnWord n w)
  | [], e, α, _, _ => by
    rw [List.length_nil, Nat.cast_zero, mul_zero, add_zero, halfTurnWord, map_one]
    exact pieceSeries_eq_one fun P L => iterated_cons_eq_zero _ _ le_rfl
  | l :: w, e, α, hW, hA => by
    have hlen : α + s * ((l :: w).length : ℝ) = α + s + s * w.length := by
      rw [List.length_cons, Nat.cast_succ]
      ring
    rw [hlen] at hA hW ⊢
    have hw0 : (0 : ℝ) ≤ s * w.length := by positivity
    have hfirst : pieceSeries g π α (α + s / 2) =
        segment (lineFeet n ∘ e) (turnFeet n l ∘ e) := by
      refine pieceSeries_transition hseg (by linarith)
        ((Icc_subset_Icc le_rfl (by linarith)).trans hW) _ _ fun u hu k => ?_
      have hshare : (u - α) / (α + s / 2 - α) = 2 * ((u - α) / s) := by
        rw [add_sub_cancel_left]; field_simp
      have hhalf : 2 * ((u - α) / s) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hs]; linarith [hu.2]
      rw [hA u ⟨hu.1.le, by linarith [hu.2]⟩ k, Polygon.turnPath_cons_of_le l w _ (by linarith),
        Polygon.turnStep_of_le_half l _ hhalf, feet_eq_of_re_im, hshare, Function.comp_apply,
        Function.comp_apply,
        lineFeet_eq, turnFeet_eq]
      rfl
    have hsecond : pieceSeries g π (α + s / 2) (α + s) =
        segment (turnFeet n l ∘ e) ((lineFeet n ∘ adjSwap n l.1) ∘ e) := by
      refine pieceSeries_transition hseg (by linarith)
        ((Icc_subset_Icc (by linarith) (by linarith)).trans hW) _ _ fun u hu k => ?_
      have hshare : (u - (α + s / 2)) / (α + s - (α + s / 2)) = 2 * ((u - α) / s) - 1 := by
        rw [show α + s - (α + s / 2) = s / 2 by ring]; field_simp; ring
      have hhalf : 1 ≤ 2 * ((u - α) / s) := by
        rw [← mul_div_assoc, le_div_iff₀ hs]; linarith [hu.1]
      have hone : (u - α) / s ≤ 1 := by rw [div_le_one hs]; linarith [hu.2]
      rw [hA u ⟨by linarith [hu.1], by linarith [hu.2]⟩ k, Polygon.turnPath_cons_of_le l w _ hone,
        Polygon.turnStep_of_half_le l _ hhalf, feet_eq_of_re_im, hshare, Function.comp_apply,
        Function.comp_apply,
        Function.comp_apply, lineFeet_eq, turnFeet_eq]
      rfl
    have hrest := pieceSeries_turnPath h hseg hs w (adjSwap n l.1 ∘ e) (α + s)
      ((Icc_subset_Icc (by linarith) le_rfl).trans hW) fun u hu k => by
      rw [hA u ⟨by linarith [hu.1], hu.2⟩ k, Polygon.turnPath_cons_of_one_le l w _
        (by rw [le_div_iff₀ hs]; linarith [hu.1]), Function.comp_apply,
        show (u - α) / s - 1 = (u - (α + s)) / s by field_simp; ring]
    rw [← pieceSeries_mul h (show α ≤ α + s by linarith) (by linarith),
      ← pieceSeries_mul h (show α ≤ α + s / 2 by linarith) (by linarith), hfirst, hsecond, hrest,
      halfTurnWord, Strands.halfTurn, map_mul, map_mul, cable_segment, cable_segment, cable_cable]
    rfl

/-- **The series over a period with the window at its start.**  If the lines follow the polygon of
a word on the window and the rest of the period adds nothing, the series is the holonomy of the
word. -/
theorem pieceSeries_window (h : IsDensityFamily g π) (hseg : IsSegmentwise g π A e₁ e₂ W)
    (w : List (Fin (n - 1) × Bool)) (e : Fin n → Fin n) {s b : ℝ} (hs : 0 < s)
    (hb : s * w.length ≤ b) (hW : Icc 0 (s * w.length) ⊆ W)
    (hA : ∀ u ∈ Icc 0 (s * w.length), ∀ k, A k u = frameFeet e₁ e₂
      ![(Polygon.turnPath w (e k) (u / s)).re, (Polygon.turnPath w (e k) (u / s)).im])
    (hrest : ∀ P L, iterated g π (P :: L) (s * w.length) b = 0) :
    pieceSeries g π 0 b = cable (fun k => some (e k)) (halfTurnWord n w) := by
  have hpath := pieceSeries_turnPath h hseg hs w e 0 (by rwa [zero_add])
    (by simpa [zero_add] using hA)
  rw [zero_add] at hpath
  rw [← pieceSeries_mul h (show (0 : ℝ) ≤ s * w.length by positivity) hb, hpath,
    pieceSeries_eq_one hrest, mul_one]

end Jacobi.ThinRing

end
