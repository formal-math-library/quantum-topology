/-
Layouts: the choice of the scale of the windows.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Layout
import Canon.Lemmas.Knot.SeifertAlgorithm.Window
import Canon.Lemmas.Diagram.SmoothingFrame
import Canon.Lemmas.Diagram.StraightenAll
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# Layouts: the scale of the windows

For a marked knot diagram whose branches through the crossings are straight, all small enough
scales give windows whose squares are pairwise disjoint and are entered by the curve only along
the two straight branches through the crossing.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par : P.Dart → ℝ}

/-- The darts along which the over strand and the under strand leave a crossing sit at the two
parameters of the crossing. -/
theorem par_overOut_underOut (hm : P.IsMarking o D (fun _ => 0) par) (c : P.Crossing) :
    (par (overOut o c) = par (c, 0) ∧ par (underOut o c) = par (c, 1)) ∨
      (par (overOut o c) = par (c, 1) ∧ par (underOut o c) = par (c, 0)) := by
  have h2 : par (c, 2) = par (c, 0) := (hm.1 (c, 0)).2
  have h3 : par (c, 3) = par (c, 1) := (hm.1 (c, 1)).2
  unfold overOut underOut
  split_ifs <;> simp [h2, h3]

/-- **The scale of the windows.**  Let `par` be a marking of the code `(P, o)` on the knot
diagram `D`, and suppose that the curve is straight for the parameters within `ρ` of the parameter
of a dart.  Then for all small enough `l > 0` the curve meets the window square of a crossing only
at parameters within `l` of the parameters of the darts of this crossing, and the window squares
of different crossings are disjoint. -/
theorem exists_scale {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D (fun _ => 0) par) {ρ : ℝ} (hρ : 0 < ρ)
    (hst : ∀ (d : P.Dart) (ϑ : ℝ), |ϑ| ≤ ρ →
      D 0 (par d + ϑ) = D 0 (par d) + ϑ • deriv (D 0) (par d)) :
    ∃ l₀ > 0, ∀ l, 0 < l → l ≤ l₀ →
      (∀ (c : P.Crossing) (θ : ℝ), D 0 θ ∈ (layoutWindows o D par l).win c '' square →
        ∃ d : P.Dart, d.1 = c ∧ ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ l ∧
          θ = par d + ϑ + k * (2 * Real.pi)) ∧
      Pairwise fun c c' : P.Crossing =>
        Disjoint ((layoutWindows o D par l).win c '' square)
          ((layoutWindows o D par l).win c' '' square) := by
  classical
  set a : P.Crossing → ℝ := fun c => par (overOut o c) with ha
  set b : P.Crossing → ℝ := fun c => par (underOut o c) with hb
  have hfst_o : ∀ c, (overOut o c).1 = c := fun c => by
    unfold overOut
    split_ifs <;> rfl
  have hfst_u : ∀ c, (underOut o c).1 = c := fun c => by
    unfold underOut
    split_ifs <;> rfl
  -- the two parameters of a crossing
  have hab : ∀ c, D 0 (a c) = D 0 (b c) ∧ ¬ SameParam (0 : Fin 1) 0 (a c) (b c) := by
    intro c
    have h2 := hm.2.1 c
    rcases par_overOut_underOut hm c with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · simp only [ha, hb, h1, h1']
      exact h2
    · simp only [ha, hb, h1, h1']
      refine ⟨h2.1.symm, ?_⟩
      rintro ⟨-, k, hk⟩
      exact h2.2 ⟨rfl, -k, by push_cast; linarith⟩
  have hdet : ∀ c, planeDet (deriv (D 0) (a c)) (deriv (D 0) (b c)) ≠ 0 := fun c =>
    planeDet_ne_zero_of_linearIndependent (D.transversal (hab c).1 (hab c).2)
  have hcenter : ∀ c, D 0 (a c) = D 0 (par (c, 0)) := fun c => by
    have h := hm.apply_dart_eq (overOut o c)
    rw [hfst_o] at h
    exact h
  have hcne : ∀ c c', c ≠ c' → D 0 (a c) ≠ D 0 (a c') := by
    intro c c' hcc heq
    rw [hcenter, hcenter] at heq
    exact hcc (hm.2.2.2.2.1.injOn (mem_univ c) (mem_univ c') heq)
  -- only the two branches come near a crossing
  have hr : ∀ c, ∃ r > 0, ∀ σ, dist (D 0 σ) (D 0 (a c)) < r →
      (∃ x, |x| < ρ ∧ ∃ k : ℤ, σ - (a c + x) = k * (2 * Real.pi)) ∨
        (∃ y, |y| < ρ ∧ ∃ k : ℤ, σ - (b c + y) = k * (2 * Real.pi)) := by
    intro c
    obtain ⟨r, hr, h⟩ := D.exists_dist_lt_imp_sameParam (hab c).1 (hab c).2 hρ
    refine ⟨r, hr, fun σ hσ => ?_⟩
    rcases h 0 σ hσ with ⟨x, hx, -, k, hk⟩ | ⟨y, hy, -, k, hk⟩
    · exact Or.inl ⟨x, hx, k, hk⟩
    · exact Or.inr ⟨y, hy, k, hk⟩
  choose r hrpos hr using hr
  set N : P.Crossing → ℝ := fun c => ‖deriv (D 0) (a c)‖ + ‖deriv (D 0) (b c)‖ + 1 with hN
  have hNpos : ∀ c, 0 < N c := fun c => by positivity
  obtain ⟨l₁, hl₁, hl₁le⟩ := exists_pos_le_of_finite (fun c => r c / (2 * N c))
    (fun c => div_pos (hrpos c) (mul_pos two_pos (hNpos c)))
  obtain ⟨l₂, hl₂, hl₂le⟩ := exists_pos_le_of_finite
    (fun x : {x : P.Crossing × P.Crossing // x.1 ≠ x.2} =>
      dist (D 0 (a x.1.1)) (D 0 (a x.1.2)) / (2 * (N x.1.1 + N x.1.2)))
    (fun x => div_pos (dist_pos.2 (hcne _ _ x.2))
      (mul_pos two_pos (add_pos (hNpos _) (hNpos _))))
  refine ⟨min l₁ l₂, lt_min hl₁ hl₂, fun l hl hle => ?_⟩
  have hle₁ : l ≤ l₁ := hle.trans (min_le_left _ _)
  have hle₂ : l ≤ l₂ := hle.trans (min_le_right _ _)
  -- the windows in coordinates
  have hwin : ∀ c q, (layoutWindows o D par l).win c q = D 0 (a c) +
      (((q 0 + q 1) / 2 * l) • deriv (D 0) (a c) + ((q 1 - q 0) / 2 * l) • deriv (D 0) (b c)) := by
    intro c q
    have hdet' : planeDet (l • deriv (D 0) (a c)) (l • deriv (D 0) (b c)) ≠ 0 := by
      have hsmul : planeDet (l • deriv (D 0) (a c)) (l • deriv (D 0) (b c)) =
          l * (l * planeDet (deriv (D 0) (a c)) (deriv (D 0) (b c))) := by
        simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hsmul]
      exact mul_ne_zero hl.ne' (mul_ne_zero hl.ne' (hdet c))
    have h0 : (layoutWindows o D par l).win c q = D 0 (a c) +
        frameOf (l • deriv (D 0) (a c)) (l • deriv (D 0) (b c)) q := rfl
    rw [h0, frameOf_apply hdet', smul_smul, smul_smul]
  -- a window square lies in a ball around its centre
  have hdist : ∀ c q, q ∈ square →
      dist ((layoutWindows o D par l).win c q) (D 0 (a c)) ≤ l * N c := by
    intro c q hq
    have hq0 := abs_le.1 hq.1
    have hq1 := abs_le.1 hq.2
    rw [hwin, dist_eq_norm, add_sub_cancel_left]
    have h1 : |(q 0 + q 1) / 2 * l| ≤ l := by
      rw [abs_mul, abs_of_pos hl]
      have : |(q 0 + q 1) / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    have h2 : |(q 1 - q 0) / 2 * l| ≤ l := by
      rw [abs_mul, abs_of_pos hl]
      have : |(q 1 - q 0) / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    have hvo := norm_nonneg (deriv (D 0) (a c))
    have hvu := norm_nonneg (deriv (D 0) (b c))
    calc ‖((q 0 + q 1) / 2 * l) • deriv (D 0) (a c) + ((q 1 - q 0) / 2 * l) • deriv (D 0) (b c)‖
        ≤ ‖((q 0 + q 1) / 2 * l) • deriv (D 0) (a c)‖ +
          ‖((q 1 - q 0) / 2 * l) • deriv (D 0) (b c)‖ := norm_add_le _ _
      _ = |(q 0 + q 1) / 2 * l| * ‖deriv (D 0) (a c)‖ +
          |(q 1 - q 0) / 2 * l| * ‖deriv (D 0) (b c)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ l * ‖deriv (D 0) (a c)‖ + l * ‖deriv (D 0) (b c)‖ := by gcongr
      _ ≤ l * N c := by
        simp only [hN]
        nlinarith
  constructor
  · rintro c θ ⟨q, hq, hqθ⟩
    have hlt : dist (D 0 θ) (D 0 (a c)) < r c := by
      rw [← hqθ]
      have h1 := hdist c q hq
      have h2 : l * N c ≤ r c / (2 * N c) * N c :=
        mul_le_mul_of_nonneg_right (hle₁.trans (hl₁le c)) (hNpos c).le
      have h3 : r c / (2 * N c) * N c = r c / 2 := by
        have := (hNpos c).ne'
        field_simp
      linarith [hrpos c]
    have h1 : |q 1| ≤ 1 := hq.2
    rcases hr c θ hlt with ⟨x, hx, k, hk⟩ | ⟨y, hy, k, hk⟩
    · -- on the over strand
      have hθ : θ = a c + x + k * (2 * Real.pi) := by linarith
      have hval : D 0 θ = D 0 (a c) + x • deriv (D 0) (a c) := by
        rw [hθ, (D.periodic 0).int_mul k]
        exact hst (overOut o c) x hx.le
      have hwinpt : (layoutWindows o D par l).win c !₂[x / l, x / l] =
          D 0 (a c) + x • deriv (D 0) (a c) := by
        rw [hwin]
        have e1 : ((!₂[x / l, x / l] : E2) 0 + (!₂[x / l, x / l] : E2) 1) / 2 * l = x := by
          have := hl.ne'
          simp
          field_simp
        have e2 : ((!₂[x / l, x / l] : E2) 1 - (!₂[x / l, x / l] : E2) 0) / 2 * l = 0 := by
          simp
        rw [e1, e2, zero_smul, add_zero]
      have hq' : q = !₂[x / l, x / l] :=
        (layoutWindows o D par l).win_injective c (by rw [hqθ, hval, hwinpt])
      have hxl : |x| ≤ l := by
        rw [hq'] at h1
        have h1' : |x / l| ≤ 1 := by simpa using h1
        rwa [abs_div, abs_of_pos hl, div_le_one hl] at h1'
      exact ⟨overOut o c, hfst_o c, x, k, hxl, hθ⟩
    · -- on the under strand
      have hθ : θ = b c + y + k * (2 * Real.pi) := by linarith
      have hval : D 0 θ = D 0 (a c) + y • deriv (D 0) (b c) := by
        rw [hθ, (D.periodic 0).int_mul k, (hab c).1]
        exact hst (underOut o c) y hy.le
      have hwinpt : (layoutWindows o D par l).win c !₂[-(y / l), y / l] =
          D 0 (a c) + y • deriv (D 0) (b c) := by
        rw [hwin]
        have e1 : ((!₂[-(y / l), y / l] : E2) 0 + (!₂[-(y / l), y / l] : E2) 1) / 2 * l = 0 := by
          simp
        have e2 : ((!₂[-(y / l), y / l] : E2) 1 - (!₂[-(y / l), y / l] : E2) 0) / 2 * l = y := by
          have := hl.ne'
          simp
          field_simp
        rw [e1, e2, zero_smul, zero_add]
      have hq' : q = !₂[-(y / l), y / l] :=
        (layoutWindows o D par l).win_injective c (by rw [hqθ, hval, hwinpt])
      have hyl : |y| ≤ l := by
        rw [hq'] at h1
        have h1' : |y / l| ≤ 1 := by simpa using h1
        rwa [abs_div, abs_of_pos hl, div_le_one hl] at h1'
      exact ⟨underOut o c, hfst_u c, y, k, hyl, hθ⟩
  · intro c c' hcc
    rw [Set.disjoint_left]
    rintro z ⟨q, hq, rfl⟩ ⟨q', hq', hz⟩
    have h1 := hdist c q hq
    have h2 := hdist c' q' hq'
    rw [hz] at h2
    have h3 : dist (D 0 (a c)) (D 0 (a c')) ≤ l * N c + l * N c' := by
      have := dist_triangle_left (D 0 (a c)) (D 0 (a c')) ((layoutWindows o D par l).win c q)
      linarith
    have h4 := hl₂le ⟨(c, c'), hcc⟩
    have hpos : 0 < dist (D 0 (a c)) (D 0 (a c')) := dist_pos.2 (hcne c c' hcc)
    have hNN : 0 < N c + N c' := add_pos (hNpos c) (hNpos c')
    have h5 : l * (N c + N c') ≤
        dist (D 0 (a c)) (D 0 (a c')) / (2 * (N c + N c')) * (N c + N c') :=
      mul_le_mul_of_nonneg_right (hle₂.trans h4) hNN.le
    have h6 : dist (D 0 (a c)) (D 0 (a c')) / (2 * (N c + N c')) * (N c + N c') =
        dist (D 0 (a c)) (D 0 (a c')) / 2 := by
      have := hNN.ne'
      field_simp
    nlinarith

end Knot.SeifertAlgorithm
