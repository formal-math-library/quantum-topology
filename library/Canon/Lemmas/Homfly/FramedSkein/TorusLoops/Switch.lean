/-
Switching a crossing of two straight strands of a loop on the torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Triple
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Element

/-!
# Switching a crossing of a loop on the torus

Let two strands of a loop be straight near an angle `θ₀`, of slopes `p < q`, and cross there, the
first one above, no other strand passing between them.  The difference of the loop and of a loop
with the heights exchanged at this one meeting point is `z` times the smoothed loop, which has the
monodromy `π * swap a b`.

## Main results

* `Homfly.TorusLoop.exists_switch`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set Filter Braid Braid.ClosedBraid
open scoped ContDiff Topology

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {m : Fin n → ℤ} {y h : Fin n → ℝ → ℝ}

namespace CrossingScale

variable (C : CrossingScale π m y h)

/-- At a meeting point in the turn about the crossing other than the crossing the raised heights
are in the order of the heights of the loop. -/
theorem height_lt {κ : ℝ} (hκ : |κ| = 1) {θ : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi))
    {k l : Fin n} (hne : k ≠ l) (he : Circle.exp (y k θ) = Circle.exp (y l θ))
    (hx : ¬(θ = C.θ₀ ∧ ((k = C.a ∧ l = C.b) ∨ (k = C.b ∧ l = C.a)))) (hlt : h k θ < h l θ) :
    C.height κ k θ < C.height κ l θ := by
  rcases le_or_gt (4 * C.R * C.c) |θ - C.θ₀| with hfar | hnear
  · rwa [(C.eq_of_far κ k hθ hfar).2, (C.eq_of_far κ l hθ hfar).2]
  rw [(C.turn_eq κ k hθ).2, (C.turn_eq κ l hθ).2]
  have hc := C.pos
  have hR := C.radius
  have hθ5 : |θ - C.θ₀| ≤ 5 * C.R * C.c := by nlinarith
  have hkey : ∀ i j, (i = C.a ∨ i = C.b) → j ≠ C.a → j ≠ C.b →
      Circle.exp (y i θ) = Circle.exp (y j θ) →
      C.B < |h j θ - C.H₀| ∧ |h i θ - C.H₀| ≤ C.B ∧ |C.heightFun κ i θ - C.H₀| ≤ C.B ∧
        C.heightFun κ j θ = h j θ := by
    intro i j hi ha hb he'
    refine ⟨C.clear j ha hb θ (y i θ - C.Y₀) hθ5 ((C.line θ hθ5 hi).trans ?_)
      (by rw [add_sub_cancel, he']), ?_, C.abs_heightFun_le hκ hθ5 hi,
      (C.other_eq (κ := κ) ha hb θ).2⟩
    · refine mul_le_mul ?_ hθ5 (abs_nonneg _) ?_ <;> linarith [abs_nonneg C.p, abs_nonneg C.q]
    · rcases hi with rfl | rfl
      exacts [(C.bound θ hθ5).1, (C.bound θ hθ5).2]
  by_cases hk : k = C.a ∨ k = C.b
  · by_cases hl : l = C.a ∨ l = C.b
    · exfalso
      refine hx ⟨?_, ?_⟩
      · have ha := C.line θ hθ5 (Or.inl rfl : C.a = C.a ∨ C.a = C.b)
        have hb := C.line θ hθ5 (Or.inr rfl : C.b = C.a ∨ C.b = C.b)
        have he' : Circle.exp (y C.a θ) = Circle.exp (y C.b θ) := by
          rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
          exacts [absurd rfl hne, he, he.symm, absurd rfl hne]
        have hs := C.small
        have hP : (|C.p| + |C.q|) * |θ - C.θ₀| ≤ 1 / 4 := by
          nlinarith [mul_le_mul_of_nonneg_left hθ5 (add_nonneg (abs_nonneg C.p) (abs_nonneg C.q)),
            mul_pos C.R_pos hc]
        have e := eq_of_exp_eq he' (by
          rw [abs_lt]
          have := abs_le.1 ha
          have := abs_le.1 hb
          constructor <;> linarith [Real.two_le_pi])
        rw [C.line_a θ hθ5, C.line_b θ hθ5] at e
        have h0 : (C.q - C.p) * (θ - C.θ₀) = 0 := by linarith
        linarith [(mul_eq_zero.1 h0).resolve_left (sub_pos.2 C.slope).ne']
      · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
        exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hne]
    · rw [not_or] at hl
      obtain ⟨e1, e2, e3, e4⟩ := hkey k l hk hl.1 hl.2 he
      rw [e4]
      have := abs_le.1 e2
      have := abs_le.1 e3
      rcases lt_abs.1 e1 with e | e <;> linarith
  · rw [not_or] at hk
    by_cases hl : l = C.a ∨ l = C.b
    · obtain ⟨e1, e2, e3, e4⟩ := hkey l k hl hk.1 hk.2 he.symm
      rw [e4]
      have := abs_le.1 e2
      have := abs_le.1 e3
      rcases lt_abs.1 e1 with e | e <;> linarith
    · rw [not_or] at hl
      rwa [(C.other_eq (κ := κ) hk.1 hk.2 θ).2, (C.other_eq (κ := κ) hl.1 hl.2 θ).2]

/-- The heights at the crossing itself. -/
theorem height_crossing (κ : ℝ) :
    C.height κ C.a C.θ₀ = C.H₀ + κ * C.μ ∧ C.height κ C.b C.θ₀ = C.H₀ - κ * C.μ := by
  have h0 : C.coord C.θ₀ = 0 := by simp [coord]
  obtain ⟨⟨-, e⟩, -, e'⟩ := C.raised_eq κ (θ := C.θ₀) (by rw [h0, abs_zero]; linarith [C.radius])
  rw [h0, hill_zero, mul_one] at e e'
  exact ⟨e, e'⟩

/-- The difference at a crossing at a scale and a loop in which the crossing is switched. -/
theorem element_sub {K : Type*} [CommRing K] {a' z δ : K} {h' : Fin n → ℝ → ℝ}
    (H' : IsLoop π y h') (hbelow : h' C.a C.θ₀ < h' C.b C.θ₀)
    (hsame : ∀ θ ∈ Ico C.σ (C.σ + 2 * Real.pi), ∀ k l, k ≠ l →
      Circle.exp (y k θ) = Circle.exp (y l θ) →
      ¬(θ = C.θ₀ ∧ ((k = C.a ∧ l = C.b) ∨ (k = C.b ∧ l = C.a))) → h k θ < h l θ →
        h' k θ < h' l θ)
    (habove : h C.b C.θ₀ < h C.a C.θ₀) :
    element a' z δ C.loop - element a' z δ H' = z • element a' z δ C.isLoop_smooth := by
  have H := C.loop
  have hneg : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have e := FramedSkein.mk_triple (a := a') (z := z) (δ := δ) (C.isBandFamily_bands abs_one)
    (C.isBandFamily_bands hneg) C.isBandFamily_smoothBands C.isFramedSkeinTriple
  have hclass : ∀ κ : ℝ, ∀ hκ : |κ| = 1,
      OrientedLinkClass.mk (C.bands κ) (C.isBandFamily_bands hκ) = loopClass (C.isLoop hκ) := by
    intro κ hκ
    rw [← mk_tilted_eq (fun u hu => C.isTilt hκ hu) C.contDiff_tilt (C.isLoop hκ) (C.isWidth hκ)
      (existsUnique_sameCycle_cycleMin π)]
    simp only [one_mul]
    rfl
  have hclass₀ : OrientedLinkClass.mk C.smoothBands C.isBandFamily_smoothBands =
      loopClass C.isLoop_smooth := by
    rw [← mk_tilted_eq (s := fun _ _ => 0)
      (fun u _ => by simpa using isTilt_zero C.isLoop_smooth C.isWidth_smooth)
      (fun _ => contDiff_const) C.isLoop_smooth C.isWidth_smooth
      (existsUnique_sameCycle_cycleMin _)]
    simp only [mul_zero]
    rfl
  rw [mk_eq_element _ (hclass 1 abs_one), mk_eq_element _ (hclass (-1) hneg),
    mk_eq_element _ hclass₀] at e
  obtain ⟨ea, eb⟩ := C.height_crossing 1
  obtain ⟨ea', eb'⟩ := C.height_crossing (-1)
  have e1 : element a' z δ H = element a' z δ (C.isLoop (κ := 1) abs_one) := by
    refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := C.σ) H
      (C.isLoop abs_one) fun θ hθ k l hne he hlt => ?_) _ _)
    by_cases hx : θ = C.θ₀ ∧ ((k = C.a ∧ l = C.b) ∨ (k = C.b ∧ l = C.a))
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hx
      · linarith
      · rw [ea, eb]; linarith [C.pos_height]
    · exact C.height_lt abs_one hθ hne he hx hlt
  have e2 : element a' z δ H' = element a' z δ (C.isLoop (κ := -1) hneg) := by
    refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := C.σ) H'
      (C.isLoop hneg) fun θ hθ k l hne he hlt => ?_) _ _)
    by_cases hx : θ = C.θ₀ ∧ ((k = C.a ∧ l = C.b) ∨ (k = C.b ∧ l = C.a))
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hx
      · rw [ea', eb']; linarith [C.pos_height]
      · linarith
    · refine C.height_lt hneg hθ hne he hx ?_
      rcases lt_trichotomy (h k θ) (h l θ) with f | f | f
      · exact f
      · exact absurd (H.inj θ k l he f) hne
      · refine absurd hlt (not_lt.2 (le_of_lt (hsame θ hθ l k hne.symm he.symm
          (fun hh => hx ⟨hh.1, ?_⟩) f)))
        rcases hh.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]
  rw [e1, e2]
  exact e

/-- The smoothing in a window in which the two strands are straight. -/
theorem smooth_window {w : ℝ} (hla : ∀ θ, |θ - C.θ₀| ≤ w → y C.a θ = C.Y₀ + C.p * (θ - C.θ₀))
    (hlb : ∀ θ, |θ - C.θ₀| ≤ w → y C.b θ = C.Y₀ + C.q * (θ - C.θ₀)) (hcw : 5 * C.R * C.c ≤ w)
    {θ : ℝ} (hθ : |θ - C.θ₀| < w) (ht' : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) :
    (∀ k, k ≠ C.a → k ≠ C.b → C.smoothY k θ = y k θ ∧ C.smoothH k θ = h k θ) ∧
      C.smoothY C.b θ < C.smoothY C.a θ ∧
      |C.smoothY C.a θ - C.Y₀| ≤ 2 * (|C.p| + |C.q|) * w ∧
      |C.smoothY C.b θ - C.Y₀| ≤ 2 * (|C.p| + |C.q|) * w := by
  have hc := C.pos
  have hR := C.radius
  have hline : ∀ k, k = C.a ∨ k = C.b → |y k θ - C.Y₀| ≤ (|C.p| + |C.q|) * w := by
    intro k hk
    have hb : |θ - C.θ₀| ≤ w := hθ.le
    rcases hk with rfl | rfl
    · rw [hla θ hb, add_sub_cancel_left, abs_mul]
      nlinarith [abs_nonneg C.q, abs_nonneg (θ - C.θ₀), abs_nonneg C.p]
    · rw [hlb θ hb, add_sub_cancel_left, abs_mul]
      nlinarith [abs_nonneg C.q, abs_nonneg (θ - C.θ₀), abs_nonneg C.p]
  have hw0 : 0 ≤ w := (abs_nonneg _).trans hθ.le
  have hgap : y C.a θ - y C.b θ = (C.p - C.q) * (θ - C.θ₀) := by
    rw [hla θ hθ.le, hlb θ hθ.le]; ring
  have hw2 : (|C.p| + |C.q|) * w ≤ 2 * (|C.p| + |C.q|) * w := by
    nlinarith [abs_nonneg C.q, abs_nonneg C.p]
  rcases le_or_gt |C.coord θ| (2 * C.R) with hu | hu
  · refine ⟨fun k ha hb => ?_, ?_, ?_, ?_⟩
    · obtain ⟨f1, f2⟩ := C.smooth_mid hu k
      simp [f1, f2, CrossingScale.midY, CrossingScale.midH, C.sgn_other ha hb,
        (C.other_eq (κ := 1) ha hb θ).2]
    all_goals
      obtain ⟨fa, -⟩ := C.smooth_mid hu C.a
      obtain ⟨fb, -⟩ := C.smooth_mid hu C.b
    · rw [fa, fb, CrossingScale.midY, CrossingScale.midY, C.sgn_a, C.sgn_b]
      nlinarith [mul_pos (mul_pos (sub_pos.2 C.slope) hc)
        (lt_of_lt_of_le one_pos (one_le_smoothAbs (C.coord θ)))]
    all_goals
      simp only [fa, fb, CrossingScale.midY, C.sgn_a, C.sgn_b, one_mul, neg_mul_neg,
        add_sub_cancel]
      have hS := smoothAbs_le (C.coord θ)
      have hS1 := one_le_smoothAbs (C.coord θ)
      have hcS : C.c * smoothAbs (C.coord θ) ≤ 2 * w := by
        rw [C.abs_coord] at hS
        have := mul_le_mul_of_nonneg_left hS hc.le
        rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this
        nlinarith [hθ.le]
      have g1 : |(C.p + C.q) / 2| ≤ (|C.p| + |C.q|) / 2 := by
        rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
      have g2 : |(C.q - C.p) / 2| ≤ (|C.p| + |C.q|) / 2 := by
        rw [abs_div, abs_two]; gcongr; linarith [abs_sub C.q C.p]
      have k1 : |(C.p + C.q) / 2 * (θ - C.θ₀)| ≤ (|C.p| + |C.q|) / 2 * w := by
        rw [abs_mul]
        exact mul_le_mul g1 hθ.le (abs_nonneg _) (by positivity)
      have k2 : |(C.q - C.p) / 2 * (C.c * smoothAbs (C.coord θ))| ≤
          (|C.p| + |C.q|) / 2 * (2 * w) := by
        rw [abs_mul, abs_of_pos (show 0 < C.c * smoothAbs (C.coord θ) by positivity)]
        exact mul_le_mul g2 hcS (by positivity) (by positivity)
      rw [abs_le]
      have := abs_le.1 k1
      have := abs_le.1 k2
      have hPw : 0 ≤ (|C.p| + |C.q|) * w := by positivity
      constructor <;> nlinarith
  · obtain ⟨fa, -⟩ := C.smooth_side C.a ht' (by linarith)
    obtain ⟨fb, -⟩ := C.smooth_side C.b ht' (by linarith)
    refine ⟨fun k ha hb => ?_, ?_, ?_, ?_⟩
    · obtain ⟨f1, f2⟩ := C.smooth_side k ht' (by linarith)
      have hs : C.side θ k = k := by
        simp only [CrossingScale.side, C.sw_other ha hb, ite_self]
      rw [hs] at f1 f2
      rw [(C.turn_eq 1 k ht').2, (C.other_eq (κ := 1) ha hb θ).2] at f2
      exact ⟨f1, f2⟩
    · rw [fa, fb, CrossingScale.side, CrossingScale.side, C.sw_a, C.sw_b]
      have hs := C.slope
      rcases lt_abs.1 hu with hp | hn
      · have ht0 : 0 < θ - C.θ₀ := by
          rw [show θ - C.θ₀ = C.c * C.coord θ by linarith [C.eq_coord θ]]
          exact mul_pos hc (by linarith)
        rw [if_neg (by linarith), if_neg (by linarith)]
        nlinarith
      · have ht0 : θ - C.θ₀ < 0 := by
          rw [show θ - C.θ₀ = C.c * C.coord θ by linarith [C.eq_coord θ]]
          exact mul_neg_of_pos_of_neg hc (by linarith)
        rw [if_pos (by linarith), if_pos (by linarith)]
        nlinarith
    all_goals
      simp only [fa, fb, CrossingScale.side, C.sw_a, C.sw_b]
      split_ifs
      all_goals first
        | exact (hline _ (Or.inl rfl)).trans hw2
        | exact (hline _ (Or.inr rfl)).trans hw2

/-- Bounds of the heights of the two strands in a window are bounds of the smoothing there. -/
theorem smooth_window_height {w : ℝ} (hμ : C.H₀ = (h C.a C.θ₀ + h C.b C.θ₀) / 2)
    (hμ' : 4 * C.μ ≤ h C.a C.θ₀ - h C.b C.θ₀) {θ : ℝ}
    (hθ : |θ - C.θ₀| < w) (ht' : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) {S : Set ℝ} (hS : Convex ℝ S)
    (hM : ∀ x, |x - C.θ₀| ≤ w → h C.a x ∈ S ∧ h C.b x ∈ S) :
    C.smoothH C.a θ ∈ S ∧ C.smoothH C.b θ ∈ S := by
  have hc := C.pos
  have hR := C.radius
  have hw : 0 ≤ w := (abs_nonneg _).trans hθ.le
  obtain ⟨m1, m2⟩ := hM C.θ₀ (by rwa [sub_self, abs_zero])
  have hmem : ∀ x, h C.b C.θ₀ ≤ x → x ≤ h C.a C.θ₀ → x ∈ S := fun x hx hx' =>
    hS.ordConnected.out m2 m1 ⟨hx, hx'⟩
  have hpos := C.pos_height
  have hH₀ : C.H₀ ∈ S := hmem _ (by linarith) (by linarith)
  have hfun : ∀ j, j = C.a ∨ j = C.b → C.heightFun 1 j θ ∈ S := by
    intro j hj
    have hh : h j θ ∈ S := by
      rcases hj with rfl | rfl
      exacts [(hM θ hθ.le).1, (hM θ hθ.le).2]
    have h1 := hill_le_one (C.coord θ)
    have h0 := hill_nonneg (C.coord θ)
    have hhill : C.H₀ + 1 * C.sgn j * C.μ * hill (C.coord θ) ∈ S := by
      rcases hj with rfl | rfl
      · rw [C.sgn_a]; exact hmem _ (by nlinarith) (by nlinarith)
      · rw [C.sgn_b]; exact hmem _ (by nlinarith) (by nlinarith)
    have hs : C.sgn j * C.sgn j = 1 := by rcases hj with rfl | rfl <;> simp [C.sgn_a, C.sgn_b]
    obtain ⟨w0, w1⟩ := plateau_mem (2 * C.R) (C.coord θ)
    have := hS hh hhill (sub_nonneg.2 w1) w0 (sub_add_cancel 1 _)
    rw [heightFun, hs]
    convert this using 1
    simp only [smul_eq_mul]
    ring
  rcases le_or_gt |C.coord θ| 2 with hu | hu
  · obtain ⟨-, fa⟩ := C.smooth_mid (θ := θ) (by linarith) C.a
    obtain ⟨-, fb⟩ := C.smooth_mid (θ := θ) (by linarith) C.b
    rw [fa, fb]
    simp only [midH, C.sgn_a, C.sgn_b, one_mul, neg_mul_neg, add_sub_cancel, hH₀, and_self]
  · obtain ⟨-, fa⟩ := C.smooth_side C.a ht' hu
    obtain ⟨-, fb⟩ := C.smooth_side C.b ht' hu
    rw [fa, fb, (C.turn_eq 1 _ ht').2, (C.turn_eq 1 _ ht').2]
    simp only [side, C.sw_a, C.sw_b]
    split_ifs
    exacts [⟨hfun _ (Or.inl rfl), hfun _ (Or.inr rfl)⟩,
      ⟨hfun _ (Or.inr rfl), hfun _ (Or.inl rfl)⟩]

end CrossingScale

/-- At a small enough scale a crossing of two straight strands is a crossing at a scale. -/
theorem exists_crossingScale (H : IsLoop π y h)
    (hl : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ + 2 * Real.pi * m k) {a b : Fin n} (hab : a ≠ b)
    {θ₀ p q w : ℝ} (hpq : p < q) (hw : 0 < w)
    (hla : ∀ θ, |θ - θ₀| ≤ w → y a θ = y a θ₀ + p * (θ - θ₀))
    (hlb : ∀ θ, |θ - θ₀| ≤ w → y b θ = y a θ₀ + q * (θ - θ₀))
    (habove : h b θ₀ < h a θ₀)
    (hclear : ∀ k, k ≠ a → k ≠ b → Circle.exp (y k θ₀) = Circle.exp (y a θ₀) →
      h a θ₀ < h k θ₀ ∨ h k θ₀ < h b θ₀) :
    ∃ C : CrossingScale π m y h, C.a = a ∧ C.b = b ∧ C.θ₀ = θ₀ ∧ C.p = p ∧ C.q = q ∧
      C.Y₀ = y a θ₀ ∧ C.H₀ = (h a θ₀ + h b θ₀) / 2 ∧ 4 * C.μ ≤ h a θ₀ - h b θ₀ ∧
      5 * C.R * C.c ≤ w := by
  classical
  obtain ⟨R, hR, hplat⟩ := exists_radius
  set H₀ := (h a θ₀ + h b θ₀) / 2 with hH₀
  set μ := (h a θ₀ - h b θ₀) / 8 with hμ
  set Y₀ := y a θ₀
  set P := |p| + |q| + 1 with hP
  have hP0 : 0 < P := by positivity
  have hR0 : 0 < R := by linarith
  -- the free heights
  obtain ⟨B, hB, hBk⟩ : ∃ B, 4 * μ < B ∧ ∀ k, k ≠ a → k ≠ b →
      Circle.exp (y k θ₀) = Circle.exp Y₀ → B < |h k θ₀ - H₀| := by
    have he : ∀ᶠ B in 𝓝 (4 * μ), ∀ k, k ≠ a → k ≠ b →
        Circle.exp (y k θ₀) = Circle.exp Y₀ → B < |h k θ₀ - H₀| := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k ≠ a ∧ k ≠ b ∧ Circle.exp (y k θ₀) = Circle.exp Y₀
      · have hlt : 4 * μ < |h k θ₀ - H₀| := by
          rcases hclear k hk.1 hk.2.1 hk.2.2 with e | e
          · exact lt_of_lt_of_le (by rw [hμ, hH₀]; linarith) (le_abs_self _)
          · exact lt_of_lt_of_le (by rw [hμ, hH₀]; linarith) (neg_le_abs _)
        filter_upwards [Iio_mem_nhds hlt] with B hB _ _ _
        exact hB
      · exact Eventually.of_forall fun B h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hk
    obtain ⟨B, hB1, hB2⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds he).and (self_mem_nhdsWithin (s := Ioi (4 *
          μ)))).exists
    exact ⟨B, hB2, hB1⟩
  -- the conditions on the scale
  obtain ⟨ε₁, hε₁⟩ := exists_width H
  have hlim : ∀ K δ : ℝ, 0 < δ → ∀ᶠ c in 𝓝[>] (0 : ℝ), K * c < δ := fun K δ hδ => by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
      (Iio_mem_nhds hδ)
  have hnear : ∀ᶠ x in 𝓝 θ₀, |h a x - H₀| < B ∧ |h b x - H₀| < B := by
    have e : |h a θ₀ - H₀| < B ∧ |h b θ₀ - H₀| < B := by
      rw [hH₀, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    exact (((H.contDiff_h a).continuous.sub continuous_const).abs.tendsto θ₀).eventually
      (Iio_mem_nhds e.1) |>.and
      ((((H.contDiff_h b).continuous.sub continuous_const).abs.tendsto θ₀).eventually
        (Iio_mem_nhds e.2))
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff.1 hnear
  have hopen : ∀ k, ∃ δ > 0, k ≠ a → k ≠ b → ∀ θ τ, |θ - θ₀| < δ → |τ| < δ →
      Circle.exp (y k θ) = Circle.exp (Y₀ + τ) → B < |h k θ - H₀| := by
    intro k
    by_cases hk : k ≠ a ∧ k ≠ b
    · let U : Set (ℝ × ℝ) := {x | Circle.exp (y k x.1) ≠ Circle.exp (Y₀ + x.2) ∨
        B < |h k x.1 - H₀|}
      have hU : IsOpen U :=
        (isOpen_ne_fun (Circle.exp.continuous.comp ((H.contDiff_y k).continuous.comp
            continuous_fst))
          (Circle.exp.continuous.comp (continuous_const.add continuous_snd))).union
          (isOpen_lt continuous_const
            (((H.contDiff_h k).continuous.comp continuous_fst).sub continuous_const).abs)
      have h0 : ((θ₀, 0) : ℝ × ℝ) ∈ U := by
        by_cases he : Circle.exp (y k θ₀) = Circle.exp Y₀
        · exact Or.inr (hBk k hk.1 hk.2 he)
        · exact Or.inl (by simpa using he)
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU _ h0
      refine ⟨δ, hδ, fun _ _ θ τ h1 h2 he => ?_⟩
      have := hsub (show ((θ, τ) : ℝ × ℝ) ∈ Metric.ball (θ₀, 0) δ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq, sub_zero]⟩)
      exact this.resolve_left (not_not.2 he)
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose δ hδ hclear' using hopen
  obtain ⟨c, hc, c1, c2, c3, c4, c5⟩ : ∃ c, 0 < c ∧ P * (5 * R) * c < 1 / 4 ∧ 5 * R * c < w ∧
      (q - p) / 4 * c < ε₁ ∧ 5 * R * c < δ₀ ∧ ∀ k, P * (5 * R) * c < δ k := by
    have hev := (((hlim (P * (5 * R)) (1 / 4) (by norm_num)).and (hlim (5 * R) w hw)).and
      ((hlim ((q - p) / 4) ε₁ hε₁.1).and (hlim (5 * R) δ₀ hδ₀))).and
      ((eventually_all.2 fun k => hlim (P * (5 * R)) (δ k) (hδ k)).and self_mem_nhdsWithin)
    obtain ⟨c, ⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := hev.exists
    exact ⟨c, a6, a1, a2, a3, a4, a5⟩
  refine ⟨{
    a := a, b := b, θ₀ := θ₀, Y₀ := Y₀, H₀ := H₀, p := p, q := q, μ := μ, B := B, c := c, R := R
    loop := H, lift := hl, ne := hab, slope := hpq, pos := hc
    pos_height := by rw [hμ]; linarith
    radius := hR, deriv_plateau := hplat
    small := by rw [← hP]; linarith
    line_a := fun θ hθ => hla θ (by linarith)
    line_b := fun θ hθ => hlb θ (by linarith)
    bound := fun θ hθ => by
      obtain ⟨e1, e2⟩ := hball₀ (show dist θ θ₀ < δ₀ by rw [Real.dist_eq]; linarith)
      exact ⟨e1.le, e2.le⟩
    bound_height := by linarith [show 0 < μ by rw [hμ]; linarith]
    clear := fun k ha hb θ τ hθ hτ he => by
      rw [← hP] at hτ
      refine hclear' k ha hb θ τ ?_ ?_ he
      · have h1 : 5 * R * c ≤ P * (5 * R) * c := by
          rw [mul_assoc P]
          exact le_mul_of_one_le_left (by positivity)
            (by rw [hP]; linarith [abs_nonneg p, abs_nonneg q])
        linarith [c5 k]
      · linarith [c5 k]
    width := hε₁.mono (by nlinarith) (by linarith) }, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    show 4 * μ ≤ _ by rw [hμ]; linarith, c2.le⟩

variable {K : Type*} [CommRing K] {a' z δ : K}

/-- **Switching a crossing.**  The strand `a` of slope `p` and the strand `b` of slope `q > p`
meet at the angle `θ₀`, `a` above, no other strand between them; `h'` is in the order of `h` at
all meeting points of a turn but this one, where it is in the other order.  The difference of
their elements is `z` times the smoothed loop, which outside a window runs along the strands of
the loop, exchanged after `θ₀`, and in the window has the strand `a` above the strand `b` on the
second circle, both near the crossing, and their heights there in every interval that holds the
heights of the two strands over the window. -/
theorem exists_switch (H : IsLoop π y h)
    (hl : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ + 2 * Real.pi * m k) {a b : Fin n} (hab : a ≠ b)
    {θ₀ p q w : ℝ} (hpq : p < q) (hw : 0 < w)
    (hla : ∀ θ, |θ - θ₀| ≤ w → y a θ = y a θ₀ + p * (θ - θ₀))
    (hlb : ∀ θ, |θ - θ₀| ≤ w → y b θ = y a θ₀ + q * (θ - θ₀))
    (habove : h b θ₀ < h a θ₀)
    (hclear : ∀ k, k ≠ a → k ≠ b → Circle.exp (y k θ₀) = Circle.exp (y a θ₀) →
      h a θ₀ < h k θ₀ ∨ h k θ₀ < h b θ₀)
    {h' : Fin n → ℝ → ℝ} (H' : IsLoop π y h') (hbelow : h' a θ₀ < h' b θ₀)
    (hsame : ∀ θ ∈ Ico (θ₀ - Real.pi) (θ₀ + Real.pi), ∀ k l, k ≠ l →
      Circle.exp (y k θ) = Circle.exp (y l θ) →
      ¬(θ = θ₀ ∧ ((k = a ∧ l = b) ∨ (k = b ∧ l = a))) → h k θ < h l θ → h' k θ < h' l θ) :
    ∃ (y₀ h₀ : Fin n → ℝ → ℝ) (H₀ : IsLoop (π * Equiv.swap a b) y₀ h₀),
      element a' z δ H - element a' z δ H' = z • element a' z δ H₀ ∧
      (∀ k θ, y₀ k (θ + 2 * Real.pi) =
        y₀ ((π * Equiv.swap a b) k) θ + 2 * Real.pi * m (Equiv.swap a b k)) ∧
      (∀ k θ, θ₀ + w - 2 * Real.pi ≤ θ → θ ≤ θ₀ - w → y₀ k θ = y k θ ∧ h₀ k θ = h k θ) ∧
      (∀ k θ, θ₀ + w ≤ θ → θ ≤ θ₀ + 2 * Real.pi - w →
        y₀ k θ = y (Equiv.swap a b k) θ ∧ h₀ k θ = h (Equiv.swap a b k) θ) ∧
      (∀ θ, |θ - θ₀| < w → θ ∈ Ico (θ₀ - Real.pi) (θ₀ + Real.pi) →
        (∀ k, k ≠ a → k ≠ b → y₀ k θ = y k θ ∧ h₀ k θ = h k θ) ∧ y₀ b θ < y₀ a θ ∧
          |y₀ a θ - y a θ₀| ≤ 2 * (|p| + |q|) * w ∧ |y₀ b θ - y a θ₀| ≤ 2 * (|p| + |q|) * w ∧
          ∀ S : Set ℝ, Convex ℝ S → (∀ x, |x - θ₀| ≤ w → h a x ∈ S ∧ h b x ∈ S) →
            h₀ a θ ∈ S ∧ h₀ b θ ∈ S) := by
  obtain ⟨C, rfl, rfl, rfl, rfl, rfl, hY₀, hH₀, hμ, hcw⟩ :=
    exists_crossingScale H hl hab hpq hw hla hlb habove hclear
  have hneg : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hc := C.pos
  have hR := C.radius
  have hcR : 12 * C.c ≤ C.R * C.c := mul_le_mul_of_nonneg_right hR hc.le
  have hturn : C.σ + 2 * Real.pi = C.θ₀ + Real.pi := by rw [CrossingScale.σ]; ring
  refine ⟨C.smoothY, C.smoothH, C.isLoop_smooth, ?_, C.smoothY_add_two_pi, fun k θ h1 h2 => ?_,
    fun k θ h1 h2 => ?_, fun θ hθ ht => ?_⟩
  · exact C.element_sub H' hbelow (by rwa [hturn]) habove
  · obtain ⟨e1, e2⟩ := C.smooth_left k (θ := θ) ⟨by linarith, by linarith⟩
    refine ⟨e1, e2.trans ?_⟩
    rcases le_or_gt (C.θ₀ - Real.pi) θ with hge | hlt
    · refine (C.eq_of_far 1 k ⟨hge, ?_⟩ (le_trans ?_ (neg_le_abs _))).2 <;>
        linarith [Real.pi_pos]
    · obtain ⟨j, rfl⟩ := π.surjective k
      rw [← C.height_add_two_pi, ← H.shift_h]
      refine (C.eq_of_far 1 j ⟨?_, ?_⟩ (le_trans ?_ (le_abs_self _))).2
      · rw [CrossingScale.σ]; linarith
      · rw [hturn]; linarith
      · linarith
  · obtain ⟨e1, e2⟩ := C.smooth_right k (θ := θ) ⟨by linarith, by linarith⟩
    refine ⟨e1, e2.trans ?_⟩
    rcases lt_or_ge θ (C.θ₀ + Real.pi) with hlt | hge
    · refine (C.eq_of_far 1 _ ⟨?_, by rwa [hturn]⟩ (le_trans ?_ (le_abs_self _))).2
      · rw [CrossingScale.σ]; linarith [Real.pi_pos]
      · linarith
    · have e := C.height_add_two_pi 1 (Equiv.swap C.a C.b k) (θ - 2 * Real.pi)
      have e' := H.shift_h (Equiv.swap C.a C.b k) (θ - 2 * Real.pi)
      rw [sub_add_cancel] at e e'
      refine e.trans ((C.eq_of_far 1 _ ⟨?_, ?_⟩ (le_trans ?_ (neg_le_abs _))).2.trans e'.symm)
      · rw [CrossingScale.σ]; linarith
      · rw [hturn]; linarith
      · linarith
  · rw [← hY₀]
    obtain ⟨e1, e2, e3, e4⟩ := C.smooth_window (fun x hx => (hla x hx).trans (by rw [hY₀]))
      (fun x hx => (hlb x hx).trans (by rw [hY₀])) hcw hθ (by rwa [hturn])
    exact ⟨e1, e2, e3, e4, fun S hS hM =>
      C.smooth_window_height hH₀ hμ hθ (by rwa [hturn]) hS hM⟩

end Homfly.TorusLoop
