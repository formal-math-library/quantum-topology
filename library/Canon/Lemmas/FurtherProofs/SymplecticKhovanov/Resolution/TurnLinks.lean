/-
Links of bundles of spheres during a half turn of two of three points.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.GraphArcs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Points

/-!
# Half turns of two of three points

An arc ends at the second of three neighbouring points, which makes half a turn about the midpoint
between it and the third.  The arc follows as a graph.

## Main definitions

* `SymplecticKhovanov.halfTurn`

## Main results

* `SymplecticKhovanov.exists_graph_halfTurn`: the moving arcs.
* `SymplecticKhovanov.eventually_linkedAlong_turn`: links of their bundles of spheres.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius Pointwise

noncomputable section

namespace SymplecticKhovanov

/-- The half turn from zero to one about the midpoint, clockwise if `ε` is true. -/
def halfTurn (ε : Bool) (s : ℝ) : ℂ :=
  ((1 - Real.cos (Real.pi * s)) / 2 : ℝ) +
    ((if ε then 1 else -1) * (Real.sin (Real.pi * s) / 2) : ℝ) * Complex.I

variable {ε : Bool} {s : ℝ}

theorem contDiff_halfTurn : ContDiff ℝ ∞ (halfTurn ε) := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.cos (Real.pi * s) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun s : ℝ => Real.sin (Real.pi * s) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub h1).div_const 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h2.div_const 2))).mul contDiff_const)

theorem re_halfTurn : (halfTurn ε s).re = (1 - Real.cos (Real.pi * s)) / 2 := by
  rw [halfTurn, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem im_halfTurn : (halfTurn ε s).im = (if ε then 1 else -1) * (Real.sin (Real.pi * s) / 2) := by
  rw [halfTurn, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]

theorem halfTurn_zero : halfTurn ε 0 = 0 := by simp [halfTurn]

theorem halfTurn_one : halfTurn ε 1 = 1 := by simp [halfTurn]

/-- **Arcs that follow the half turn.**  The function `g` describes the last arc. -/
theorem exists_graph_halfTurn {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hgρ : ∀ x, ρ ≤ |x| → g x = 0) (hg0 : ∀ x, 0 ≤ (if ε then 1 else -1) * g x) (hg1 : g 0 ≠ 0)
    (hg2 : ∀ x ∈ Icc (-1 : ℝ) 1, x ^ 2 + g x ^ 2 ≤ 1) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f (0, x) = 0) ∧ (∀ x, f (1, x) = g x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, -1 < (halfTurn ε s).re ∧
        (f (s, -1) = 0 ∧ deriv (fun x => f (s, x)) (-1) = 0) ∧
        (f (s, (halfTurn ε s).re) = (halfTurn ε s).im ∧
          deriv (fun x => f (s, x)) (halfTurn ε s).re = 0) ∧
        1 - halfTurn ε s ∉ graphArc (fun x => f (s, x)) (-1) (halfTurn ε s).re ∧
        ∀ w ∈ graphArc (fun x => f (s, x)) (-1) (halfTurn ε s).re, ‖w‖ ≤ 2 := by
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ.2
  let l : ℝ → ℝ := fun s => Real.smoothTransition (((halfTurn ε s).re - ρ) / (1 - ρ))
  let f : ℝ × ℝ → ℝ := fun x =>
    (halfTurn ε x.1).im * Real.smoothTransition (3 * x.2 + 2) + l x.1 * g x.2
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_halfTurn).sub contDiff_const).div_const _)
  have hf : ContDiff ℝ ∞ f := ((Complex.imCLM.contDiff.comp (contDiff_halfTurn.comp
    contDiff_fst)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))).add
      ((hl.comp contDiff_fst).mul (hg.comp contDiff_snd))
  refine ⟨f, hf, fun x => ?_, fun x => ?_, fun s hs => ?_⟩
  · have h1 : l 0 = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by simp [halfTurn_zero, hρ.1.le]) hρ'.le)
    simp [f, h1, halfTurn_zero]
  · have h1 : l 1 = 1 := by
      simp [l, halfTurn_one, hρ'.ne']
    simp [f, h1, halfTurn_one]
  have h1 : (fun x => f (s, x)) =ᶠ[𝓝 (-1)] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds (show (-1 : ℝ) < -2 / 3 by norm_num),
      eventually_lt_nhds (neg_lt_neg hρ.2)] with x h2 h3
    simp only [f]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), hgρ x (by linarith [neg_le_abs x]),
      mul_zero, mul_zero, add_zero]
  have hr : 0 ≤ (halfTurn ε s).re ∧ (halfTurn ε s).re ≤ 1 := by
    have h2 := Real.neg_one_le_cos (Real.pi * s)
    have h3 := Real.cos_le_one (Real.pi * s)
    rw [re_halfTurn]
    constructor <;> linarith
  have h2 : (fun x => f (s, x)) =ᶠ[𝓝 (halfTurn ε s).re] fun _ => (halfTurn ε s).im := by
    have h3 : ∀ᶠ x in 𝓝 (halfTurn ε s).re, l s * g x = 0 := by
      rcases le_or_gt (halfTurn ε s).re ρ with h3 | h3
      · refine .of_forall fun x => mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h3) hρ'.le)) _
      · filter_upwards [eventually_gt_nhds h3] with x h4
        rw [hgρ x (h4.le.trans (le_abs_self x)), mul_zero]
    filter_upwards [h3, eventually_gt_nhds (show (-1 / 3 : ℝ) < _ by linarith)] with x h3 h4
    simp only [f]
    rw [h3, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_zero]
  have hsin : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
  have hε : (if ε then 1 else -1 : ℝ) * (if ε then 1 else -1) = 1 := by cases ε <;> norm_num
  refine ⟨by linarith, ⟨h1.self_of_nhds, by rw [h1.deriv_eq, deriv_const]⟩,
    ⟨h2.self_of_nhds, by rw [h2.deriv_eq, deriv_const]⟩, ?_, ?_⟩
  · rintro ⟨x, hx, hxz⟩
    have h3 := congrArg Complex.re hxz
    have h4 := congrArg (fun z => (if ε then 1 else -1) * Complex.im z) hxz
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, f,
      im_halfTurn] at h3 h4
    have h5 := Real.smoothTransition.nonneg (3 * x + 2)
    have h6 := mul_nonneg (Real.smoothTransition.nonneg (((halfTurn ε s).re - ρ) / (1 - ρ))) (hg0 x)
    have h7 : Real.sin (Real.pi * s) / 2 * Real.smoothTransition (3 * x + 2) +
        l s * ((if ε then 1 else -1) * g x) = -(Real.sin (Real.pi * s) / 2) := by
      linear_combination h4 - (Real.sin (Real.pi * s) / 2 * Real.smoothTransition (3 * x + 2) +
        Real.sin (Real.pi * s) / 2) * hε
    have h8 : Real.sin (Real.pi * s) = 0 := by
      have h8 := mul_nonneg (div_nonneg hsin zero_le_two) h5
      linarith
    have h9 := Real.sin_sq_add_cos_sq (Real.pi * s)
    have h10 := hx.2
    rw [h3, re_halfTurn] at h10
    have h11 : Real.cos (Real.pi * s) = -1 := by
      rw [h8] at h9
      nlinarith [Real.neg_one_le_cos (Real.pi * s)]
    have h12 : (halfTurn ε s).re = 1 := by
      rw [re_halfTurn, h11]
      norm_num
    have h13 : l s = 1 := by
      simp only [l]
      rw [h12, div_self hρ'.ne', Real.smoothTransition.one]
    rw [h12, sub_self] at h3
    rw [h13, h3, h8] at h7
    refine hg1 ?_
    cases ε <;> simpa using h7
  · rintro _ ⟨x, hx, rfl⟩
    have h3 : |f (s, x)| ≤ 1 / 2 + |g x| := by
      have h4 := fun x => abs_le.2
        ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg x),
          Real.smoothTransition.le_one x⟩
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [im_halfTurn, abs_mul, abs_mul, abs_div, abs_two]
        have h5 : |(if ε then 1 else -1 : ℝ)| = 1 := by cases ε <;> simp
        have h6 := mul_le_one₀ (Real.abs_sin_le_one (Real.pi * s)) (abs_nonneg _) (h4 (3 * x + 2))
        rw [h5]
        linarith
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (h4 _)
    have h4 := hg2 x ⟨hx.1, hx.2.trans hr.2⟩
    have h5 : |g x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x])
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith [sq_abs (f (s, x)), sq_abs (g x), abs_nonneg (f (s, x)), abs_nonneg (g x)]

variable {n : ℕ}

/-- The points during the half turn. -/
theorem turn_triplePoints (k : Fin (2 * n)) (ε : Bool) (s η : ℝ) (l : Fin (2 * (n + 1))) :
    turn (triplePoints k η) ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ε s l =
      if l.val = k + 1 then η * halfTurn ε s
      else if l.val = k + 2 then η * (1 - halfTurn ε s) else triplePoints k η l := by
  have hi : triplePoints k η ⟨k + 1, by omega⟩ = 0 := by simp [triplePoints]
  have hj : triplePoints k η ⟨k + 2, by omega⟩ = η := by simp [triplePoints]
  split_ifs with h1 h2
  · rw [show l = ⟨k + 1, by omega⟩ from Fin.ext h1, turn_left, hi, hj]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, re_halfTurn]
      ring
    · rw [Complex.im_ofReal_mul, im_halfTurn]
      ring
  · rw [show l = ⟨k + 2, by omega⟩ from Fin.ext h2, turn_right (by simp), hi, hj]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, re_halfTurn]
      ring
    · rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im, im_halfTurn]
      ring
  · rw [turn_of_ne (fun h => h1 (congrArg Fin.val h)) fun h => h2 (congrArg Fin.val h)]

theorem prod_X_sub_C_turn (k : Fin (2 * n)) (ε : Bool) (s η : ℝ) :
    ∏ l, (X - C (turn (triplePoints k η) ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ε s l)) =
      (∏ j, (X - C (η * ![-1, halfTurn ε s, 1 - halfTurn ε s] j))) *
        ∏ l ∈ Finset.univ.erase k, (X - C (seenFrom k l)) := by
  let i : Fin (2 * (n + 1)) := ⟨k + 1, by omega⟩
  let j : Fin (2 * (n + 1)) := ⟨k + 2, by omega⟩
  have h1 : ∀ F : Fin (2 * (n + 1)) → ℂ[X], ∏ l, F l =
      F i * (F j * ∏ l ∈ (Finset.univ.erase i).erase j, F l) := fun F => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨by simp [i, j], Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h2 := prod_X_sub_C_triplePoints k η
  have hi : triplePoints k η i = 0 := by simp [triplePoints, i]
  have hj : triplePoints k η j = η := by simp [triplePoints, j]
  rw [h1, hi, hj, Complex.ofReal_zero] at h2
  have h3 : ∏ l ∈ (Finset.univ.erase i).erase j, (X - C (triplePoints k η l : ℂ)) =
      (X - C (-η : ℂ)) * ∏ l ∈ Finset.univ.erase k, (X - C (seenFrom k l)) := by
    refine mul_left_cancel₀ (X_sub_C_ne_zero (0 : ℂ))
      (mul_left_cancel₀ (X_sub_C_ne_zero (η : ℂ)) ?_)
    rw [mul_left_comm, h2]
    simp only [C_0, C_neg, C_pow]
    ring
  simp only [turn_triplePoints]
  rw [h1, Finset.prod_congr rfl fun l hl => ?_, h3, Fin.prod_univ_three]
  · rw [if_pos rfl, if_neg (by simp [j]), if_pos rfl]
    simp only [cons_val_zero, cons_val_one, cons_val, map_mul, map_sub, map_one, map_neg]
    ring
  · simp only [Finset.mem_erase] at hl
    rw [if_neg fun h => hl.2.1 (Fin.ext h), if_neg fun h => hl.1 (Fin.ext h)]

theorem contDiff_turn_triplePoints (k : Fin (2 * n)) (ε : Bool) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
    turn (triplePoints k x.2) ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ε x.1 := by
  have h1 := (contDiff_halfTurn (ε := ε)).comp (contDiff_fst (F := ℝ))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ∀ l, ContDiff ℝ ∞ fun x : ℝ × ℝ => triplePoints k x.2 l := fun l => by
    unfold triplePoints
    split_ifs <;> fun_prop
  refine contDiff_pi.2 fun l => ?_
  simp only [turn_triplePoints]
  split_ifs
  · exact h2.mul h1
  · exact h2.mul (contDiff_const.sub h1)
  · exact Complex.ofRealCLM.contDiff.comp (h3 l)

theorem smul_graphArc {η : ℝ} (hη : 0 < η) (f : ℝ → ℝ) (l r : ℝ) :
    η • graphArc f l r = graphArc (fun x => η * f (x / η)) (η * l) (η * r) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨η * x, ⟨mul_le_mul_of_nonneg_left hx.1 hη.le, mul_le_mul_of_nonneg_left hx.2 hη.le⟩, ?_⟩
    apply Complex.ext <;> simp [hη.ne']
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨x / η, ⟨(le_div_iff₀' hη).2 hx.1, (div_le_iff₀' hη).2 hx.2⟩, rfl⟩, ?_⟩
    apply Complex.ext <;> simp [mul_div_cancel₀, hη.ne']

theorem neg_graphArc (f : ℝ → ℝ) (l r : ℝ) :
    -graphArc f l r = graphArc (fun x => -f (-x)) (-r) (-l) := by
  refine Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨x, hx, hxw⟩ := hw
    refine ⟨-x, ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, ?_⟩
    rw [← neg_neg w, ← hxw]
    apply Complex.ext <;> simp
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, ⟨le_neg_of_le_neg hx.2, neg_le_of_neg_le hx.1⟩, ?_⟩
    apply Complex.ext <;> simp

/-- **Half turns** of the second and the third of the three points. -/
theorem eventually_linkedAlong_turn {k : Fin (2 * n)} (hn : 1 ≤ n) (A : GradedSubmanifold n)
    (ε : Bool) {α : ℝ} (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 6) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
        HasTrace (turn (triplePoints k η) ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ε) p →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ x, 0 ≤ f x) → 0 < f 0 →
        (∃ ρ < η, ∀ x, ρ ≤ |x| → f x = 0) → (∀ x ∈ graphArc f (-η) η, ‖x‖ ≤ η) →
        ∀ {b}, IsGrading (fibreVolume (n + 1))
          (arcBundle (seenFrom k) k (-η ^ 2) 0 (sideArc false η) A.carrier) b →
        (∀ Q ∈ A.carrier, ∀ x : ℝ, x = 0 ∨ x = -η →
          |b (arcPole (seenFrom k) k (-η ^ 2) x Q) - (A.grading Q + α)| ≤ δ) →
        ∃ b', LinkedAlong p (arcBundle (seenFrom k) k (-η ^ 2) 0 (sideArc false η) A.carrier) b
            (arcBundle (seenFrom k) k (-η ^ 2) 0 (turnedArc ε (graphArc f (-η) η)) A.carrier) b' ∧
          ∀ Q ∈ A.carrier, ∀ x : ℝ, x = η ∨ x = -η →
            |b' (arcPole (seenFrom k) k (-η ^ 2) x Q) - (A.grading Q + α)| ≤ 3 * δ := by
  have hA := A.isExactPath
  simp only [← fibre_seenFrom (k := k) hn] at hA
  let z : ℝ → Fin 3 → ℂ := fun s => ![-1, halfTurn ε s, 1 - halfTurn ε s]
  have hz : ContDiff ℝ ∞ z := contDiff_pi.2 fun j => by
    fin_cases j
    exacts [contDiff_const, contDiff_halfTurn, contDiff_const.sub contDiff_halfTurn]
  filter_upwards [eventually_linkedAlong_graphArc hn injective_seenFrom seenFrom_self hA
    A.isGrading hz (fun s => by simp [z, Fin.sum_univ_three]) (contDiff_turn_triplePoints k ε)
    (fun s η => prod_X_sub_C_turn k ε s η) hα hδ hδ' (fun _ => rfl) (fun _ => rfl),
    self_mem_nhdsWithin] with η H hη x y p hp f hf hf0 hf1 ⟨ρ, hρ, hfρ⟩ hf2 b hb hbα
  have hη : 0 < η := hη
  have hσ : (if ε then 1 else -1 : ℝ) * (if ε then 1 else -1) = 1 := by cases ε <;> simp
  have hσ' : |(if ε then 1 else -1 : ℝ)| = 1 := by cases ε <;> simp
  let g : ℝ → ℝ := fun x => (if ε then 1 else -1) * (f ((if ε then 1 else -1) * (η * x)) / η)
  have hρ0 : 0 < ρ := by
    by_contra h
    exact hf1.ne' (hfρ 0 (by simpa using h))
  have hx : ∀ x, |(if ε then 1 else -1) * (η * x)| = η * |x| := fun x => by
    rw [abs_mul, hσ', one_mul, abs_mul, abs_of_pos hη]
  have hg : ∀ x, ρ / η ≤ |x| → g x = 0 := fun x h => by
    simp only [g]
    rw [hfρ, zero_div, mul_zero]
    rw [hx, ← div_le_iff₀' hη]
    exact h
  have hg0 : ∀ x, 0 ≤ (if ε then 1 else -1) * g x := fun x => by
    rw [← mul_assoc, hσ, one_mul]
    exact div_nonneg (hf0 _) hη.le
  have hg1 : g 0 ≠ 0 := by
    simp only [g, mul_zero]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hσ) (div_pos hf1 hη).ne'
  have hg2 : ∀ x ∈ Icc (-1 : ℝ) 1, x ^ 2 + g x ^ 2 ≤ 1 := fun x h => by
    have h1 : |(if ε then 1 else -1) * (η * x)| ≤ η := by
      rw [hx]
      exact mul_le_of_le_one_right hη.le (abs_le.2 h)
    have h2 := (sq_le_sq₀ (norm_nonneg _) hη.le).2 (hf2 _ ⟨_, abs_le.1 h1, rfl⟩)
    rw [Complex.sq_norm, Complex.normSq_mk] at h2
    have h3 : x ^ 2 + g x ^ 2 =
        (((if ε then 1 else -1) * (η * x)) * ((if ε then 1 else -1) * (η * x)) +
          f ((if ε then 1 else -1) * (η * x)) * f ((if ε then 1 else -1) * (η * x))) / η ^ 2 := by
      simp only [g]
      generalize f _ = y
      field_simp
      linear_combination -(x ^ 2 * η ^ 2) * hσ + y ^ 2 * hσ
    rw [h3, div_le_one (pow_pos hη 2)]
    exact h2
  obtain ⟨F, hF, hF0, hF1, hF2⟩ := exists_graph_halfTurn (ε := ε) (g := g) (by fun_prop)
    ⟨div_pos hρ0 hη, (div_lt_one hη).2 hρ⟩ hg hg0 hg1 hg2
  have h0 : η • graphArc (fun x => F (0, x)) (z 0 0).re (z 0 1).re = sideArc false η := by
    rw [smul_graphArc hη, sideArc, if_neg (by simp)]
    congr 1
    · funext x
      simp [hF0]
    · simp [z]
    · simp [z, halfTurn_zero]
  have h1 : η • graphArc (fun x => F (1, x)) (z 1 0).re (z 1 1).re =
      turnedArc ε (graphArc f (-η) η) := by
    have h1 : (z 1 0).re = -1 ∧ (z 1 1).re = 1 := by simp [z, halfTurn_one]
    rw [smul_graphArc hη, h1.1, h1.2, mul_one, mul_neg_one, turnedArc]
    simp only [hF1, g, mul_div_cancel₀ _ hη.ne']
    cases ε
    · rw [if_neg (by simp), neg_graphArc, neg_neg]
      congr 1
      funext x
      simp [mul_div_cancel₀ _ hη.ne']
    · rw [if_pos rfl]
      congr 1
      funext x
      simp [mul_div_cancel₀ _ hη.ne']
  have e0 : (η : ℂ) ^ 2 * (z 0 0 * z 0 1 + z 0 0 * z 0 2 + z 0 1 * z 0 2) = -η ^ 2 ∧
      (η : ℂ) ^ 3 * (z 0 0 * z 0 1 * z 0 2) = 0 := by simp [z, halfTurn_zero]
  have e1 : (η : ℂ) ^ 2 * (z 1 0 * z 1 1 + z 1 0 * z 1 2 + z 1 1 * z 1 2) = -η ^ 2 ∧
      (η : ℂ) ^ 3 * (z 1 0 * z 1 1 * z 1 2) = 0 := by simp [z, halfTurn_one]
  have hj : ∀ {j : Fin 3}, j ≠ 2 → j = 0 ∨ j = 1 := fun h => by omega
  have H := H hp hF (fun s hs => ⟨(hF2 s hs).1, fun j h2 => ?_, (hF2 s hs).2.2.2⟩) (fun _ => rfl)
    (b := b)
  · beta_reduce at H
    rw [e0.1, e0.2, e1.1, e1.2, h0, h1] at H
    have hb' : ∀ Q ∈ A.carrier, ∀ j : Fin 3, j ≠ 2 →
        |b (arcPole (seenFrom k) k (-η ^ 2) (η * z 0 j) Q) - (A.grading Q + α)| ≤ δ := by
      intro Q hQ j h2
      obtain rfl | rfl := hj h2
      · have h3 := hbα Q hQ (-η) (.inr rfl)
        simpa [z] using h3
      · have h3 := hbα Q hQ 0 (.inl rfl)
        simpa [z, halfTurn_zero] using h3
    obtain ⟨b', hL, hb'⟩ := H hb hb'
    refine ⟨b', hL, fun Q hQ x hx => ?_⟩
    rcases hx with rfl | rfl
    · have h3 := hb' Q hQ 1 (by decide)
      simpa [z, halfTurn_one] using h3
    · have h3 := hb' Q hQ 0 (by decide)
      simpa [z] using h3
  · obtain rfl | rfl := hj h2
    · have h3 : (z s 0).re = -1 ∧ (z s 0).im = 0 := by simp [z]
      rw [h3.1, h3.2]
      exact ⟨(hF2 s hs).2.1.1.symm, (hF2 s hs).2.1.2⟩
    · exact ⟨(hF2 s hs).2.2.1.1.symm, (hF2 s hs).2.2.1.2⟩


end SymplecticKhovanov
