/-
Orbits of the model field followed backwards from the side of the new box.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree.Box
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.PushField

/-!
# Backwards orbits of the field of a birth of indices two and three

Followed backwards, an orbit of the model field from a point with `p₁² + p₂² = 1` keeps the
direction of `(p₁, p₂)` and the product of its length with `p₃`; the length does not decrease and
stays below `55`.  The function with the pair falls at a positive rate as long as `p₀ ≥ -69`, so the
orbit gets below the level `flat = -100000` inside the ball of radius `110`.

## Main results

* `HandleCalculus.Cerf.back_invariants`: the invariants of a backwards orbit.
* `HandleCalculus.Cerf.exists_back_crossing`: the crossing with a level below.
-/

noncomputable section

open Set Filter Metric Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The squared length of the two coordinates of negative sign. -/
def radSq (p : Space 3) : ℝ := p 1 ^ 2 + p 2 ^ 2

theorem blockCutoff_two (p : Space 3) : blockCutoff (morseSign 2) p =
    squareCutoff (p 0 ^ 2) * squareCutoff (radSq p) * squareCutoff (p 3 ^ 2) := by
  have e1 : (transSq p - transForm (morseSign 2) p) / 2 = radSq p := by
    rw [transSq_three, transForm_two, radSq]; ring
  have e2 : (transSq p + transForm (morseSign 2) p) / 2 = p 3 ^ 2 := by
    rw [transSq_three, transForm_two]; ring
  rw [blockCutoff, e1, e2]

theorem flowField_two (p : Space 3) : flowField (morseSign 2) p =
    !₂[blockCutoff (morseSign 2) p * ((p 0 ^ 2 - 1) / 2) + (1 - blockCutoff (morseSign 2) p),
      -(blockCutoff (morseSign 2) p * p 1), -(blockCutoff (morseSign 2) p * p 2),
      blockCutoff (morseSign 2) p * p 3] := by
  rw [flowField, axisField_two]
  ext i
  fin_cases i <;> simp

theorem norm_sq_three (p : Space 3) : ‖p‖ ^ 2 = p 0 ^ 2 + (radSq p + p 3 ^ 2) := by
  rw [norm_sq_eq, transSq_three, radSq]

theorem flat_two (p : Space 3) :
    flat (morseSign 2) p = p 0 ^ 3 / 3 + p 0 + (p 3 ^ 2 - radSq p) := by
  rw [flat, transForm_two, radSq]
  ring

theorem ne_axisPoint_of_radSq {p : Space 3} (hp : radSq p ≠ 0) (u : ℝ) : p ≠ axisPoint 3 u :=
  fun e => hp (by simp [e, radSq, axisPoint])

end BirthModel

namespace Cerf

open BirthModel

/-- A function with zero derivative on an interval is constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {τ : ℝ} (h : ∀ σ ∈ Icc 0 τ, HasDerivAt f 0 σ)
    {σ : ℝ} (hσ : σ ∈ Icc 0 τ) : f σ = f 0 :=
  constant_of_has_deriv_right_zero (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (h _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) σ hσ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hφ : IsFlowOf φ Y)
  (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
    differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 2) (ψ x))
include hψ hφ hread

/-- A backwards orbit in the chart follows the negative of the model field. -/
theorem hasDerivAt_back {x : M} {σ : ℝ} (h : φ (-σ) x ∈ ψ.source)
    (hn : ‖ψ (φ (-σ) x)‖ ≤ 110) :
    HasDerivAt (fun r => ψ (φ (-r) x)) (-flowField (morseSign 2) (ψ (φ (-σ) x))) σ := by
  have h1 := hφ.hasDerivAt_chart hψ (x := x) (t := -σ) h
  rw [chartVelocity, ψ.left_inv h, hread _ h hn] at h1
  simpa [Function.comp_def] using h1.scomp σ (hasDerivAt_neg σ)

/-- The invariants of an orbit followed backwards inside the ball of radius `110`. -/
theorem back_invariants {x : M} {τ : ℝ}
    (hin : ∀ σ ∈ Icc 0 τ, φ (-σ) x ∈ ψ.source ∧ ‖ψ (φ (-σ) x)‖ ≤ 110)
    (hr0 : radSq (ψ x) = 1) (hu0 : ψ x 0 ≤ 2) :
    MonotoneOn (fun σ => radSq (ψ (φ (-σ) x))) (Icc 0 τ) ∧
    ∀ σ ∈ Icc 0 τ, ψ (φ (-σ) x) 0 ≤ 2 ∧ 1 ≤ radSq (ψ (φ (-σ) x)) ∧
      radSq (ψ (φ (-σ) x)) ≤ 3025 ∧
      ψ (φ (-σ) x) 1 = √(radSq (ψ (φ (-σ) x))) * ψ x 1 ∧
      ψ (φ (-σ) x) 2 = √(radSq (ψ (φ (-σ) x))) * ψ x 2 ∧
      √(radSq (ψ (φ (-σ) x))) * ψ (φ (-σ) x) 3 = ψ x 3 := by
  set q : ℝ → BirthModel.Space 3 := fun σ => ψ (φ (-σ) x) with hq
  have hq0 : q 0 = ψ x := by simp [q, hφ.map_zero]
  set χ : ℝ → ℝ := fun σ => blockCutoff (morseSign 2) (q σ)
  have hχ : ∀ σ, 0 ≤ χ σ ∧ χ σ ≤ 1 := fun σ => blockCutoff_mem_Icc _ _
  have hd : ∀ i, ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r i)
      (-flowField (morseSign 2) (q σ) i) σ := fun i σ hσ => by
    have h := hasDerivAt_back hψ hφ hread (hin σ hσ).1 (hin σ hσ).2
    exact ((EuclideanSpace.proj i : BirthModel.Space 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt σ h
      : _)
  have hd0 : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r 0)
      (-(χ σ * ((q σ 0 ^ 2 - 1) / 2) + (1 - χ σ))) σ := fun σ hσ =>
    (hd 0 σ hσ).congr_deriv (by simp [flowField_two, χ])
  have hd1 : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r 1) (χ σ * q σ 1) σ := fun σ hσ =>
    (hd 1 σ hσ).congr_deriv (by simp [flowField_two, χ])
  have hd2 : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r 2) (χ σ * q σ 2) σ := fun σ hσ =>
    (hd 2 σ hσ).congr_deriv (by simp [flowField_two, χ])
  have hd3 : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r 3) (-(χ σ * q σ 3)) σ := fun σ hσ =>
    (hd 3 σ hσ).congr_deriv (by simp [flowField_two, χ])
  have hR : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => radSq (q r)) (2 * χ σ * radSq (q σ)) σ :=
    fun σ hσ => (((hd1 σ hσ).pow 2).add ((hd2 σ hσ).pow 2)).congr_deriv (by
      simp [radSq]; ring)
  have hmono : MonotoneOn (fun r => radSq (q r)) (Icc 0 τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
      (fun σ hσ => (hR σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ => (hR σ (interior_subset hσ)).hasDerivWithinAt) fun σ _ => ?_
    have h2 : 0 ≤ radSq (q σ) := by simp only [radSq]; positivity
    exact mul_nonneg (mul_nonneg zero_le_two (hχ σ).1) h2
  have hge : ∀ σ ∈ Icc 0 τ, 1 ≤ radSq (q σ) := fun σ hσ => by
    have h := hmono (left_mem_Icc.2 (hσ.1.trans hσ.2)) hσ hσ.1
    simp only [hq0, hr0] at h
    exact h
  have hg : ∀ y : ℝ, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have hle : ∀ σ ∈ Icc 0 τ, radSq (q σ) ≤ 3025 := by
    intro σ hσ
    have h := eq_of_hasDerivAt_zero (f := fun r => smoothTransition (radSq (q r) - 3025))
      (fun r hr => ((hg _).comp r ((hR r hr).sub_const 3025)).congr_deriv (by
        rcases le_or_gt (radSq (q r) - 3025) 0 with hy | hy
        · rw [Real.deriv_smoothTransition_of_nonpos hy, zero_mul]
        · have h0 : χ r = 0 := by
            simp only [χ]
            rw [blockCutoff_two, squareCutoff_eq_zero (x := radSq (q r)) (by linarith)]
            ring
          simp [h0])) hσ
    simp only [hq0, hr0] at h
    rw [smoothTransition.zero_of_nonpos (by norm_num : (1 : ℝ) - 3025 ≤ 0),
      smoothTransition.zero_iff_nonpos] at h
    linarith
  have hu : ∀ σ ∈ Icc 0 τ, q σ 0 ≤ 2 := by
    intro σ hσ
    have hd' := fun r (hr : r ∈ Icc 0 τ) => (hg _).comp r ((hd0 r hr).sub_const 2)
    have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun r hr => (hd' r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd' r (interior_subset hr)).hasDerivWithinAt) (fun r _ => by
        rcases le_or_gt (q r 0 - 2) 0 with hy | hy
        · rw [Real.deriv_smoothTransition_of_nonpos hy, zero_mul]
        · refine mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg ?_
          have := mul_nonneg (hχ r).1 (show 0 ≤ (q r 0 ^ 2 - 1) / 2 by nlinarith)
          linarith [(hχ r).2]) (left_mem_Icc.2 (hσ.1.trans hσ.2)) hσ hσ.1
    have h0 : smoothTransition (q σ 0 - 2) = 0 := le_antisymm (le_of_le_of_eq h (by
      simp only [comp_apply, hq0]
      exact smoothTransition.zero_of_nonpos (by linarith))) (smoothTransition.nonneg _)
    rw [smoothTransition.zero_iff_nonpos] at h0
    linarith
  have hs : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => √(radSq (q r))) (χ σ * √(radSq (q σ))) σ :=
    fun σ hσ => by
    have h0 : 0 < radSq (q σ) := one_pos.trans_le (hge σ hσ)
    refine ((hR σ hσ).sqrt h0.ne').congr_deriv ?_
    rw [div_eq_iff (by positivity)]
    linear_combination (-(2 * χ σ)) * Real.mul_self_sqrt h0.le
  have hdir : ∀ i, (∀ σ ∈ Icc 0 τ, HasDerivAt (fun r => q r i) (χ σ * q σ i) σ) →
      ∀ σ ∈ Icc 0 τ, q σ i = √(radSq (q σ)) * ψ x i := fun i hi σ hσ => by
    have h := eq_of_hasDerivAt_zero (f := fun r => q r i / √(radSq (q r))) (fun r hr =>
      ((hi r hr).div (hs r hr) (Real.sqrt_pos.2 (one_pos.trans_le (hge r hr))).ne').congr_deriv
        (by rw [div_eq_zero_iff]; left; ring)) hσ
    simp only [hq0, hr0, Real.sqrt_one, div_one] at h
    rw [← h, mul_div_cancel₀ _ (Real.sqrt_pos.2 (one_pos.trans_le (hge σ hσ))).ne']
  refine ⟨hmono, fun σ hσ => ⟨hu σ hσ, hge σ hσ, hle σ hσ, hdir 1 hd1 σ hσ, hdir 2 hd2 σ hσ, ?_⟩⟩
  have h := eq_of_hasDerivAt_zero (f := fun r => √(radSq (q r)) * q r 3) (fun r hr =>
    ((hs r hr).mul (hd3 r hr)).congr_deriv (by ring)) hσ
  simpa [hq0, hr0, q] using h

/-- An orbit followed backwards from a point near the new box crosses a cut which is the level
`flat = -100000` in the chart, inside the ball of radius `110`. -/
theorem exists_back_crossing [T2Space M] (ht : closedBall 0 128 ⊆ ψ.target) {h : M → ℝ}
    (hh : Continuous h) {a : ℝ} (ha : 0 < a)
    (hcut : ∀ x ∈ ψ.source, h x = a * (flat (morseSign 2) (ψ x) + 100000)) {x : M}
    (hx : x ∈ ψ.source) (hr0 : radSq (ψ x) = 1) (hu0 : ψ x 0 ∈ Icc (0 : ℝ) 2)
    (hv0 : |ψ x 3| ≤ 1) :
    ∃ τ, 0 ≤ τ ∧ h (φ (-τ) x) = 0 ∧
      ∀ σ ∈ Icc 0 τ, φ (-σ) x ∈ ψ.source ∧ ‖ψ (φ (-σ) x)‖ ≤ 110 := by
  set C := ψ.symm '' (closedBall 0 110 ∩ {p | -69 ≤ p 0})
  have hKt : closedBall (0 : BirthModel.Space 3) 110 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans ht
  have hKc : IsCompact (closedBall (0 : BirthModel.Space 3) 110 ∩ {p | -69 ≤ p 0}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hC : IsClosed C := (hKc.image_of_continuousOn
    (ψ.continuousOn_symm.mono (inter_subset_left.trans hKt))).isClosed
  have hCmem : ∀ {y}, y ∈ C ↔ y ∈ ψ.source ∧ ‖ψ y‖ ≤ 110 ∧ -69 ≤ ψ y 0 := fun {y} => by
    constructor
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      rw [ψ.right_inv (hKt hp)]
      exact ⟨ψ.map_target (hKt hp), mem_closedBall_zero_iff.1 hp, hp'⟩
    · exact fun ⟨hy, hn, h69⟩ => ⟨ψ y, ⟨mem_closedBall_zero_iff.2 hn, h69⟩, ψ.left_inv hy⟩
  have hγ : Continuous fun σ : ℝ => φ (-σ) x :=
    hφ.continuous.comp (continuous_neg.prodMk continuous_const)
  have hx0 : x ∈ C := by
    refine hCmem.2 ⟨hx, ?_, by linarith [hu0.1]⟩
    have hn := norm_sq_three (ψ x)
    obtain ⟨hv1, hv2⟩ := abs_le.1 hv0
    nlinarith [hu0.1, hu0.2, norm_nonneg (ψ x)]
  have hinv : ∀ {τ}, (∀ σ ∈ Icc 0 τ, φ (-σ) x ∈ C) → ∀ σ ∈ Icc 0 τ, ψ (φ (-σ) x) 0 ≤ 2 ∧
      1 ≤ radSq (ψ (φ (-σ) x)) ∧ radSq (ψ (φ (-σ) x)) ≤ 3025 ∧ ψ (φ (-σ) x) 3 ^ 2 ≤ 1 := by
    intro τ hτ σ hσ
    obtain ⟨hu, h1, h2, -, -, h3⟩ := (back_invariants hψ hφ hread
      (fun s hs => ⟨(hCmem.1 (hτ s hs)).1, (hCmem.1 (hτ s hs)).2.1⟩) hr0 hu0.2).2 σ hσ
    refine ⟨hu, h1, h2, ?_⟩
    have hsq : radSq (ψ (φ (-σ) x)) * ψ (φ (-σ) x) 3 ^ 2 = ψ x 3 ^ 2 := by
      rw [← h3, mul_pow, Real.sq_sqrt (zero_le_one.trans h1)]
    nlinarith [abs_le.1 hv0, sq_nonneg (ψ (φ (-σ) x) 3)]
  obtain ⟨B, hB, hB0, hBC⟩ : ∃ B, 0 ≤ B ∧ ψ (φ (-B) x) 0 = -69 ∧
      ∀ σ ∈ Icc 0 B, φ (-σ) x ∈ C := by
    set s := {σ : ℝ | 0 ≤ σ ∧ φ (-σ) x ∉ C}
    have hne : s.Nonempty := by
      by_contra hemp
      have hall : ∀ σ : ℝ, 0 ≤ σ → φ (-σ) x ∈ C := fun σ hσ => by
        by_contra h'
        exact hemp ⟨σ, hσ, h'⟩
      set L := closedBall (0 : BirthModel.Space 3) 110 ∩ {p | -69 ≤ p 0} ∩ {p | 1 ≤ radSq p}
      have hLc : IsCompact L :=
        hKc.inter_right (isClosed_le continuous_const (by unfold radSq; fun_prop))
      have hmem : ∀ σ : ℝ, 0 ≤ σ → ψ (φ (-σ) x) ∈ L := fun σ hσ =>
        have h' := hCmem.1 (hall σ hσ)
        ⟨⟨mem_closedBall_zero_iff.2 h'.2.1, h'.2.2⟩,
          (hinv (fun r hr => hall r hr.1) σ ⟨hσ, le_rfl⟩).2.1⟩
      have hLne : L.Nonempty := ⟨_, hmem 0 le_rfl⟩
      set H := height (morseSign (n := 3) 2) 0
      have hH : ContDiff ℝ ∞ H := contDiff_height _ _
      set D : BirthModel.Space 3 → ℝ := fun p => fderiv ℝ H p (flowField (morseSign 2) p)
      have hDc : Continuous D :=
        (hH.continuous_fderiv (by simp)).clm_apply (contDiff_flowField _).continuous
      obtain ⟨p₀, hp₀, hmin⟩ := hLc.exists_isMinOn hLne hDc.continuousOn
      obtain ⟨p₁, hp₁, hbot⟩ := hLc.exists_isMinOn hLne hH.continuous.continuousOn
      have hδ : 0 < D p₀ := by
        have hr : radSq p₀ ≠ 0 := by
          have : 1 ≤ radSq p₀ := hp₀.2
          linarith
        exact fderiv_height_flowField_pos (morseSign_sq 2) (ne_axisPoint_of_radSq hr 1)
          (ne_axisPoint_of_radSq hr (-1))
      have hd : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt (fun r => H (ψ (φ (-r) x)) + D p₀ * r)
          (-D (ψ (φ (-σ) x)) + D p₀) σ := fun σ hσ => by
        have h' := hCmem.1 (hall σ hσ)
        have h1 := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt σ
          (hasDerivAt_back hψ hφ hread h'.1 h'.2.1)
        exact (h1.add ((hasDerivAt_id σ).const_mul (D p₀))).congr_deriv (by simp [D])
      set T := (H (ψ x) - H p₁ + 1) / D p₀
      have hT : 0 ≤ T := by
        have : H p₁ ≤ H (ψ x) := by simpa [hφ.map_zero] using hbot (hmem 0 le_rfl)
        positivity
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun σ hσ => (hd σ hσ.1).continuousAt.continuousWithinAt)
        (fun σ hσ => (hd σ (interior_subset hσ).1).hasDerivWithinAt)
        (fun σ hσ => by
          have : D p₀ ≤ D (ψ (φ (-σ) x)) := hmin (hmem σ (interior_subset hσ).1)
          linarith)
        (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
      have hT' : D p₀ * T = H (ψ x) - H p₁ + 1 := mul_div_cancel₀ _ hδ.ne'
      simp only [neg_zero, hφ.map_zero, mul_zero, add_zero] at hanti
      have : H p₁ ≤ H (ψ (φ (-T) x)) := hbot (hmem T hT)
      linarith
    have hsb : BddBelow s := ⟨0, fun σ hσ => hσ.1⟩
    set B := sInf s
    have hB : 0 ≤ B := le_csInf hne fun σ hσ => hσ.1
    have hlt : ∀ σ ∈ Ico 0 B, φ (-σ) x ∈ C := fun σ hσ => by
      by_contra h'
      exact (csInf_le hsb ⟨hσ.1, h'⟩).not_gt hσ.2
    have hBC : φ (-B) x ∈ C := by
      rcases hB.eq_or_lt with e | hpos
      · simpa [← e, hφ.map_zero] using hx0
      · exact (hC.preimage hγ).closure_subset_iff.2 hlt
          (by rw [closure_Ico hpos.ne]; exact right_mem_Icc.2 hB)
    have hle : ∀ σ ∈ Icc 0 B, φ (-σ) x ∈ C := fun σ hσ =>
      hσ.2.eq_or_lt.elim (fun e => e ▸ hBC) fun hlt' => hlt σ ⟨hσ.1, hlt'⟩
    refine ⟨B, hB, ?_, hle⟩
    by_contra hne69
    obtain ⟨hsrc, -, h69⟩ := hCmem.1 hBC
    obtain ⟨hu, h1, h2, h3⟩ := hinv hle B (right_mem_Icc.2 hB)
    have hgt : -69 < ψ (φ (-B) x) 0 := h69.lt_of_ne fun e => hne69 e.symm
    have hn : ‖ψ (φ (-B) x)‖ < 110 := by
      have := norm_sq_three (ψ (φ (-B) x))
      nlinarith [norm_nonneg (ψ (φ (-B) x))]
    have hev : ∀ᶠ σ in 𝓝 B, φ (-σ) x ∈ C := by
      have hc : ContinuousAt (fun σ => ψ (φ (-σ) x)) B :=
        ContinuousAt.comp (x := B) (g := ψ) (ψ.continuousAt hsrc) hγ.continuousAt
      filter_upwards [hγ.continuousAt.eventually (ψ.open_source.mem_nhds hsrc),
        hc.norm.eventually (eventually_lt_nhds hn),
        (((EuclideanSpace.proj 0 : BirthModel.Space 3 →L[ℝ] ℝ).continuous.continuousAt).comp
          hc).eventually (eventually_gt_nhds hgt)] with σ hs hn' hg
      exact hCmem.2 ⟨hs, hn'.le, le_of_lt hg⟩
    obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨σ, hσs, hσlt⟩ := exists_lt_of_csInf_lt hne (show sInf s < B + ε by linarith)
    refine hσs.2 ?_
    rcases lt_or_ge σ B with h' | h'
    · exact hle σ ⟨hσs.1, h'.le⟩
    · exact hεC (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hBn : h (φ (-B) x) ≤ 0 := by
    obtain ⟨hu, h1, h2, h3⟩ := hinv hBC B (right_mem_Icc.2 hB)
    rw [hcut _ (hCmem.1 (hBC B (right_mem_Icc.2 hB))).1, flat_two, hB0]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
  have hxp : 0 ≤ h (φ (-0) x) := by
    rw [neg_zero, hφ.map_zero, hcut x hx, flat_two, hr0]
    have h3 : 0 ≤ ψ x 0 ^ 3 := pow_nonneg hu0.1 3
    exact mul_nonneg ha.le (by linarith [hu0.1, sq_nonneg (ψ x 3)])
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' hB (hh.comp hγ).continuousOn ⟨hBn, hxp⟩
  exact ⟨τ, hτ.1, hτ0, fun σ hσ =>
    have h' := hCmem.1 (hBC σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
    ⟨h'.1, h'.2.1⟩⟩

end Cerf

end HandleCalculus

end
