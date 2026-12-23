/-
The sign of the product of the forms of the wheel.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelForm

/-!
# The sign of the wheel

The product of the volume forms of the wheel, times the plateaus of the first two boundary fields,
has one sign at all configurations of points off the boundary.

## Main results

* `FurtherProofs.SeamWheel.wedgeValue_wheelForm_frame`: the product as a product of derivatives.
* `FurtherProofs.SeamWheel.wedgeValue_wheelForm_nonneg`: **the sign.**
-/

open BVBFV Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {ρ : Equiv.Perm (Fin 3)} {r : Fin 3 → Fin 3} {P : ConfigurationVector 3 3 3}

/-- A factor that is zero makes the product zero. -/
theorem wedgeValue_wheelForm_eq_zero {t : Fin 7} (h : coordinateDet (wheelFactor ρ r P t) = 0)
    {N : ℕ} (w : Fin N → ConfigurationVector 3 3 3) : wedgeValue (wheelForm ρ r P) w = 0 :=
  wedgeValue_eq_zero_of_mem (q := 3) (List.mem_map.2 ⟨t, List.mem_finRange t, by rw [h]⟩) w

/-- The factor of a pair vanishes where the first component of its map does. -/
theorem coordinateDet_pairFactor_eq_zero {g : E₄ × E₄ → Fin 3 → ℝ} (hg : ∀ z, 0 ≤ g z 0)
    {p p' : Fin 3 ⊕ Fin 3} (h : g (configurationPosition p P, configurationPosition p' P) 0 = 0) :
    coordinateDet (pairFactor g p p' P) = 0 :=
  coordinateDet_eq_zero 0 0 fun e => by
    rw [zero_mul, zero_mul, add_zero]
    exact fderiv_apply_zero_of_nonneg hg h _

theorem cornerMap_nonneg {σ : E₄ → ℝ} (hσ : ∀ u, 0 ≤ σ u) {c a : Fin (3 + 1) → ℝ}
    {i j : Fin (3 + 1)} (z : E₄ × E₄) : 0 ≤ cornerMap σ c a i j z 0 :=
  mul_nonneg (mul_nonneg (mul_nonneg (window_nonneg _) (window_nonneg _)) (hσ _))
    (boxPlateau_nonneg _)

theorem lastMap_nonneg (z : E₄ × E₄) : 0 ≤ lastMap z 0 :=
  mul_nonneg (boxPlateau_nonneg _) (boxPlateau_nonneg _)

/-- All points are near when one of them is. -/
theorem abs_lt_hundred (hpos : ∀ v, 0 < P.1 v 0)
    (hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0)
    (hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0)
    (hs : scaleBox (P.1 (r 2)) ≠ 0) (v : Fin 3) (k : Fin (3 + 1)) : |P.1 v k| < 100 := by
  have hb := boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' hs)
  have b0 : |(1 : ℝ) * (P.1 (r 2) 0 - 0)| < 2 := hb 0
  have b1 : |(1 / 4 : ℝ) * (P.1 (r 2) 1 - 0)| < 2 := hb 1
  have b2 : |(1 : ℝ) * (P.1 (r 2) 2 - 0)| < 2 := hb 2
  have b3 : |(1 : ℝ) * (P.1 (r 2) 3 - 0)| < 2 := hb 3
  rw [abs_lt] at b0 b1 b2 b3
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := bounds_middleLow (hpos _) hml
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩⟩ := bounds_highLow (hpos _) hhl
  have p0 := hpos (ρ 0)
  obtain ⟨m, hm⟩ := ρ.surjective (r 2)
  rw [← hm] at b0 b1 b2 b3
  have hlow : P.1 (ρ 0) 0 < 2 ∧ (-12 < P.1 (ρ 0) 1 ∧ P.1 (ρ 0) 1 < 12) ∧
      (-12 < P.1 (ρ 0) 2 ∧ P.1 (ρ 0) 2 < 12) ∧ -12 < P.1 (ρ 0) 3 ∧ P.1 (ρ 0) 3 < 12 := by
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) m with rfl | rfl | rfl
    · exact ⟨by linarith only [b0.2], ⟨by linarith only [b1.1],
        by linarith only [b1.2]⟩, ⟨by linarith only [b2.1],
        by linarith only [b2.2]⟩, by linarith only [b3.1],
        by linarith only [b3.2]⟩
    · exact ⟨by linarith only [b0.2, h1, p0], ⟨by linarith only [b1.1, h4, b0.2, h1],
        by linarith only [b1.2, h3, p0]⟩, ⟨by linarith only [b2.1, h6, b0.2, h1],
        by linarith only [b2.2, h5, b0.2, h1]⟩, by linarith only [b3.1, h8, b0.2, h1],
        by linarith only [b3.2, h7, b0.2, h1]⟩
    · exact ⟨by linarith only [b0.2, g1, p0], ⟨by linarith only [b1.1, g4, b0.2, g1],
        by linarith only [b1.2, g3, p0]⟩, ⟨by linarith only [b2.1, g6, b0.2, g1],
        by linarith only [b2.2, g5, p0]⟩, by linarith only [b3.1, g8, b0.2, g1],
        by linarith only [b3.2, g7, b0.2, g1]⟩
  obtain ⟨l0, ⟨l1, l1'⟩, ⟨l2, l2'⟩, l3, l3'⟩ := hlow
  have key : ∀ u : E₄, -100 < u 0 ∧ u 0 < 100 → -100 < u 1 ∧ u 1 < 100 → -100 < u 2 ∧ u 2 < 100 →
      -100 < u 3 ∧ u 3 < 100 → ∀ k, |u k| < 100 := fun u a0 a1 a2 a3 k => by
    rw [abs_lt]
    fin_cases k
    exacts [a0, a1, a2, a3]
  obtain ⟨l, rfl⟩ := ρ.surjective v
  revert k
  fin_cases l
  · exact key (P.1 (ρ 0)) ⟨by linarith only [p0], by linarith only [l0]⟩
      ⟨by linarith only [l1], by linarith only [l1']⟩
      ⟨by linarith only [l2], by linarith only [l2']⟩
      ⟨by linarith only [l3], by linarith only [l3']⟩
  · exact key (P.1 (ρ 1)) ⟨by linarith only [h1, p0], by linarith only [h2, l0]⟩
      ⟨by linarith only [h3, l1, p0], by linarith only [h4, l1', l0]⟩
      ⟨by linarith only [h5, l2, l0], by linarith only [h6, l2', l0]⟩
      ⟨by linarith only [h7, l3, l0], by linarith only [h8, l3', l0]⟩
  · exact key (P.1 (ρ 2)) ⟨by linarith only [g1, p0], by linarith only [g2, l0]⟩
      ⟨by linarith only [g3, l1, p0], by linarith only [g4, l1', l0]⟩
      ⟨by linarith only [g5, l2, p0], by linarith only [g6, l2', l0]⟩
      ⟨by linarith only [g7, l3, l0], by linarith only [g8, l3', l0]⟩

/-- **The product on the frame**, where it is triangular. -/
theorem wedgeValue_wheelForm_frame (hpos : ∀ v, 0 < P.1 v 0) (h1 : ∀ v k, |P.1 v k| < 100)
    (hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0)
    (hhm : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 ≠ 0)
    (hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0)
    (hH : fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 1) = 0)
    (hK : fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
      (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 0) = 0) :
    wedgeValue (wheelForm ρ r P) (blockFrame (wheelFrame ρ P)) =
      fderiv ℝ (outerBox 2) (horizontalLift 3 (P.2 2)) (unit 1) *
        fderiv ℝ (outerBox 0) (horizontalLift 3 (P.2 0)) (unit 1) *
          fderiv ℝ (outerBox 1) (horizontalLift 3 (P.2 1)) (unit 1) *
      ((P.1 (ρ 0) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 0)) *
      ((P.1 (ρ 1) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 2)) *
      ((P.1 (ρ 0) 0)⁻¹ ^ 2 * (boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1]
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) *
          deriv Real.smoothTransition (P.1 (ρ 0) 1))) *
      (slopeBox 2 (horizontalLift 3 (P.2 2)) *
        (relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 0 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 0) +
          relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 1 *
            fderiv ℝ scaleBox (P.1 (r 2)) (unit 1))) := by
  refine (wedgeValue_blockFrame (wheelFrame ρ P) (wheelFactor ρ r P)
    (wheelFactor_wheelFrame_eq_zero hpos h1 hml hhm hhl hH hK)).trans ?_
  rw [Fin.prod_univ_seven, det_middleLow hpos h1 hml, det_highMiddle hpos h1 hhm,
    det_highLow hpos h1 hhl, det_last hpos]
  have e0 := det_boundary (π := wheelFactor ρ r P 0) 2 field_apply
  have h2 : ∀ v k, |P.1 v k| < 200 := fun v k => (h1 v k).trans (by norm_num)
  have e1 := det_boundary (π := wheelFactor ρ r P 1) 0 (firstLeaf_apply h2)
  have e2 := det_boundary (π := wheelFactor ρ r P 2) 1 (secondLeaf_apply h2)
  rw [← e0, ← e1, ← e2]
  rfl

/-- Bounds for a numerator as a bound for the quotient. -/
theorem abs_le_one_of_bounds {a c f t : ℝ} (ha : 0 < a) (hf : 0 < f)
    (h1 : (c - 1 / a) * f ≤ t) (h2 : t ≤ (c + 1 / a) * f) : |a * (f⁻¹ * t - c)| ≤ 1 := by
  rw [← le_div_iff₀ hf, div_eq_inv_mul t f] at h1
  rw [← div_le_iff₀ hf, div_eq_inv_mul t f] at h2
  rw [abs_mul, abs_of_pos ha, ← le_div_iff₀' ha, abs_le]
  constructor <;> linarith

theorem abs_relativePosition_zero_le {u v : E₄} {a c : ℝ} (ha : 0 < a) (hv : 0 < v 0)
    (h1 : (c - 1 / a) * v 0 ≤ u 0) (h2 : u 0 ≤ (c + 1 / a) * v 0) :
    |a * (relativePosition u v 0 - c)| ≤ 1 := by
  rw [relativePosition_apply_zero]
  exact abs_le_one_of_bounds ha hv h1 h2

theorem abs_relativePosition_le {u v : E₄} {k : Fin (3 + 1)} (hk : k ≠ 0) {a c : ℝ} (ha : 0 < a)
    (hv : 0 < v 0) (h1 : (c - 1 / a) * v 0 ≤ u k - v k) (h2 : u k - v k ≤ (c + 1 / a) * v 0) :
    |a * (relativePosition u v k - c)| ≤ 1 := by
  rw [relativePosition_apply hk]
  exact abs_le_one_of_bounds ha hv h1 h2

/-- When the middle point is not high enough the product vanishes; else the plateau of the edge to
the highest point is flat in the direction of the heights. -/
theorem coordinateDet_middleLow_eq_zero_or (hpos : ∀ v, 0 < P.1 v 0)
    (h1 : ∀ v k, |P.1 v k| < 100)
    (hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 ≠ 0)
    (hhm : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 ≠ 0)
    (hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 ≠ 0) :
    fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 1) = 0 ∧
    (coordinateDet (wheelFactor ρ r P 3) = 0 ∨
      2 ≤ relativePosition (P.1 (ρ 1)) (P.1 (ρ 0)) 0 ∧
      fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 0) = 0) := by
  have p0 := hpos (ρ 0)
  have p1 := hpos (ρ 1)
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -⟩ := bounds_middleLow p0 hml
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -, -⟩ := bounds_highMiddle p1 hhm
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, -, -⟩ := bounds_highLow p0 hhl
  have hH : fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 1) = 0 :=
    fderiv_boxPlateau_single_eq_zero (abs_relativePosition_le (a := 5) (c := 1) (by decide)
      (by norm_num) p0 (by linarith only [c3, b4, a2, p0]) (by linarith only [c4, b3, a2, p0]))
  refine ⟨hH, (le_or_gt (P.1 (ρ 1) 0) (21 / 10 * P.1 (ρ 0) 0)).imp (fun h => ?_) fun h => ?_⟩
  · have h0 : fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 0) = 0 :=
      fderiv_boxPlateau_single_eq_zero (abs_relativePosition_zero_le (a := 10) (c := 2)
        (by norm_num) p0 (by linarith only [c1, b2, p0]) (by linarith only [h]))
    refine coordinateDet_eq_zero
      (fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 2))
      (fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
        (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 3)) fun δ => ?_
    rw [middleLow_apply p0 hml h1 δ rfl]
    generalize (P.1 (ρ 0) 0)⁻¹ • (δ.1 (ρ 1) - carry (P.1 (ρ 1)) (P.1 (ρ 0)) (δ.1 (ρ 0))) = m
    have hm : m = m 0 • unit 0 + m 1 • unit 1 + m 2 • unit 2 + m 3 • unit 3 := by
      ext i
      fin_cases i <;> simp
    show fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) m = _ * m 2 + _ * m 3
    conv_lhs => rw [hm]
    simp only [map_add, map_smul, smul_eq_mul, h0, hH]
    ring
  · refine ⟨?_, fderiv_boxPlateau_single_eq_zero (abs_relativePosition_zero_le (a := 2) (c := 8)
        (by norm_num) p1 (by linarith only [c1, a2, p0]) (by linarith only [c2, h, p0]))⟩
    rw [relativePosition_apply_zero, ← div_eq_inv_mul, le_div_iff₀ p0]
    linarith only [h, p0]

/-! ### The sign -/

/-- The outer plateau falls where its companion does not vanish. -/
theorem slopeBox_mul_fderiv_outerBox_nonpos (j : Fin 3) (w : E₄) :
    slopeBox j w * fderiv ℝ (outerBox j) w (unit 1) ≤ 0 := by
  rcases eq_or_ne (slopeBox j w) 0 with h | h
  · rw [h, zero_mul]
  · refine mul_nonpos_of_nonneg_of_nonpos (boxPlateau_nonneg _)
      (fderiv_boxPlateau_single_nonpos zero_le_one ?_)
    have h1 : |(1 : ℝ) * (w 1 - (10 * (j : ℕ) + 2))| < 2 :=
      boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' h) 1
    show (10 * (j : ℕ) : ℝ) ≤ w 1
    linarith [(abs_lt.1 h1).1]

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- The transition is flat except between zero and one. -/
theorem mem_Icc_of_deriv_smoothTransition_ne_zero {t : ℝ}
    (h : deriv Real.smoothTransition t ≠ 0) : 0 ≤ t ∧ t ≤ 1 := by
  refine ⟨not_lt.1 fun h' => h ?_, not_lt.1 fun h' => h ?_⟩
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h'] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h'] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq, deriv_const]

/-- **The product has one sign.** -/
theorem wedgeValue_wheelForm_nonneg (hpos : ∀ v, 0 < P.1 v 0) :
    0 ≤ slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) *
      wedgeValue (wheelForm ρ r P) (blockFrame (wheelFrame ρ P)) := by
  have hσ : ∀ u : E₄, 0 ≤ Real.smoothTransition (u 1) := fun u => Real.smoothTransition.nonneg _
  by_cases hml : middleLowMap (P.1 (ρ 1), P.1 (ρ 0)) 0 = 0
  · rw [wedgeValue_wheelForm_eq_zero (t := 3) (coordinateDet_pairFactor_eq_zero
      (cornerMap_nonneg fun _ => zero_le_one) hml), mul_zero]
  by_cases hhm : highMiddleMap (P.1 (ρ 2), P.1 (ρ 1)) 0 = 0
  · rw [wedgeValue_wheelForm_eq_zero (t := 4) (coordinateDet_pairFactor_eq_zero
      (cornerMap_nonneg fun _ => zero_le_one) hhm), mul_zero]
  by_cases hhl : highLowMap (P.1 (ρ 2), P.1 (ρ 0)) 0 = 0
  · rw [wedgeValue_wheelForm_eq_zero (t := 5) (coordinateDet_pairFactor_eq_zero
      (cornerMap_nonneg hσ) hhl), mul_zero]
  by_cases hs : scaleBox (P.1 (r 2)) = 0
  · rw [wedgeValue_wheelForm_eq_zero (t := 6) (coordinateDet_pairFactor_eq_zero
      lastMap_nonneg ?_), mul_zero]
    show scaleBox (P.1 (r 2)) * _ = 0
    rw [hs, zero_mul]
  have h1 := abs_lt_hundred hpos hml hhl hs
  obtain ⟨hH, h3 | ⟨h2, hK⟩⟩ := coordinateDet_middleLow_eq_zero_or (r := r) hpos h1 hml hhm hhl
  · rw [wedgeValue_wheelForm_eq_zero h3, mul_zero]
  have p0 := hpos (ρ 0)
  have p1 := hpos (ρ 1)
  have i0 := inv_pos.2 p0
  have i1 := inv_pos.2 p1
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, -⟩ := bounds_middleLow p0 hml
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, -⟩ := bounds_highLow p0 hhl
  have f0 := slopeBox_mul_fderiv_outerBox_nonpos 0 (horizontalLift 3 (P.2 0))
  have f1 := slopeBox_mul_fderiv_outerBox_nonpos 1 (horizontalLift 3 (P.2 1))
  have f2 := slopeBox_mul_fderiv_outerBox_nonpos 2 (horizontalLift 3 (P.2 2))
  have f3 : (P.1 (ρ 0) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 (ρ 1)) (P.1 (ρ 0))) (unit 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (fderiv_boxPlateau_single_nonpos (by norm_num) h2)
  have f4 : (P.1 (ρ 1) 0)⁻¹ ^ 3 * fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
      (relativePosition (P.1 (ρ 2)) (P.1 (ρ 1))) (unit 2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (fderiv_boxPlateau_single_nonpos (zero_le_one (α := ℝ)) ?_)
    rw [relativePosition_apply (by decide)]
    exact mul_nonneg i1.le (by linarith only [c5, a6, p0])
  have f5 : (P.1 (ρ 0) 0)⁻¹ ^ 2 * (boxPlateau ![35 / 2, 1, 3, 0] ![10, 20, 1, 1]
        (relativePosition (P.1 (ρ 2)) (P.1 (ρ 0))) * deriv Real.smoothTransition (P.1 (ρ 0) 1)) *
      (relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 0 * fderiv ℝ scaleBox (P.1 (r 2)) (unit 0) +
          relativePosition (P.1 (r 2)) (P.1 (ρ 0)) 1 *
            fderiv ℝ scaleBox (P.1 (r 2)) (unit 1)) ≤ 0 := by
    rcases eq_or_ne (deriv Real.smoothTransition (P.1 (ρ 0) 1)) 0 with hd | hd
    · rw [hd, mul_zero, mul_zero, zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity)
      (mul_nonneg (boxPlateau_nonneg _) (deriv_smoothTransition_nonneg _))) ?_
    obtain ⟨d0, d1⟩ := mem_Icc_of_deriv_smoothTransition_ne_zero hd
    have b0 : |(1 : ℝ) * (P.1 (r 2) 0 - 0)| < 2 :=
      boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' hs) 0
    rw [abs_lt] at b0
    have hU : fderiv ℝ scaleBox (P.1 (r 2)) (unit 1) = 0 := by
      refine fderiv_boxPlateau_single_eq_zero ?_
      show |(1 / 4 : ℝ) * (P.1 (r 2) 1 - 0)| ≤ 1
      rw [abs_le]
      obtain ⟨m, hm⟩ := ρ.surjective (r 2)
      rw [← hm] at b0 ⊢
      rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) m with rfl | rfl | rfl
      · exact ⟨by linarith only [d0], by linarith only [d1]⟩
      · exact ⟨by linarith only [d0, a3, p0], by linarith only [d1, a4, a1, b0.2]⟩
      · exact ⟨by linarith only [d0, c3, p0], by linarith only [d1, c4, c1, b0.2]⟩
    rw [hU, mul_zero, add_zero, relativePosition_apply_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg i0.le (hpos _).le)
      (fderiv_boxPlateau_single_nonpos zero_le_one (hpos _).le)
  rw [wedgeValue_wheelForm_frame hpos h1 hml hhm hhl hH hK]
  have key := mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos f0 f1)
    (mul_nonneg_of_nonpos_of_nonpos f2 f3)) (mul_nonneg_of_nonpos_of_nonpos f4 f5)
  refine key.trans_eq ?_
  ring

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
