/-
Borders of the two pieces as blocks of the patching at an end of a punctured strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceBorder
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PointForms

/-!
# Blocks at an infinite end of a punctured strip

Vectors of the punctured strip inserted with it, or near their insertion, are blocks for long
necks, since their parts late in the end are short; evaluations at given points are seen by that
piece alone.  Vectors of the strip inserted at the time `2 σ U` and evaluations at the moved points
are blocks of the exchanged patching.  So the borders of both pieces have blocks in the sense of
`FloerTheory.RectangleSigns.HasBlocks`.

## Main results

* `FloerTheory.RectangleSigns.exists_isBlock_main`, `FloerTheory.RectangleSigns.exists_isBlock_strip`:
  vectors near the inserted ones, with evaluations.
* `FloerTheory.RectangleSigns.hasBlocks_main`, `FloerTheory.RectangleSigns.hasBlocks_strip`: realised
  borders with evaluations have blocks.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {σ : ℤˣ} {U T : ℝ}

/-- The parts of a right-hand side late in both ends are short. -/
theorem exists_norm_tail_le (hp' : p ≠ ⊤) (e : Lp (Fin d → ℂ) p (puncturedMeasure C)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r : ℝ, 0 ≤ r ∧ ∀ r' ≥ r, ∃ u : Lp (Fin d → ℂ) p (puncturedMeasure C),
      ‖u‖ ≤ δ ∧ ∀ᵐ y ∂puncturedMeasure C, r' ≤ |y.2| → u y = e y := by
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' e (A := fun r => {t : ℝ | r ≤ |t|})
    (fun r => measurableSet_le measurable_const continuous_abs.measurable)
    fun t => (eventually_gt_atTop |t|).mono fun r hr => by simpa using hr
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const hδ)
  exact ⟨max r 0, le_max_right _ _, fun r' hr' =>
    ⟨u r', hr r' ((le_max_left _ _).trans hr'), hue r'⟩⟩

/-- A cut-off moves a right-hand side by no more than twice its part where the cut-off is not
one. -/
theorem norm_shiftValue_sub_le {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C χ τ) (hτ : τ = 0)
    {e u : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hu : ∀ᵐ y ∂puncturedMeasure C, χ y.2 ≠ 1 → u y = e y) : ‖shiftValue h e - e‖ ≤ 2 * ‖u‖ := by
  subst hτ
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (shiftValue h e) e, coeFn_shiftValue_smul h e, hu] with x e₁ e₂ e₃
  rw [e₁, Pi.sub_apply, e₂, scaleRatio_zero, one_smul, show moveTime 0 x = x by simp [moveTime]]
  by_cases hx : χ x.2 = 1
  · rw [hx, one_smul, sub_self, norm_zero]
    positivity
  · rw [e₃ hx, show χ x.2 • e x - e x = (χ x.2 - 1) • e x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
    rw [abs_one]
    linarith [h.isCutoff.abs_le_one x.2]

/-- The factor of the shifts of values of the end patchings. -/
theorem endShift_factor_le {D D' : Finset ℝ} (hD : D.card ≤ C.card) (hD' : D'.card ≤ C.card) :
    √(1 + 9 * D.card) * (1 + 9 * D'.card) ≤ (1 + 9 * (C.card : ℝ)) ^ 2 := by
  have a : (D.card : ℝ) ≤ C.card := by exact_mod_cast hD
  have a' : (D'.card : ℝ) ≤ C.card := by exact_mod_cast hD'
  have h1 : 1 ≤ 1 + 9 * (C.card : ℝ) := le_add_of_nonneg_right (by positivity)
  rw [pow_two]
  exact mul_le_mul (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) (by linarith)
    (by positivity) (by positivity)

/-- The bound on the shifts of values of the end patchings. -/
theorem norm_endShift_le {D D' : Finset ℝ} {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut D D' χ τ)
    (hD : D.card ≤ C.card) (hD' : D'.card ≤ C.card)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure D)) :
    ‖shiftValue h f‖ ≤ (1 + 9 * (C.card : ℝ)) ^ 2 * ‖f‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le h) f).trans
    (mul_le_mul_of_nonneg_right (endShift_factor_le hD hD') (norm_nonneg _))

variable {hC : IsSpaced C} {m n : ℕ}

/-- **Blocks of the punctured strip.** -/
theorem exists_isBlock_main (hp : 2 < p) (hp' : p ≠ ⊤)
    (e : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure C)) {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip C) (l : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∃ L : ℝ, ∀ (σ : ℤˣ) (U T : ℝ), L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (Ψ : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure C)),
      (∀ j, ‖Ψ j - (endPatching d p σ hC hU hT hF).cutE (e j)‖ ≤ a) →
        (endPatching d p σ hC hU hT hF).IsBlock e
          (fun i => (l i).comp (pointEval hp hp' (x i))) Ψ
          (fun i => (l i).comp (pointEval hp hp' (x i))) δ := by
  set N : ℝ := (1 + 9 * (C.card : ℝ)) ^ 2
  have hN : 1 ≤ N := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  choose r hr0 hr using fun j => exists_norm_tail_le hp' (e j)
    (show 0 < δ / (10 * N) by positivity)
  refine ⟨δ / (2 * N), by positivity, 1 + (∑ j, 2 * r j) + ∑ i, 2 * |(x i).2|,
    fun σ U T hTL hU hT hF Ψ hΨ => ?_⟩
  have s₀ : 0 ≤ ∑ j, 2 * r j := Finset.sum_nonneg fun j _ => by linarith [hr0 j]
  have s₁ : 0 ≤ ∑ i, 2 * |(x i).2| := Finset.sum_nonneg fun i _ => by positivity
  have hrT : ∀ j, r j ≤ T / 2 := fun j => by
    linarith [Finset.single_le_sum (f := fun j => 2 * r j) (fun j _ => by linarith [hr0 j])
      (Finset.mem_univ j)]
  have hxT : ∀ i, ((σ : ℤ) : ℝ) * (x i).2 < 2 * U - 3 * T / 2 := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => 2 * |(x i).2|) (fun i _ => by positivity)
      (Finset.mem_univ i)
    have h2 : ((σ : ℤ) : ℝ) * (x i).2 ≤ |(x i).2| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
    linarith
  have hfar : ∀ t : ℝ, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * t → T / 2 ≤ |t| := fun t ht => by
    rw [← one_mul |t|, ← abs_coe_units σ, ← abs_mul]
    exact le_trans (by linarith) (le_abs_self _)
  have hcut := isShiftCut_endCut_main (σ := σ) hU hT hF
  have hpart := isShiftCut_endPart_main (σ := σ) hU hT hF
  have hout := isShiftCut_endPart_strip (σ := σ) hU hT hF
  have n₁ := norm_endShift_le (C := C) (d := d) (p := p) hpart le_rfl (le_refl C.card)
  have n₂ := norm_endShift_le (C := C) (d := d) (p := p) hout le_rfl (by simp)
  have key : ∀ j, ‖(endPatching d p σ hC hU hT hF).resE (Ψ j) - e j‖ ≤ δ ∧
      ‖(endPatching d p σ hC hU hT hF).resE' (Ψ j)‖ ≤ δ := fun j => by
    obtain ⟨u, hu, hue⟩ := hr j (T / 2) (hrT j)
    have hc : ‖shiftValue hcut (e j) - e j‖ ≤ 2 * ‖u‖ := norm_shiftValue_sub_le hcut rfl
      (hue.mono fun y hy h => hy (hfar _ (not_lt.1 fun hlt => h (side_of_lt hT hlt).1)))
    have hp₁ : ‖shiftValue hpart (e j) - e j‖ ≤ 2 * ‖u‖ := norm_shiftValue_sub_le hpart rfl
      (hue.mono fun y hy h => hy (hfar _ (not_lt.1 fun hlt => h (side_of_lt hT hlt).2.2.1)))
    have hp₂ : ‖shiftValue hout (e j)‖ ≤ N * ‖u‖ := by
      refine (norm_shiftValue_le_of_eq hout (f := e j) (u := u)
        (hue.mono fun y hy h => hy (hfar _ ((side_support hT).2.2.2 (by simpa using h))))).trans
        (mul_le_mul_of_nonneg_right (endShift_factor_le le_rfl (by simp)) (norm_nonneg _))
    have hd : ‖Ψ j - e j‖ ≤ δ / (2 * N) + 2 * ‖u‖ := by
      rw [show Ψ j - e j = (Ψ j - shiftValue hcut (e j)) + (shiftValue hcut (e j) - e j) by abel]
      exact (norm_add_le _ _).trans (add_le_add (hΨ j) hc)
    have hu' : (5 * N) * ‖u‖ ≤ δ / 2 := by
      calc (5 * N) * ‖u‖ ≤ (5 * N) * (δ / (10 * N)) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = δ / 2 := by field_simp; ring
    have hN2 : N * (δ / (2 * N)) = δ / 2 := by field_simp
    constructor
    · show ‖shiftValue hpart (Ψ j) - e j‖ ≤ δ
      rw [show shiftValue hpart (Ψ j) - e j =
        shiftValue hpart (Ψ j - e j) + (shiftValue hpart (e j) - e j) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      nlinarith [n₁ (Ψ j - e j), norm_nonneg u]
    · show ‖shiftValue hout (Ψ j)‖ ≤ δ
      rw [show shiftValue hout (Ψ j) = shiftValue hout (Ψ j - e j) + shiftValue hout (e j) by
        rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      nlinarith [n₂ (Ψ j - e j), norm_nonneg u]
  refine ⟨fun j => (hΨ j).trans (div_le_self hδ.le (by linarith)), fun j => (key j).1,
    fun j => (key j).2, fun i η => ?_, fun i η => ?_, fun i η => ?_⟩
  · show l i (rep (shiftSections hcut η) (x i)) = l i (rep η (x i))
    rw [rep_shiftSections _ η (hx i), (side_of_lt hT (hxT i)).1, one_smul]
    simp [moveTime]
  · show l i (rep (shiftSections (isShiftCut_endCut_strip (σ := σ) hU hT hF) η) (x i)) = 0
    rw [rep_shiftSections _ η (hx i), (side_of_lt hT (hxT i)).2.1, zero_smul, map_zero]
  · show l i (rep η (x i)) = l i (rep (shiftSections hpart η) (x i))
    rw [rep_shiftSections _ η (hx i), (side_of_lt hT (hxT i)).2.2.1, one_smul]
    simp [moveTime]

/-- A moved point is no puncture. -/
theorem moved_mem_puncturedStrip (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) {x : ℝ × ℝ}
    (hx : x ∈ strip) (hxT : |x.2| ≤ T / 4) :
    (x.1, x.2 + sideShift σ U) ∈ puncturedStrip C ∧
      2 * U - T / 2 < ((σ : ℤ) : ℝ) * (x.2 + sideShift σ U) := by
  have hlt : 2 * U - T / 2 < ((σ : ℤ) : ℝ) * (x.2 + sideShift σ U) :=
    lt_mul_of_abs_sub_le (by linarith) (by simpa using hxT)
  refine ⟨mem_puncturedStrip_iff.2 ⟨⟨hx.1, mem_univ _⟩, fun c hc h => ?_⟩, hlt⟩
  have h2 : x.2 + sideShift σ U = c := (Prod.ext_iff.1 h).2
  rw [h2] at hlt
  have h3 : ((σ : ℤ) : ℝ) * c ≤ |c| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
  linarith [hF c hc]

/-- **Blocks of the strip at the end.** -/
theorem exists_isBlock_strip (hp : 2 < p) (hp' : p ≠ ⊤)
    (e : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ strip) (l : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∃ L : ℝ, ∀ (σ : ℤˣ) (U T : ℝ), L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (Ψ : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure C)),
      (∀ j, ‖Ψ j - (endPatching d p σ hC hU hT hF).cutE' (e j)‖ ≤ a) →
        (endPatching d p σ hC hU hT hF).swap.IsBlock e
          (fun i => (l i).comp (pointEval hp hp' (x i))) Ψ
          (fun i => (l i).comp (pointEval hp hp' ((x i).1, (x i).2 + sideShift σ U))) δ := by
  set N : ℝ := (1 + 9 * (C.card : ℝ)) ^ 2
  have hN : 1 ≤ N := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  choose r hr0 hr using fun j => exists_norm_tail_le hp' (e j)
    (show 0 < δ / (4 * N * N) by positivity)
  refine ⟨δ / (2 * N), by positivity, 1 + (∑ j, 4 * r j) + ∑ i, 4 * |(x i).2|,
    fun σ U T hTL hU hT hF Ψ hΨ => ?_⟩
  have s₀ : 0 ≤ ∑ j, 4 * r j := Finset.sum_nonneg fun j _ => by linarith [hr0 j]
  have s₁ : 0 ≤ ∑ i, 4 * |(x i).2| := Finset.sum_nonneg fun i _ => by positivity
  have hrT : ∀ j, r j ≤ T / 4 := fun j => by
    linarith [Finset.single_le_sum (f := fun j => 4 * r j) (fun j _ => by linarith [hr0 j])
      (Finset.mem_univ j)]
  have hxT : ∀ i, |(x i).2| ≤ T / 4 := fun i => by
    linarith [Finset.single_le_sum (f := fun i => 4 * |(x i).2|) (fun i _ => by positivity)
      (Finset.mem_univ i)]
  set τ := sideShift σ U with hτ
  have hin := isShiftCut_endCut_strip (σ := σ) hU hT hF
  have hout := isShiftCut_endPart_strip (σ := σ) hU hT hF
  have hself := isShiftCut_endPart_main (σ := σ) hU hT hF
  have n₁ := norm_endShift_le (C := C) (d := d) (p := p) hout le_rfl (by simp)
  have n₂ := norm_endShift_le (C := C) (d := d) (p := p) hself le_rfl (le_refl C.card)
  have n₃ := norm_endShift_le (C := C) (d := d) (p := p) hin (by simp) le_rfl
  have key : ∀ j, ‖(endPatching d p σ hC hU hT hF).resE' (Ψ j) - e j‖ ≤ δ ∧
      ‖(endPatching d p σ hC hU hT hF).resE (Ψ j)‖ ≤ δ := fun j => by
    obtain ⟨u, hu, hue⟩ := hr j (T / 4) (hrT j)
    have hnear : ∀ t, 2 * U - T / 2 < ((σ : ℤ) : ℝ) * t ∨ T / 4 ≤ |t - τ| := fun t =>
      (le_or_gt |t - τ| (T / 4)).imp (fun h => lt_mul_of_abs_sub_le (by linarith) h) le_of_lt
    have h1 : ‖shiftValue hout (shiftValue hin (e j)) - e j‖ ≤ 2 * ‖u‖ := by
      have hcut : GLUA.IsCutoff fun t => sidePart σ U T true (t + τ) :=
        hout.isCutoff
      have hfun : (fun t => sidePart σ U T true (t + τ) * sideCut σ U T true (t - -τ)) =
          fun t => sidePart σ U T true (t + τ) := funext fun t => by
        rw [sub_neg_eq_add, mul_comm]
        exact congrFun (sideCut_mul_sidePart σ U T true) (t + τ)
      have h'' : IsShiftCut (∅ : Finset ℝ) ∅
          (fun t => sidePart σ U T true (t + τ) * sideCut σ U T true (t - -τ)) (τ + -τ) :=
        ⟨hfun ▸ hcut, fun c hc => by simp at hc, fun c _ => by simp⟩
      rw [shiftValue_shiftValue hin hout h'']
      refine norm_shiftValue_sub_le h'' (add_neg_cancel τ) (hue.mono fun y hy h => hy ?_)
      refine (hnear (y.2 + τ)).elim (fun h' => absurd ?_ h) fun h' => by simpa using h'
      rw [congrFun hfun y.2]
      exact (side_of_gt hT h').2.2.2
    have h2 : ‖shiftValue hself (shiftValue hin (e j))‖ ≤ N * (N * ‖u‖) := by
      refine (norm_shiftValue_le_of_eq hself (f := shiftValue hin (e j)) (u := shiftValue hin u)
        ?_).trans (mul_le_mul (endShift_factor_le le_rfl (le_refl C.card))
          (n₃ u) (norm_nonneg _) (by positivity))
      filter_upwards [coeFn_shiftValue_smul hin (e j), coeFn_shiftValue_smul hin u,
        ae_moveTime hue C τ] with y e₁ e₂ e₃ hne
      rw [e₁, e₂, e₃ ((hnear y.2).elim
        (fun h => absurd (side_of_gt hT h).2.2.1 (by simpa using hne))
        fun h => by simpa [moveTime] using h)]
    have hu' : (2 * N * N) * ‖u‖ ≤ δ / 2 := by
      calc (2 * N * N) * ‖u‖ ≤ (2 * N * N) * (δ / (4 * N * N)) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = δ / 2 := by field_simp; ring
    have hN2 : N * (δ / (2 * N)) = δ / 2 := by field_simp
    have hΨ' : ‖Ψ j - shiftValue hin (e j)‖ ≤ δ / (2 * N) := hΨ j
    constructor
    · show ‖shiftValue hout (Ψ j) - e j‖ ≤ δ
      rw [show shiftValue hout (Ψ j) - e j = shiftValue hout (Ψ j - shiftValue hin (e j)) +
        (shiftValue hout (shiftValue hin (e j)) - e j) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      nlinarith [n₁ (Ψ j - shiftValue hin (e j)), norm_nonneg u, mul_le_mul hN hN zero_le_one
        (by linarith)]
    · show ‖shiftValue hself (Ψ j)‖ ≤ δ
      rw [show shiftValue hself (Ψ j) = shiftValue hself (Ψ j - shiftValue hin (e j)) +
        shiftValue hself (shiftValue hin (e j)) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      nlinarith [n₂ (Ψ j - shiftValue hin (e j)), norm_nonneg u]
  have hz := fun i => moved_mem_puncturedStrip (σ := σ) hU hT hF (hx i) (hxT i)
  refine ⟨fun j => (hΨ j).trans (div_le_self hδ.le (by linarith)), fun j => (key j).1,
    fun j => (key j).2, fun i η => ?_, fun i η => ?_, fun i η => ?_⟩
  · show l i (rep (shiftSections hin η) ((x i).1, (x i).2 + τ)) = l i (rep η (x i))
    rw [rep_shiftSections _ η (hz i).1, (side_of_gt hT (hz i).2).2.1, one_smul,
      show moveTime τ ((x i).1, (x i).2 + τ) = x i by simp [moveTime]]
  · show l i (rep (shiftSections (isShiftCut_endCut_main (σ := σ) hU hT hF) η)
      ((x i).1, (x i).2 + τ)) = 0
    rw [rep_shiftSections _ η (hz i).1, (side_of_gt hT (hz i).2).1, zero_smul, map_zero]
  · show l i (rep η ((x i).1, (x i).2 + τ)) = l i (rep (shiftSections hout η) (x i))
    rw [rep_shiftSections _ η ⟨hx i, by simp⟩,
      show sidePart σ U T true ((x i).2 + τ) = 1 from (side_of_gt hT (hz i).2).2.2.2, one_smul,
      show moveTime (-τ) (x i) = ((x i).1, (x i).2 + τ) by simp [moveTime]]

section Realised

variable {U₁ T₁ ι : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {l : Filter ι} {σ : ℤˣ} {Uk Tk : ι → ℝ} (hU : ∀ k, Tk k ≤ Uk k) (hT : ∀ k, 4 ≤ Tk k)
  (hF : ∀ k, IsFarBelow C (Tk k)) (hlim : Tendsto Tk l atTop)

include hlim

/-- **Borders of the punctured strip have blocks** as soon as their equations evaluate. -/
theorem hasBlocks_main (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d hC p)
      (Lp (Fin d → ℂ) p (puncturedMeasure C)))
    (hQ : ∀ q ∈ Q0₁, ∃ x ∈ puncturedStrip C, ∃ a : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ u : U0₁, q u = a (rep (R₁.emb u) x)) :
    HasBlocks (fun k (_ : ℝ) => endPatching d p σ hC (hU k) (hT k) (hF k)) l R₁
      (fun _ => pointRealisation d hC hp hp') := by
  intro m n ψ Q hψ hQi
  choose x hx a ha using fun i => hQ _ (hQi i)
  refine ⟨fun i => (a i).comp (pointEval hp hp' (x i)), fun i u => ha i u, fun δ hδ => ?_⟩
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_main (hC := hC) hp hp'
    (fun j => R₁.tgt ⟨ψ j, hψ j⟩) hx a hδ
  filter_upwards [hlim.eventually_ge_atTop L] with k hk
  set Ψ := fun j => (endPatching d p σ hC (hU k) (hT k) (hF k)).cutE (R₁.tgt ⟨ψ j, hψ j⟩)
  refine ⟨fun _ => Ψ, fun _ u i => a i (rep u (x i)), fun _ => Ψ,
    fun _ i => (a i).comp (pointEval hp hp' (x i)), continuousOn_const, continuousOn_const,
    fun τ _ => ⟨⟨hψ, fun j => trivial, fun i => ⟨x i, hx i, a i, rfl⟩, fun i u => rfl, ?_⟩,
      fun j _ => rfl⟩⟩
  exact hL σ (Uk k) (Tk k) hk (hU k) (hT k) (hF k) Ψ fun j => by simp [Ψ, hb.le]

/-- **Borders of the strip have blocks at the end** as soon as their equations evaluate. -/
theorem hasBlocks_strip (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₂ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d isSpaced_empty p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))))
    (hQ : ∀ q ∈ Q0₁, ∃ x ∈ strip, ∃ a : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ u : U0₁, q u = a (rep (R₂.emb u) x)) :
    HasBlocks (fun k (_ : ℝ) => (endPatching d p σ hC (hU k) (hT k) (hF k)).swap) l R₂
      (fun _ => pointRealisation d hC hp hp') := by
  intro m n ψ Q hψ hQi
  choose x hx a ha using fun i => hQ _ (hQi i)
  refine ⟨fun i => (a i).comp (pointEval hp hp' (x i)), fun i u => ha i u, fun δ hδ => ?_⟩
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_strip (hC := hC) hp hp'
    (fun j => R₂.tgt ⟨ψ j, hψ j⟩) hx a hδ
  filter_upwards [hlim.eventually_ge_atTop (max L (4 * ∑ i, |(x i).2|))] with k hk
  have hz : ∀ i, ((x i).1, (x i).2 + sideShift σ (Uk k)) ∈ puncturedStrip C := fun i =>
    (moved_mem_puncturedStrip (hU k) (hT k) (hF k) (hx i) (by
      have := Finset.single_le_sum (f := fun i => |(x i).2|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [(le_max_right L _).trans hk])).1
  have hblk := hL σ (Uk k) (Tk k) ((le_max_left _ _).trans hk) (hU k) (hT k) (hF k)
    (fun j => (endPatching d p σ hC (hU k) (hT k) (hF k)).cutE' (R₂.tgt ⟨ψ j, hψ j⟩))
    fun j => by simpa using hb.le
  refine ⟨fun _ j => (endPatching d p σ hC (hU k) (hT k) (hF k)).cutE' (R₂.tgt ⟨ψ j, hψ j⟩),
    fun _ u i => a i (rep u ((x i).1, (x i).2 + sideShift σ (Uk k))),
    fun _ j => (endPatching d p σ hC (hU k) (hT k) (hF k)).cutE' (R₂.tgt ⟨ψ j, hψ j⟩),
    fun _ i => (a i).comp (pointEval hp hp' ((x i).1, (x i).2 + sideShift σ (Uk k))),
    continuousOn_const, continuousOn_const, fun τ _ => ⟨?_, fun j _ => rfl⟩⟩
  exact ⟨hψ, fun j => trivial, fun i => ⟨_, hz i, a i, rfl⟩, fun i u => rfl, hblk⟩

end Realised

end FloerTheory.RectangleSigns

end
