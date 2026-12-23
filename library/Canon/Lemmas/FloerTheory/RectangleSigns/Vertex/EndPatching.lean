/-
A strip joined to the strip with finitely many punctures at one of its two infinite ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Splice
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport

/-!
# The patching at an infinite end of a punctured strip

The strip without the punctures `C`, all at times far below the window, is patched from itself and
a strip moved to the time `2 σ U`, by the cut-offs of the time `σ t`.  The punctures only enter
through the constancy of the cut-offs near them, so the two punctures of a rectangle behave as
the one of a triangle, and for operators whose fields agree where the pieces are seen the patching
commutes with them up to a multiple of `1 / T`.

## Main definitions

* `FloerTheory.RectangleSigns.IsFarBelow`: all punctures are far below the window of scale `T`.
* `FloerTheory.RectangleSigns.endPatching`: the patching.

## Main results

* `FloerTheory.RectangleSigns.exists_isPatched_endPatching`: it is fine for long necks.
* `FloerTheory.RectangleSigns.isPatched_of_near`: fine patchings stay fine near the whole operator.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured FarFloer.Signs
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {σ : ℤˣ} {U T : ℝ}

/-- The punctures are at times below `T / 2 - 2` in modulus. -/
def IsFarBelow (C : Finset ℝ) (T : ℝ) : Prop :=
  ∀ c ∈ C, |c| + 2 ≤ T / 2

/-- For long windows they are. -/
theorem eventually_isFarBelow (C : Finset ℝ) : ∀ᶠ T in atTop, IsFarBelow C T :=
  (Finset.eventually_all C).2 fun c _ =>
    (eventually_ge_atTop (2 * (|c| + 2))).mono fun T hT => by linarith

/-- Near a puncture a long neck does not see the end. -/
theorem end_near (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) {c : ℝ} (hc : c ∈ C) {t : ℝ}
    (ht : |t - c| ≤ 1) :
    sideCut σ U T false t = 1 ∧ sideCut σ U T true t = 0 ∧ sidePart σ U T false t = 1 ∧
      sidePart σ U T true t = 0 := by
  refine side_of_lt hT ?_
  have h1 : ((σ : ℤ) : ℝ) * t ≤ |t| := (le_abs_self _).trans_eq (by
    rw [abs_mul, abs_coe_units, one_mul])
  have h2 : |t| ≤ |t - c| + |c| := by
    simpa using abs_add_le (t - c) c
  linarith [hF c hc]

/-- A cut-off of the punctured strip to itself that is constant near the punctures. -/
theorem isShiftCut_self {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ)
    (h1 : ∀ c ∈ C, ∀ t, |t - c| ≤ 1 → χ t = χ c) : IsShiftCut C C χ 0 :=
  ⟨hχ, fun c hc t ht => h1 c (by simpa using hc) t ht.le, fun c _ => by simp⟩

/-- A cut-off that vanishes near the punctures moves sections of the strip to the strip without
them. -/
theorem isShiftCut_of_empty {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) (τ : ℝ)
    (h0 : ∀ c ∈ C, ∀ t, |t - c| ≤ 1 → χ t = 0) : IsShiftCut (∅ : Finset ℝ) C χ τ :=
  ⟨hχ, fun c hc t ht => by
    have hc' : c ∈ C := by simpa using hc
    rw [h0 c hc' t ht.le, h0 c hc' c (by simp)],
  fun c hc => by
    simp only [Finset.notMem_empty, iff_false]
    exact fun hc' => hc (h0 c hc' c (by simp))⟩

/-- The insertion of the punctured piece. -/
theorem isShiftCut_endCut_main (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    IsShiftCut C C (sideCut σ U T false) 0 :=
  isShiftCut_self (isCutoff_side (isCutoff_insCut T false) σ _) fun _ hc _ ht =>
    (end_near hU hT hF hc ht).1.trans (end_near hU hT hF hc (by simp)).1.symm

/-- The restriction to the punctured piece. -/
theorem isShiftCut_endPart_main (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    IsShiftCut C C (sidePart σ U T false) 0 :=
  isShiftCut_self (isCutoff_side (isCutoff_partCut T false) σ _) fun _ hc _ ht =>
    (end_near hU hT hF hc ht).2.2.1.trans (end_near hU hT hF hc (by simp)).2.2.1.symm

/-- The insertion of the strip. -/
theorem isShiftCut_endCut_strip (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    IsShiftCut (∅ : Finset ℝ) C (sideCut σ U T true) (sideShift σ U) :=
  isShiftCut_of_empty (isCutoff_side (isCutoff_insCut T true) σ _) _ fun _ hc _ ht =>
    (end_near hU hT hF hc ht).2.1

/-- The restriction to the strip. -/
theorem isShiftCut_endPart_strip (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    IsShiftCut C ∅ (fun t => sidePart σ U T true (t + sideShift σ U)) (-sideShift σ U) :=
  (isShiftCut_of_empty (isCutoff_side (isCutoff_partCut T true) σ _) _
    fun _ hc _ ht => (end_near hU hT hF hc ht).2.2.2).symm

/-- The cut-offs of the partition on the punctured strip. -/
theorem isShiftCut_endPart_self (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) (k : Bool) :
    IsShiftCut C C (sidePart σ U T k) 0 :=
  isShiftCut_self (isCutoff_side (isCutoff_partCut T k) σ _) fun c hc t ht => by
    cases k
    · exact (end_near hU hT hF hc ht).2.2.1.trans (end_near hU hT hF hc (by simp)).2.2.1.symm
    · exact (end_near hU hT hF hc ht).2.2.2.trans (end_near hU hT hF hc (by simp)).2.2.2.symm

/-- The whole cut-off. -/
theorem isShiftCut_whole (C : Finset ℝ) : IsShiftCut C C (fun _ : ℝ => 1) 0 :=
  isShiftCut_self ⟨contDiff_const, fun _ => (abs_one).le, 0, fun t => by simp⟩ fun _ _ _ _ => rfl

/-- The products of the cut-offs of insertion and restriction, as shifts. -/
theorem endCut_comp (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    IsShiftCut C C (fun t => sideCut σ U T false t * sidePart σ U T false (t - 0)) (0 + 0) ∧
      IsShiftCut C C (fun t => sideCut σ U T true t * sidePart σ U T true
        (t - sideShift σ U + sideShift σ U)) (-sideShift σ U + sideShift σ U) := by
  have e : ∀ k, (fun t => sideCut σ U T k t * sidePart σ U T k t) = sidePart σ U T k :=
    sideCut_mul_sidePart σ U T
  constructor
  · simp only [sub_zero, e, add_zero]; exact isShiftCut_endPart_self hU hT hF false
  · simp only [sub_add_cancel, e, neg_add_cancel]; exact isShiftCut_endPart_self hU hT hF true

/-- Restricting to both pieces and inserting gives back every section. -/
theorem end_sum_jets (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T)
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) :
    shiftJets (isShiftCut_endCut_main (σ := σ) hU hT hF)
        (shiftJets (isShiftCut_endPart_main (σ := σ) hU hT hF) ξ) +
      shiftJets (isShiftCut_endCut_strip (σ := σ) hU hT hF)
        (shiftJets (isShiftCut_endPart_strip (σ := σ) hU hT hF) ξ) = ξ := by
  obtain ⟨h₀, h₁⟩ := endCut_comp (σ := σ) hU hT hF
  rw [shiftJets_shiftJets (isShiftCut_endPart_main hU hT hF)
      (isShiftCut_endCut_main hU hT hF) h₀,
    shiftJets_shiftJets (isShiftCut_endPart_strip hU hT hF) (isShiftCut_endCut_strip hU hT hF) h₁]
  have hone : (fun t => sidePart σ U T false t + sidePart σ U T true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add T _
  calc _ = shiftJets (isShiftCut_endPart_self (σ := σ) hU hT hF false) ξ +
        shiftJets (isShiftCut_endPart_self (σ := σ) hU hT hF true) ξ := by
          congr! 3
          · exact funext fun t => by rw [sub_zero]; exact congrFun (sideCut_mul_sidePart σ U T _) t
          · exact add_zero _
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart σ U T _) t
          · exact neg_add_cancel _
    _ = shiftJets (isShiftCut_whole C) ξ := by
          rw [shiftJets_add _ _ (hone.symm ▸ isShiftCut_whole C)]
          congr! 2
    _ = ξ := shiftJets_one (isShiftCut_whole C) ξ

/-- The same for right-hand sides. -/
theorem end_sum_value (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    shiftValue (isShiftCut_endCut_main (σ := σ) hU hT hF)
        (shiftValue (isShiftCut_endPart_main (σ := σ) hU hT hF) f) +
      shiftValue (isShiftCut_endCut_strip (σ := σ) hU hT hF)
        (shiftValue (isShiftCut_endPart_strip (σ := σ) hU hT hF) f) = f := by
  obtain ⟨h₀, h₁⟩ := endCut_comp (σ := σ) hU hT hF
  rw [shiftValue_shiftValue (isShiftCut_endPart_main hU hT hF)
      (isShiftCut_endCut_main hU hT hF) h₀,
    shiftValue_shiftValue (isShiftCut_endPart_strip hU hT hF) (isShiftCut_endCut_strip hU hT hF) h₁]
  have hone : (fun t => sidePart σ U T false t + sidePart σ U T true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add T _
  calc _ = shiftValue (isShiftCut_endPart_self (σ := σ) hU hT hF false) f +
        shiftValue (isShiftCut_endPart_self (σ := σ) hU hT hF true) f := by
          congr! 3
          · exact funext fun t => by rw [sub_zero]; exact congrFun (sideCut_mul_sidePart σ U T _) t
          · exact add_zero _
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart σ U T _) t
          · exact neg_add_cancel _
    _ = shiftValue (isShiftCut_whole C) f := by
          rw [shiftValue_add _ _ (hone.symm ▸ isShiftCut_whole C)]
          congr! 2
    _ = f := shiftValue_one (isShiftCut_whole C) f

variable (d p σ) in
/-- The strip without the punctures `C` patched from itself and a strip moved to the time
`2 σ U`, by a window of scale `T` that ends at `σ t = 2 U - T / 2`. -/
def endPatching (hC : IsSpaced C) (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow C T) :
    Patching (PuncturedSections d hC p) (PuncturedSections d isSpaced_empty p)
      (PuncturedSections d hC p) (Lp (Fin d → ℂ) p (puncturedMeasure C))
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)))
      (Lp (Fin d → ℂ) p (puncturedMeasure C)) where
  cutW := shiftSections (isShiftCut_endCut_main (σ := σ) hU hT hF)
  cutW' := shiftSections (isShiftCut_endCut_strip (σ := σ) hU hT hF)
  resW := shiftSections (isShiftCut_endPart_main (σ := σ) hU hT hF)
  resW' := shiftSections (isShiftCut_endPart_strip (σ := σ) hU hT hF)
  cutE := shiftValue (isShiftCut_endCut_main (σ := σ) hU hT hF)
  cutE' := shiftValue (isShiftCut_endCut_strip (σ := σ) hU hT hF)
  resE := shiftValue (isShiftCut_endPart_main (σ := σ) hU hT hF)
  resE' := shiftValue (isShiftCut_endPart_strip (σ := σ) hU hT hF)
  sum_W _ := Subtype.ext (end_sum_jets hU hT hF _)
  sum_E f := end_sum_value hU hT hF f

variable (d p C) in
/-- **The patching is fine.**  For operators with lead fields bounded by `a` whose fields agree
where the pieces are seen, long windows commute with them up to a constant over their length. -/
theorem exists_isPatched_endPatching (hC : IsSpaced C) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (σ : ℤˣ) (U T : ℝ) (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (A A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L L₁ : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))
      (L₂ : PuncturedSections d isSpaced_empty p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))),
      IsLeadMap A B L → IsLeadMap A₁ B₁ L₁ → IsLeadMap A₂ B₂ L₂ →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ a * ‖v‖ ∧ ‖A₁ x v‖ ≤ a * ‖v‖ ∧ ‖A₂ x v‖ ≤ a * ‖v‖) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → A x = A₁ x ∧ B x = B₁ x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        A x = A₂ (moveTime (sideShift σ U) x) ∧ B x = B₂ (moveTime (sideShift σ U) x)) →
        (endPatching d p σ hC hU hT hF).IsPatched L L₁ L₂ c (K / T) := by
  obtain ⟨K, hK0, hK⟩ := exists_slope_sideCut
  set N : ℝ := 1 + 9 * C.card with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  refine ⟨(1 + 2 * N + K) * N, a * (K * N), one_le_mul_of_one_le_of_one_le (by linarith) hN1,
    by positivity, fun σ U T hU hT hF A A₁ A₂ B B₁ B₂ L L₁ L₂ hL hL₁ hL₂ hA g₁ g₂ => ?_⟩
  have hT0 : 0 < T := by linarith
  have hsl : ∀ k t, |deriv (sideCut σ U T k) t| ≤ K / T ∧ |deriv (sidePart σ U T k) t| ≤ K / T :=
    fun k t => by
      have := hK σ U T k t
      rwa [abs_of_pos hT0] at this
  have hs' : ∀ t, |deriv (fun t => sidePart σ U T true (t + sideShift σ U)) t| ≤ K / T :=
      fun t => by
    rw [deriv_comp_add_const]; exact (hsl true _).2
  have hKT : K / T ≤ K := div_le_self hK0 (by linarith)
  have hn : ∀ {D D' : Finset ℝ}, D.card ≤ C.card → D'.card ≤ C.card →
      (1 + 2 * √(1 + 9 * D.card) + K / T) * (1 + 9 * D'.card) ≤ (1 + 2 * N + K) * N ∧
        √(1 + 9 * D.card) * (1 + 9 * D'.card) ≤ (1 + 2 * N + K) * N := by
    intro D D' h h'
    have a : (D.card : ℝ) ≤ C.card := by exact_mod_cast h
    have a' : (D'.card : ℝ) ≤ C.card := by exact_mod_cast h'
    have b : √(1 + 9 * (D.card : ℝ)) ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    constructor <;> refine mul_le_mul ?_ (by rw [hN]; linarith) (by positivity) (by positivity) <;>
      linarith [Real.sqrt_nonneg (1 + 9 * (D.card : ℝ))]
  have hsec : ∀ {D D' : Finset ℝ} {hD : IsSpaced D} {hD' : IsSpaced D'} {χ : ℝ → ℝ} {τ : ℝ}
      (h : IsShiftCut D D' χ τ), D.card ≤ C.card → D'.card ≤ C.card →
      (∀ t, |deriv χ t| ≤ K / T) →
      ‖(shiftSections h : PuncturedSections d hD p →L[ℝ] PuncturedSections d hD' p)‖ ≤
        (1 + 2 * N + K) * N := fun h u u' hs => (norm_shiftSections_le h hs).trans (hn u u').1
  have hval : ∀ {D D' : Finset ℝ} {χ : ℝ → ℝ} {τ : ℝ}
      (h : IsShiftCut D D' χ τ), D.card ≤ C.card → D'.card ≤ C.card →
      ‖(shiftValue h : Lp (Fin d → ℂ) p (puncturedMeasure D) →L[ℝ] _)‖ ≤
        (1 + 2 * N + K) * N := fun h u u' => (norm_shiftTargets_le h).trans (hn u u').2
  have hcomm : ∀ {D' : Finset ℝ}, D'.card ≤ C.card → ∀ b : ℝ,
      0 ≤ b → a * (K / T * (1 + 9 * D'.card)) * b ≤ a * (K * N) / T * b := by
    intro D' h b hb
    have h' : (D'.card : ℝ) ≤ C.card := by exact_mod_cast h
    rw [mul_div_assoc, mul_div_right_comm K N T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by rw [hN]; linarith) (by positivity)) ha) hb
  have c0 : (∅ : Finset ℝ).card ≤ C.card := by simp
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hN1,
    ⟨hsec (isShiftCut_endCut_main hU hT hF) le_rfl le_rfl fun t => (hsl _ t).1,
    hsec (isShiftCut_endCut_strip hU hT hF) c0 le_rfl fun t => (hsl _ t).1⟩,
    ⟨hsec (isShiftCut_endPart_main hU hT hF) le_rfl le_rfl fun t => (hsl _ t).2,
      hsec (isShiftCut_endPart_strip hU hT hF) le_rfl c0 hs'⟩,
    ⟨hval (isShiftCut_endPart_main hU hT hF) le_rfl le_rfl,
      hval (isShiftCut_endPart_strip hU hT hF) le_rfl c0⟩,
    fun x => ?_, fun x => ?_, fun w => ?_, fun w => ?_⟩
  · exact (norm_shift_comm_le _ (fun t => (hsl _ t).1) hL₁ hL ha (fun y hy v => (hA y hy v).1)
      (fun y hy h0 => by rw [(g₁ y hy ((side_support hT).1 h0)).1]; simp [moveTime])
      (fun y hy h0 => by rw [(g₁ y hy ((side_support hT).1 h0)).2]; simp [moveTime]) x).trans
      (hcomm (le_refl C.card) _ (norm_nonneg _))
  · exact (norm_shift_comm_le _ (fun t => (hsl _ t).1) hL₂ hL ha (fun y hy v => (hA y hy v).1)
      (fun y hy h0 => (g₂ y hy ((side_support hT).2.1 h0)).1)
      (fun y hy h0 => (g₂ y hy ((side_support hT).2.1 h0)).2) x).trans
      (hcomm (le_refl C.card) _ (norm_nonneg _))
  · rw [norm_sub_rev]
    exact (norm_shift_comm_le _ (fun t => (hsl _ t).2) hL hL₁ ha (fun y hy v => (hA y hy v).2.1)
      (fun y hy h0 => by rw [← (g₁ y hy ((side_support hT).2.2.1 h0)).1]; simp [moveTime])
      (fun y hy h0 => by rw [← (g₁ y hy ((side_support hT).2.2.1 h0)).2]; simp [moveTime]) w).trans
      (hcomm (le_refl C.card) _ (norm_nonneg _))
  · rw [norm_sub_rev]
    have hmove : ∀ y ∈ interior strip, moveTime (-sideShift σ U) y ∈ interior strip := by
      intro y hy
      rw [mem_interior_strip_iff] at hy ⊢
      exact ⟨by simpa [moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hy.1,
        by simpa [moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hy.2⟩
    refine (norm_shift_comm_le _ hs' hL hL₂ ha (fun y hy v => (hA y hy v).2.2)
      (fun y hy h0 => ?_) (fun y hy h0 => ?_) w).trans (hcomm c0 _ (norm_nonneg _))
    · rw [(g₂ _ (hmove y hy) ((side_support hT).2.2.2 (by simpa [moveTime] using h0))).1]
      simp [moveTime]
    · rw [(g₂ _ (hmove y hy) ((side_support hT).2.2.2 (by simpa [moveTime] using h0))).2]
      simp [moveTime]

section Near

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A fine patching is fine for every nearby whole.** -/
theorem isPatched_of_near {P : Patching X X' W Y Y' E} {L L' : W →L[ℝ] E} {L₁ : X →L[ℝ] Y}
    {L₂ : X' →L[ℝ] Y'} {c η e : ℝ} (h : P.IsPatched L L₁ L₂ c η) (he : ‖L' - L‖ ≤ e) :
    P.IsPatched L' L₁ L₂ c (η + c * e) := by
  have hc : 0 ≤ c := zero_le_one.trans h.one_le
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hins : ∀ {b a : ℝ} (u : W), ‖u‖ ≤ c * b → a ≤ η * b → ‖(L' - L) u‖ + a ≤
      (η + c * e) * b := fun u hu ha => by
    have h' := ((L' - L).le_of_opNorm_le he u).trans (mul_le_mul_of_nonneg_left hu he0)
    linarith
  have hres : ∀ (u : W), ‖(L' - L) u‖ ≤ e * ‖u‖ := fun u => (L' - L).le_of_opNorm_le he u
  refine ⟨h.one_le, h.cutW_le, h.resW_le, h.resE_le, fun x => ?_, fun x => ?_, fun w => ?_,
    fun w => ?_⟩
  · rw [show L' (P.cutW x) - P.cutE (L₁ x) =
      (L' - L) (P.cutW x) + (L (P.cutW x) - P.cutE (L₁ x)) by rw [sub_apply]; abel]
    exact (norm_add_le _ _).trans (hins _ (P.cutW.le_of_opNorm_le h.cutW_le.1 x) (h.ins x))
  · rw [show L' (P.cutW' x) - P.cutE' (L₂ x) =
      (L' - L) (P.cutW' x) + (L (P.cutW' x) - P.cutE' (L₂ x)) by rw [sub_apply]; abel]
    exact (norm_add_le _ _).trans (hins _ (P.cutW'.le_of_opNorm_le h.cutW_le.2 x) (h.ins' x))
  · rw [show P.resE (L' w) - L₁ (P.resW w) =
      P.resE ((L' - L) w) + (P.resE (L w) - L₁ (P.resW w)) by
        rw [sub_apply, map_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add ((P.resE.le_of_opNorm_le h.resE_le.1 _).trans
      (mul_le_mul_of_nonneg_left (hres w) hc)) (h.res w)).trans_eq (by ring))
  · rw [show P.resE' (L' w) - L₂ (P.resW' w) =
      P.resE' ((L' - L) w) + (P.resE' (L w) - L₂ (P.resW' w)) by
        rw [sub_apply, map_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add ((P.resE'.le_of_opNorm_le h.resE_le.2 _).trans
      (mul_le_mul_of_nonneg_left (hres w) hc)) (h.res' w)).trans_eq (by ring))

end Near

end FloerTheory.RectangleSigns

end
