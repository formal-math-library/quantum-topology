/-
Fine patchings at an infinite end for fields that only nearly agree with the moved piece.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator

/-!
# Nearly glued fields at an infinite end

A change of the fields of an operator by at most `e` on a set moves it by at most `2 e`.  So where
the fields of a whole agree with those of the first piece on their side of the window and are
within `e` of those of the moved strip on the other, the whole is patched up to a constant over the
length of the window and a multiple of `e`.

## Main results

* `FloerTheory.RectangleSigns.exists_near_leadMap`: the operator of changed fields.
* `FloerTheory.RectangleSigns.exists_isPatched_endPatching_near`: the patching.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured FarFloer.Signs
open scoped ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

open scoped Classical in
/-- **Changed fields.**  An operator whose fields are changed on a set by at most `e` has one at
distance at most `2 e` with the changed fields. -/
theorem exists_near_leadMap {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : IsLeadMap A B L) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) {e : ℝ} (he : 0 ≤ e)
    (hA : ContinuousOn A (interior strip)) (hA' : ContinuousOn A' (interior strip))
    (hB : ContinuousOn B (interior strip)) (hB' : ContinuousOn B' (interior strip))
    (hAe : ∀ x ∈ interior strip ∩ R, ‖A' x - A x‖ ≤ e)
    (hBe : ∀ x ∈ interior strip ∩ R, ‖B' x - B x‖ ≤ e) :
    ∃ L' : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      IsLeadMap (R.piecewise A' A) (R.piecewise B' B) L' ∧ ‖L' - L‖ ≤ 2 * e := by
  set μ := puncturedMeasure C
  have hm : MeasurableSet (interior strip ∩ R) := isOpen_interior.measurableSet.inter hR
  have hsub : ∀ {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      AEStronglyMeasurable M (μ.restrict (interior strip ∩ R)) →
      (∀ x ∈ interior strip ∩ R, ‖M x‖ ≤ e) →
      IsSubstitution μ μ (interior strip ∩ R) id M 1 e.toNNReal := fun hM hb => by
    refine ⟨hm, aemeasurable_id, ?_, hM, ?_⟩
    · rw [Measure.map_id, ENNReal.coe_one, one_smul]
      exact Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem hm] with x hx
      rw [← norm_toNNReal]
      exact Real.toNNReal_le_toNNReal (hb x hx)
  have hmeas : ∀ {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContinuousOn M (interior strip) →
      AEStronglyMeasurable M (μ.restrict (interior strip ∩ R)) := fun hM =>
    (hM.aestronglyMeasurable isOpen_interior.measurableSet).mono_measure
      (Measure.restrict_mono_set _ inter_subset_left)
  have s₁ := hsub (hmeas (hA'.sub hA)) hAe
  have s₂ := hsub (M := fun x => scale C x • (B' x - B x))
    ((measurable_scale C).1.aestronglyMeasurable.smul (hmeas (hB'.sub hB))) fun x hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_spec C x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scale_spec C x).2.1).trans (hBe x hx)
  set g₁ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) with hg₁
  set g₂ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)) with hg₂
  refine ⟨L + (substitution s₁ ∘L g₁.compLpL p μ + substitution s₂ ∘L g₂.compLpL p μ) ∘L
    (PuncturedSections d hC p).subtypeL, fun η => ?_, ?_⟩
  · set j : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ :=
      (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ)
    show ⇑(L η + (substitution s₁ (g₁.compLpL p μ j) + substitution s₂ (g₂.compLpL p μ j)))
      =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (L η)
        (substitution s₁ (g₁.compLpL p μ j) + substitution s₂ (g₂.compLpL p μ j)),
      Lp.coeFn_add (substitution s₁ (g₁.compLpL p μ j)) (substitution s₂ (g₂.compLpL p μ j)),
      hL η, coeFn_substitution s₁ (g₁.compLpL p μ j), coeFn_substitution s₂ (g₂.compLpL p μ j),
      g₁.coeFn_compLpL j, g₂.coeFn_compLpL j, ae_mem_interior C]
      with x e₀ e₁ e₂ e₃ e₄ e₅ e₆ hx
    rw [e₀, Pi.add_apply, e₁, Pi.add_apply, e₂, e₃, e₄]
    by_cases hxR : x ∈ R
    · have hm' : x ∈ interior strip ∩ R := ⟨hx, hxR⟩
      rw [substitutionFun, substitutionFun, indicator_of_mem hm', indicator_of_mem hm',
        piecewise_eq_of_mem _ _ _ hxR, piecewise_eq_of_mem _ _ _ hxR]
      simp only [id]
      rw [e₅, e₆]
      simp only [hg₁, hg₂, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.sub_apply, sub_apply,
        smul_apply]
      module
    · have hn : x ∉ interior strip ∩ R := fun h => hxR h.2
      rw [substitutionFun, substitutionFun, indicator_of_notMem hn, indicator_of_notMem hn,
        piecewise_eq_of_notMem _ _ _ hxR, piecewise_eq_of_notMem _ _ _ hxR, add_zero, add_zero]
  · rw [add_sub_cancel_left]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun η => ?_
    have hs : ∀ {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        (s : IsSubstitution μ μ (interior strip ∩ R) id M 1 e.toNNReal)
        (g : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ‖g‖ ≤ 1 →
        ‖(substitution s : Lp (Fin d → ℂ) p μ →L[ℝ] Lp (Fin d → ℂ) p μ)
          (g.compLpL p μ (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ))‖ ≤ e * ‖η‖ :=
      fun s g hg => by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _
        (by positivity) _) _).trans ?_
      rw [Real.coe_toNNReal _ he, NNReal.coe_one, Real.one_rpow, mul_one]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.norm_compLp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hg)) he
    refine (norm_add_le _ _).trans ((add_le_add
      (hs s₁ g₁ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀
        (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ..))))
      (hs s₂ g₂ (ContinuousLinearMap.norm_fst_le ..))).trans_eq (by ring))

section Near

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A fine patching is fine near the whole and near the first piece.** -/
theorem isPatched_of_near_first {P : Patching X X' W Y Y' E} {L L' : W →L[ℝ] E}
    {L₁ L₁' : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c c' η e : ℝ} (h : P.IsPatched L L₁ L₂ c η)
    (hc : c ≤ c') (hE : ‖P.cutE‖ ≤ c') (he : ‖L - L'‖ ≤ e) (he₁ : ‖L₁ - L₁'‖ ≤ e) :
    P.IsPatched L' L₁' L₂ c' (η + 2 * c' * e) := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have h' := isPatched_of_near h (L' := L') (e := e)
    (by rwa [← ContinuousLinearMap.opNorm_neg, neg_sub])
  have hc' : 0 ≤ c' := (zero_le_one.trans h.one_le).trans hc
  have hw : ∀ {b : ℝ}, 0 ≤ b → (η + c * e) * b ≤ (η + 2 * c' * e) * b := fun hb =>
    mul_le_mul_of_nonneg_right (by nlinarith) hb
  have hd : ∀ {b : ℝ}, 0 ≤ b → (η + c * e) * b + c' * (e * b) ≤ (η + 2 * c' * e) * b := fun hb => by
    nlinarith [mul_nonneg (mul_nonneg h0 hb) (sub_nonneg.2 hc)]
  refine ⟨h.one_le.trans hc, ⟨h.cutW_le.1.trans hc, h.cutW_le.2.trans hc⟩,
    ⟨h.resW_le.1.trans hc, h.resW_le.2.trans hc⟩, ⟨h.resE_le.1.trans hc, h.resE_le.2.trans hc⟩,
    fun x => ?_, fun x => (h'.ins' x).trans (hw (norm_nonneg _)), fun w => ?_,
    fun w => (h'.res' w).trans (hw (norm_nonneg _))⟩
  · rw [show L' (P.cutW x) - P.cutE (L₁' x) =
      (L' (P.cutW x) - P.cutE (L₁ x)) + P.cutE ((L₁ - L₁') x) by rw [sub_apply, map_sub]; abel]
    exact (norm_add_le _ _).trans ((add_le_add (h'.ins x) ((P.cutE.le_of_opNorm_le hE _).trans
      (mul_le_mul_of_nonneg_left ((L₁ - L₁').le_of_opNorm_le he₁ x) hc'))).trans
        (hd (norm_nonneg x)))
  · rw [show P.resE (L' w) - L₁' (P.resW w) =
      (P.resE (L' w) - L₁ (P.resW w)) + (L₁ - L₁') (P.resW w) by rw [sub_apply]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (h'.res w)
      (((L₁ - L₁').le_of_opNorm_le he₁ _).trans (mul_le_mul_of_nonneg_left
        (P.resW.le_of_opNorm_le (h.resW_le.1.trans hc) w) h0))).trans ?_)
    rw [mul_left_comm e c']
    exact hd (norm_nonneg w)

end Near

variable (d p C) in
open scoped Classical in
/-- **The patching of nearly glued fields.**  Where the fields of the whole are those of the first
piece on its side and within `e` of those of the moved strip on its side, the whole is patched up
to a constant over the length of the window and a multiple of `e`. -/
theorem exists_isPatched_endPatching_near (hC : IsSpaced C) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (σ : ℤˣ) (U T : ℝ) (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (e : ℝ) (A A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L L₁ : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))
      (L₂ : PuncturedSections d isSpaced_empty p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))),
      IsLeadMap A B L → IsLeadMap A₁ B₁ L₁ → IsLeadMap A₂ B₂ L₂ → 0 ≤ e →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ a * ‖v‖ ∧ ‖A₁ x v‖ ≤ a * ‖v‖ ∧ ‖A₂ x v‖ ≤ a * ‖v‖) →
      (ContinuousOn A (interior strip) ∧ ContinuousOn B (interior strip)) →
      (ContinuousOn A₁ (interior strip) ∧ ContinuousOn B₁ (interior strip)) →
      (ContinuousOn A₂ (interior strip) ∧ ContinuousOn B₂ (interior strip)) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → A x = A₁ x ∧ B x = B₁ x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        ‖A x - A₂ (moveTime (sideShift σ U) x)‖ ≤ e ∧
          ‖B x - B₂ (moveTime (sideShift σ U) x)‖ ≤ e) →
        (endPatching d p σ hC hU hT hF).IsPatched L L₁ L₂ c (K / T + 4 * c * e) := by
  obtain ⟨c₀, K, hc₀, hK, hp⟩ := exists_isPatched_endPatching d (C := C) (p := p) hC ha
  set N : ℝ := √(1 + 9 * C.card) * (1 + 9 * C.card) with hN
  refine ⟨max c₀ N, K, hc₀.trans (le_max_left _ _), hK, ?_⟩
  intro σ U T hU hT hF e A A₁ A₂ B B₁ B₂ L L₁ L₂ hL hL₁ hL₂ he hA hc h1 h2 g₁ g₂
  set mv := moveTime (sideShift σ U) with hmv
  have hmove : MapsTo mv (interior strip) (interior strip) := fun x hx => by
    rw [mem_interior_strip_iff] at hx ⊢
    simpa [hmv, moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hx
  have hmc : Continuous mv := by unfold mv moveTime; fun_prop
  obtain ⟨R, hRm, hR⟩ : ∃ R : Set (ℝ × ℝ), MeasurableSet R ∧
      ∀ x, x ∈ R ↔ 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 :=
    ⟨_, measurableSet_le measurable_const (show Measurable fun x : ℝ × ℝ =>
      ((σ : ℤ) : ℝ) * x.2 by fun_prop), fun _ => Iff.rfl⟩
  obtain ⟨R₁, hRm₁, hR₁⟩ : ∃ R₁ : Set (ℝ × ℝ), MeasurableSet R₁ ∧
      ∀ x, x ∈ R₁ ↔ x ∈ R ∧ ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 :=
    ⟨_, hRm.inter (measurableSet_le (show Measurable fun x : ℝ × ℝ =>
      ((σ : ℤ) : ℝ) * x.2 by fun_prop) measurable_const), fun _ => Iff.rfl⟩
  obtain ⟨L', hL', hn'⟩ := exists_near_leadMap hL hRm he hc.1 (h2.1.comp hmc.continuousOn hmove)
    hc.2 (h2.2.comp hmc.continuousOn hmove)
    (fun x hx => (norm_sub_rev _ _).trans_le (g₂ x hx.1 ((hR x).1 hx.2)).1)
    fun x hx => (norm_sub_rev _ _).trans_le (g₂ x hx.1 ((hR x).1 hx.2)).2
  obtain ⟨L₁', hL₁', hn₁⟩ := exists_near_leadMap hL₁ hRm₁ he h1.1
    (h2.1.comp hmc.continuousOn hmove) h1.2 (h2.2.comp hmc.continuousOn hmove)
    (fun x hx => by
      obtain ⟨hxR, hxs⟩ := (hR₁ x).1 hx.2
      rw [← (g₁ x hx.1 hxs).1]
      exact (norm_sub_rev _ _).trans_le (g₂ x hx.1 ((hR x).1 hxR)).1)
    fun x hx => by
      obtain ⟨hxR, hxs⟩ := (hR₁ x).1 hx.2
      rw [← (g₁ x hx.1 hxs).2]
      exact (norm_sub_rev _ _).trans_le (g₂ x hx.1 ((hR x).1 hxR)).2
  have hex := hp σ U T hU hT hF _ _ _ _ _ _ _ _ _ hL' hL₁' hL₂
    (fun x hx v => by
      refine ⟨?_, ?_, (hA x hx v).2.2⟩
      · by_cases hxR : x ∈ R
        · rw [piecewise_eq_of_mem _ _ _ hxR]; exact (hA _ (hmove hx) v).2.2
        · rw [piecewise_eq_of_notMem _ _ _ hxR]; exact (hA x hx v).1
      · by_cases hxR : x ∈ R₁
        · rw [piecewise_eq_of_mem _ _ _ hxR]; exact (hA _ (hmove hx) v).2.2
        · rw [piecewise_eq_of_notMem _ _ _ hxR]; exact (hA x hx v).2.1)
    (fun x hx hs => by
      by_cases hxR : x ∈ R
      · rw [piecewise_eq_of_mem _ _ _ hxR, piecewise_eq_of_mem _ _ _ hxR,
          piecewise_eq_of_mem R₁ _ _ ((hR₁ x).2 ⟨hxR, hs⟩),
          piecewise_eq_of_mem R₁ _ _ ((hR₁ x).2 ⟨hxR, hs⟩)]
        exact ⟨rfl, rfl⟩
      · rw [piecewise_eq_of_notMem _ _ _ hxR, piecewise_eq_of_notMem _ _ _ hxR,
          piecewise_eq_of_notMem R₁ _ _ fun h => hxR ((hR₁ x).1 h).1,
          piecewise_eq_of_notMem R₁ _ _ fun h => hxR ((hR₁ x).1 h).1]
        exact g₁ x hx hs)
    fun x hx hs => ⟨piecewise_eq_of_mem _ _ _ ((hR x).2 hs),
      piecewise_eq_of_mem _ _ _ ((hR x).2 hs)⟩
  set P := endPatching d p σ hC hU hT hF
  refine (isPatched_of_near_first hex (le_max_left _ _) ?_ hn' hn₁).mono ?_
  · exact (norm_shiftTargets_le (isShiftCut_endCut_main (σ := σ) hU hT hF)).trans (le_max_right _ _)
  · exact le_of_eq (by ring)

end FloerTheory.RectangleSigns

end
