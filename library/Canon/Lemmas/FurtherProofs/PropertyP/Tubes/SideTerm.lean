/-
Terms of the connections on the slices of both sides of a manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SlicedTerms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapTerm

/-!
# Terms on two sides

A manifold is the product of the line with a closed three-manifold at all times off a short
interval.  A term of the connections on the slices is a perturbation if it is switched off in a
longer interval.

## Main definitions

* `FurtherProofs.PropertyP.shortTime s`: a time which is constant before `s`.
* `FurtherProofs.PropertyP.Perturbation.IsSideTerm P S τ R j ρ s`: terms on both sides.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_isSideTerm`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The time -/

/-- A time which is constant before `s` and runs from `3 * s` on. -/
def shortTime (s t : ℝ) : ℝ := s * lateTime (t / s - 1)

variable {s t : ℝ} (hs : 0 < s)
include hs

theorem shortTime_of_ge (h : 3 * s ≤ t) : shortTime s t = t - 3 * s := by
  have h1 : 3 ≤ t / s := (le_div_iff₀ hs).2 h
  rw [shortTime, lateTime_of_ge (by linarith)]
  field_simp
  ring

theorem shortTime_pos_iff : 0 < shortTime s t ↔ 3 * s < t := by
  rw [shortTime, mul_pos_iff_of_pos_left hs, lateTime_pos_iff, lt_sub_iff_add_lt, lt_div_iff₀ hs]
  norm_num

theorem hasDerivAt_shortTime (t : ℝ) :
    HasDerivAt (shortTime s) (Real.smoothTransition ((t / s - 1) / 2)) t := by
  have h1 := ((hasDerivAt_lateTime (t / s - 1)).comp t
    (((hasDerivAt_id t).div_const s).sub_const 1)).const_mul s
  refine h1.congr_deriv ?_
  field_simp

omit hs

theorem contDiff_shortTime (s : ℝ) : ContDiff ℝ ∞ (shortTime s) :=
  contDiff_const.mul (contDiff_lateTime.comp ((contDiff_id.div_const s).sub contDiff_const))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The end after a short time.** -/
theorem IsProductPart.exists_isProductEnd_short [Nonempty N] (h : IsProductPart G f e (Ioi s) τ R j)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hs : 0 < s) :
    IsNeckTimeFunction G e (fun x => shortTime s (τ x)) ∧
      ∃ k : OpenPartialHomeomorph (ℝ × N) M, IsProductEnd G f e (fun x => shortTime s (τ x)) R k ∧
        ∀ t y, k (t, y) = j (t + 3 * s, y) := by
  refine ⟨⟨(contDiff_shortTime s).comp_contMDiff hτ, fun g x => by rw [hτG], fun i x => ?_⟩, ?_⟩
  · rw [frameDeriv_comp_real (hasDerivAt_shortTime hs _).differentiableAt
      (hτ.mdifferentiableAt (by simp)), (hasDerivAt_shortTime hs _).deriv]
    rcases le_or_gt (τ x) s with hx | hx
    · have h1 : τ x / s ≤ 1 := (div_le_one hs).2 hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]
      exact zero_le_one
    · obtain ⟨y, hy⟩ := h.isCylinder.exists_eq x hx
      have h2 : frameDeriv e i τ x = R y 0 i := by
        rw [← hy]
        exact h.isCylinder.frameDeriv_time isOpen_Ioi hτ hx y i
      rw [h2, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _)
        (entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i)
  · have h1 := (h.isCylinder.mono (Ioi_subset_Ioi (by linarith : s ≤ 3 * s))).shift (-(3 * s))
    have h2 : ∀ t ∈ Ioi (0 : ℝ), t ∈ (· - -(3 * s)) ⁻¹' Ioi (3 * s) := fun t ht => by
      simpa using ht
    have h3 : ∀ {x}, 3 * s < τ x → shortTime s (τ x) = τ x + -(3 * s) := fun {x} hx => by
      rw [shortTime_of_ge hs hx.le, sub_eq_add_neg]
    obtain ⟨k, hk, hk'⟩ := IsCylinder.exists_isProductPart (τ := fun x => shortTime s (τ x))
      (Φ := fun q => j (q.1 - -(3 * s), q.2)) (S := Ioi 0) (e := e) (f := f) (R := R)
      { isLocalDiffeomorphAt := fun t y ht => h1.isLocalDiffeomorphAt t y (h2 t ht)
        height := fun t y ht => by
          have h4 := h1.height t y (h2 t ht)
          beta_reduce at h4
          rw [h3, h4]
          have ht : 0 < t := ht
          linarith
        exists_eq := fun x hx => by
          have h4 := (shortTime_pos_iff hs).1 hx
          rw [h3 h4]
          exact h1.exists_eq x (by simpa using h4)
        eq_iff := fun t y y' ht => h1.eq_iff t y y' (h2 t ht)
        smul := fun g t y ht => h1.smul g t y (h2 t ht)
        mfderiv_eq := fun i t y ht => h1.mfderiv_eq i t y (h2 t ht) } isOpen_Ioi h.contMDiff_turn
          h.turn_mem
    exact ⟨k, hk.isProductEnd, fun t y => (congrFun hk' _).trans
      (congrArg (fun s => j (s, y)) (sub_neg_eq_add _ _))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [Finite G] {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {ht : IsTwist f q} {V : Set N}
  {a : ℝ}

omit [FiniteDimensional ℝ E'] [IsManifold I ∞ M] in
/-- At the times whose absolute value is larger than `s` the perturbation `P` is the term `S` of the
connections on the slices, multiplied by the function `ρ` of the time.  At the other times it
vanishes. -/
structure Perturbation.IsSideTerm (P : Perturbation (I := I) e q) (S : SliceTerm hf q) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) (s : ℝ) : Prop where
  isLocalOver : P.IsLocalOver τ
  majorant_eq_zero (u : M → ℝ≥0∞) (x : M) : |τ x| ≤ s → P.majorant.toFun u x = 0
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A → s < |t| →
    ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) =
      ρ t • S.toFun (sliceForm R j A t) i y
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A →
    IsConnection I q a → s < |t| → ∑ k, selfDualTurn (R y) i k • P.deriv A a k (j (t, y)) =
      ρ t • S.deriv (sliceForm R j A t) (sliceForm R j a t) i y

/-- A term which is switched on at a positive time. -/
private theorem IsProductPart.exists_isEndTerm_short [Nonempty N]
    (h : IsProductPart G f e (Ioi s) τ R j) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist e q)
    (hS : S.IsLoopSum ht V) (hs : 0 < s) (ha : 8 * s ≤ a) (ha1 : a ≤ 1) :
    ∃ P : Perturbation (I := I) e q,
      (∀ {A} t i y, IsConnection I q A → s < t →
        ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) =
          startCut (t / a) • S.toFun (sliceForm R j A t) i y) ∧
      (∀ {A b} t i y, IsConnection I q A → IsConnection I q b → s < t →
        ∑ k, selfDualTurn (R y) i k • P.deriv A b k (j (t, y)) =
          startCut (t / a) • S.deriv (sliceForm R j A t) (sliceForm R j b t) i y) ∧
      P.IsLocalOver τ ∧ P.support ⊆ {x | 3 * s < τ x} ∧
        ∀ u x, τ x ≤ 3 * s → P.majorant.toFun u x = 0 := by
  obtain ⟨hσ, k, hk, hkj⟩ := h.exists_isProductEnd_short hτ hτG hs
  have ha0 : 0 < a := by linarith
  have h0 : ∀ t ≤ 3 * s, startCut (t / a) = 0 := fun t ht =>
    startCut_eq_zero (by rw [div_le_iff₀ ha0]; linarith)
  have h1 : tsupport (fun t => startCut ((t + 3 * s) / a)) ⊆ Ioi 0 :=
    (closure_minimal (s := Function.support fun t => startCut ((t + 3 * s) / a)) (t := Ici s)
      (fun t ht => not_lt.1 fun (h2 : t < s) => ht (startCut_eq_zero (by
        rw [div_le_iff₀ ha0]
        linarith))) isClosed_Ici).trans (Ici_subset_Ioi.2 hs)
  obtain ⟨P, hP, hPs, hP0⟩ := hS.exists_isEndTerm hk hσ he ht'
    (ρ := fun t => startCut ((t + 3 * s) / a))
    (contDiff_startCut.comp ((contDiff_id.add contDiff_const).div_const a)) h1
      fun t ht => startCut_eq_one ((one_le_div ha0).2 (by linarith))
  have hP0' : ∀ u x, τ x ≤ 3 * s → P.majorant.toFun u x = 0 := fun u x hx =>
    hP0 u x (not_lt.1 fun h2 => hx.not_gt ((shortTime_pos_iff hs).1 h2))
  have hPs' : P.support ⊆ {x | 3 * s < τ x} := fun x hx => (shortTime_pos_iff hs).1 (hPs hx)
  have h2 : ∀ A t, sliceForm R k A (t - 3 * s) = sliceForm R j A t := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hkj, sub_add_cancel]
  have h3 : ∀ {t}, s < t → ∀ y, τ (j (t, y)) = t := fun ht y => h.height (_, y) ht
  refine ⟨P, fun {A} t i y hA ht => ?_, fun {A b} t i y hA hb ht => ?_, fun u v x huv => ?_, hPs',
    hP0'⟩
  · rcases lt_or_ge (3 * s) t with h6 | h6
    · have h7 := hP.toFun_eq i y hA (sub_pos.2 h6)
      rwa [hkj, h2, sub_add_cancel] at h7
    · have h7 : ∀ k, P.toFun A k (j (t, y)) = 0 := fun k => P.eq_zero k fun h8 =>
        (hPs' h8).not_ge ((h3 ht y).trans_le h6)
      simp only [h7, smul_zero, Finset.sum_const_zero, h0 t h6, zero_smul]
  · rcases lt_or_ge (3 * s) t with h6 | h6
    · have h7 := hP.deriv_eq i y hA hb (sub_pos.2 h6)
      rwa [hkj, h2, h2, sub_add_cancel] at h7
    · have h7 : ∀ k, P.deriv A b k (j (t, y)) = 0 :=
        Perturbation.deriv_eq_zero_of_majorant hA hb (hP0' _ _ ((h3 ht y).trans_le h6))
      simp only [h7, smul_zero, Finset.sum_const_zero, h0 t h6, zero_smul]
  · rcases le_or_gt (τ x) (3 * s) with h6 | h6
    · rw [hP0' u x h6, hP0' v x h6]
    · refine hP.isLocalOver u v x fun y hy => huv y ?_
      have h7 := (shortTime_pos_iff hs).2 h6
      have h8 : max 0 (shortTime s (τ y)) = shortTime s (τ x) := hy.trans (max_eq_right h7.le)
      have h9 : 0 < shortTime s (τ y) := not_le.1 fun h9 => h7.ne ((max_eq_left h9).symm.trans h8)
      rw [max_eq_right h9.le, shortTime_of_ge hs h6.le,
        shortTime_of_ge hs ((shortTime_pos_iff hs).1 h9).le] at h8
      linarith

/-- **A term with a gap** in which the hole lies is a perturbation. -/
theorem IsProductPart.exists_isSideTerm [Nonempty N] (h : IsProductPart G f e {t | s < |t|} τ R j)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist e q) (hS : S.IsLoopSum ht V) (hs : 0 < s)
    (ha : 8 * s ≤ a) (ha1 : a ≤ 1) : ∃ P : Perturbation (I := I) e q,
      P.IsSideTerm S τ R j (gapCut a) s ∧
        P.support = {x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V}ᶜ := by
  have ha0 : 0 < a := by linarith
  obtain ⟨j₁, h1, hj₁⟩ := h.exists_mono isOpen_Ioi fun t (ht : s < t) => ht.trans_le (le_abs_self t)
  have h0 : Iio (-s) ⊆ {t | s < |t|} := fun t ht =>
    (lt_neg_of_lt_neg ht).trans_le (neg_le_abs t)
  have h2 := (h.isCylinder.mono h0).neg
  rw [Set.neg_Iio, neg_neg, show (fun i y => (-(sliceFrame f R i y).1, (sliceFrame f R i y).2)) =
    sliceFrame (fun i y => -f i y) fun y => -R y from
      funext fun k => funext fun y => (sliceFrame_neg k y).symm] at h2
  obtain ⟨j₂, h3, hj₂⟩ := h2.exists_isProductPart isOpen_Ioi
    (fun i k => (h.contMDiff_turn i k).neg) fun y => neg_mem_specialOrthogonalGroup (h.turn_mem y)
  have hj₂ : ∀ t y, j₂ (t, y) = j (-t, y) := fun t y => by rw [hj₂]
  obtain ⟨P, hP, hPd, hPτ, hPs, hP0⟩ := h1.exists_isEndTerm_short hτ hτG he ht' hS hs ha ha1
  obtain ⟨Q, hQ, hQd, hQτ, hQs, hQ0⟩ := h3.exists_isEndTerm_short hτ.neg
    (fun g x => congrArg Neg.neg (hτG g x)) he ht' (hS.reverse (isLocalFrameOn_neg_fun hf)) hs ha
      ha1
  have h4 : ∀ A t, sliceForm R j₁ A t = sliceForm R j A t := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hj₁]
  have h5 : ∀ A t, -sliceForm (fun y => -R y) j₂ A (-t) = sliceForm R j A t := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hj₂, neg_neg, Matrix.neg_apply, neg_smul,
      Finset.sum_neg_distrib, Pi.neg_apply]
  have h6 : ∀ y, selfDualTurn (-R y) = selfDualTurn (R y) := fun y => by
    ext i k
    simp only [selfDualTurn, minor, Matrix.of_apply, Matrix.neg_apply, neg_mul_neg]
  have h7 : ∀ {t}, s < t → gapCut a t = startCut (t / a) ∧ gapCut a (-t) = startCut (t / a) :=
    fun {t} ht => by
      have h7 : startCut (-t / a) = 0 := startCut_eq_zero
        ((div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le).trans one_half_pos.le)
      rw [gapCut, gapCut, neg_neg, h7, add_zero, zero_add]
      exact ⟨rfl, rfl⟩
  have h8 : ∀ {t}, s < |t| → ∀ y, τ (j (t, y)) = t := fun ht y => h.height (_, y) ht
  have hT : ∀ {A} t i y, IsConnection I q A → s < |t| →
      ∑ k, selfDualTurn (R y) i k • (P + Q).toFun A k (j (t, y)) =
        gapCut a t • S.toFun (sliceForm R j A t) i y := fun {A} t i y hA ht => by
    simp only [Perturbation.add_toFun, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rcases lt_abs.1 ht with h9 | h9
    · have h10 : ∀ k, Q.toFun A k (j (t, y)) = 0 := fun k => Q.eq_zero k fun h10 => by
        have h11 : 3 * s < -τ (j (t, y)) := hQs h10
        linarith [h8 ht y]
      have h11 := hP t i y hA h9
      rw [hj₁, h4] at h11
      simp only [h10, smul_zero, Finset.sum_const_zero, add_zero, h11, (h7 h9).1]
    · have h10 : ∀ k, P.toFun A k (j (t, y)) = 0 := fun k => P.eq_zero k fun h10 => by
        have h11 : 3 * s < τ (j (t, y)) := hPs h10
        linarith [h8 ht y]
      have h11 := hQ (-t) i y hA h9
      rw [hj₂, h6, neg_neg, ← (h7 h9).2, neg_neg] at h11
      simp only [h10, smul_zero, Finset.sum_const_zero, zero_add, h11]
      exact congrArg (fun X => gapCut a t • S.toFun X i y) (h5 A t)
  have hTd : ∀ {A b} t i y, IsConnection I q A → IsConnection I q b → s < |t| →
      ∑ k, selfDualTurn (R y) i k • (P + Q).deriv A b k (j (t, y)) =
        gapCut a t • S.deriv (sliceForm R j A t) (sliceForm R j b t) i y :=
    fun {A b} t i y hA hb ht => by
      simp only [Perturbation.add_deriv, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rcases lt_abs.1 ht with h9 | h9
      · have h10 : ∀ k, Q.deriv A b k (j (t, y)) = 0 :=
          Perturbation.deriv_eq_zero_of_majorant hA hb (hQ0 _ _ (by linarith [h8 ht y]))
        have h11 := hPd t i y hA hb h9
        rw [hj₁, h4, h4] at h11
        simp only [h10, smul_zero, Finset.sum_const_zero, add_zero, h11, (h7 h9).1]
      · have h10 : ∀ k, P.deriv A b k (j (t, y)) = 0 :=
          Perturbation.deriv_eq_zero_of_majorant hA hb (hP0 _ _ (by linarith [h8 ht y]))
        have h11 := hQd (-t) i y hA hb h9
        rw [hj₂, h6, neg_neg, ← (h7 h9).2, neg_neg] at h11
        simp only [h10, smul_zero, Finset.sum_const_zero, zero_add, h11]
        exact congrArg₂ (fun X Y => gapCut a t • S.deriv X Y i y) (h5 A t) (h5 b t)
  obtain ⟨K, hK, hKd, hKm, hKs⟩ := (P + Q).exists_support_eq
    (Z := {x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V}ᶜ) he ht' fun B hB i x hx => by
      have h9 : |τ x| < a / 2 ∨ (j.symm x).2 ∈ V := not_not.1 hx
      rcases le_or_gt |τ x| (3 * s) with h10 | h10
      · have h11 := abs_le.1 h10
        refine (congrArg₂ (· + ·) (P.eq_zero i fun h12 => ?_) (Q.eq_zero i fun h12 => ?_)).trans
          (add_zero 0)
        · have h13 : 3 * s < τ x := hPs h12
          linarith
        · have h13 : 3 * s < -τ x := hQs h12
          linarith
      have h11 : s < |τ x| := by linarith
      obtain ⟨y, hy⟩ := h.isCylinder.exists_eq x h11
      refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
        (w := fun k => (P + Q).toFun B k x) fun i => ?_) i
      have h12 := hT (τ x) i y hB h11
      rw [hy] at h12
      rw [h12]
      rcases h9 with h9 | h9
      · rw [gapCut_eq_zero ha0 h9.le, zero_smul]
      · rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) h11)] at h9
        rw [hS.toFun_eq_zero _ i h9, smul_zero]
  refine ⟨K, ⟨fun u v x huv => ?_, fun u x hx => ?_, fun {B t} i y hB ht => by
    rw [hK _ hB, hT t i y hB ht], fun {B b t} i y hB hb ht => by rw [hKd, hTd t i y hB hb ht]⟩, hKs⟩
  · rw [hKm]
    exact hPτ.add (fun u v x huv => hQτ u v x fun y hy => huv y (neg_injective hy)) u v x huv
  · rw [hKm]
    have h9 := abs_le.1 hx
    exact (congrArg₂ (· + ·) (hP0 u x (by linarith)) (hQ0 u x (by linarith))).trans (add_zero 0)

end FurtherProofs.PropertyP
