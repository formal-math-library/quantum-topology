/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamilyBasic
import Canon.Lemmas.Kontsevich.FramedLimit.MeasurableFoot
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Canon.Lemmas.Kontsevich.Invariance.RegularLevels

/-!
# The integral of a framed knot and its copy as a sum over words of edges

The integral `Z(K, K_ε)` of a framed knot and its copy is an integral over the decreasing sequences
of regular levels of a sum over the pairings.  When pictures present the two knots, the pairs at a
regular level are the pairs of an edge of `K` and an edge of `K_ε` that have this height, so the
pairings are the words in these pairs.  The part of degree `m` of `Z(K, K_ε)` is therefore the
iterated integral of the chords between the edges of the two knots.

## Main results

* `Kontsevich.FramedLimit.isPair_iff`: the pairs at a regular level.
* `Kontsevich.FramedLimit.finsum_pairings_eq_sum`: the sum over the pairings as a sum over words.
* `Kontsevich.FramedLimit.preliminaryFramedIntegral_term_eq`: the part of degree `m`.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-! ### The points of a knot at a level without critical points -/

section Point

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- A point of a knot at a level without critical points is the point of an edge that has this
height. -/
theorem exists_edgePoint_eq_of_deriv_ne_zero (hP : M.PresentsBy K s) {t x : ℝ}
    (hreg : ∀ y, K.height 0 y = t → deriv (K.height 0) y ≠ 0) (hx : 0 ≤ x ∧ x < 2 * Real.pi)
    (hh : K.height 0 x = t) : ∃ e : Fin M.c, M.Alive e t ∧ (edgePoint K s e t).2 = x := by
  have hlevel : integral.IsRegularLevel K t := by
    rw [hP.isRegularLevel_iff]
    constructor
    · obtain ⟨e, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero (hreg x hh)
      have halive := hP.alive_height hk
      rw [(K.periodic_height 0).int_mul k x, hh] at halive
      exact ⟨e, halive⟩
    · exact fun e he => hreg _ he (hP.deriv_height_castSucc e)
  obtain ⟨e, he, hp⟩ := hP.exists_edgePoint_eq hlevel (p := (0, x)) hx hh
  exact ⟨e, he, congrArg Prod.snd hp⟩

end Point

section Bridge

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ} {K' : Knot3} {M M' : Picture}
  {s : Fin (M.c + 1) → ℝ} {s' : Fin (M'.c + 1) → ℝ}

/-- The copy of the framed knot is the curve of the knot `K'`. -/
theorem copy_eq (hK' : ∀ x, K' 0 x = K.shiftPoint ε x) :
    preliminaryFramedIntegral.copy K ε = K' 0 :=
  funext fun x => (hK' x).symm

/-- At a regular level the pairs of a point of `K` and a point of its copy are the pairs of the
points of an edge of `K` and an edge of the copy that have this height. -/
theorem isPair_iff (hK' : ∀ x, K' 0 x = K.shiftPoint ε x) (hP : M.PresentsBy K.toLink s)
    (hP' : M'.PresentsBy K' s') {t : ℝ} (ht : preliminaryFramedIntegral.IsRegularLevel K ε t)
    (p : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair K ε t p ↔
      ∃ q : Fin M.c × Fin M'.c, (M.Alive q.1 t ∧ M'.Alive q.2 t) ∧
        p = ((edgePoint K.toLink s q.1 t).2, (edgePoint K' s' q.2 t).2) := by
  have hreg := ht.2
  unfold preliminaryFramedIntegral.IsPair
  rw [copy_eq hK'] at hreg ⊢
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨e, he, hpe⟩ := exists_edgePoint_eq_of_deriv_ne_zero hP (fun y => (hreg y).1) h1 h3
    obtain ⟨f, hf, hpf⟩ := exists_edgePoint_eq_of_deriv_ne_zero hP' (fun y => (hreg y).2) h2 h4
    exact ⟨(e, f), ⟨he, hf⟩, Prod.ext hpe.symm hpf.symm⟩
  · rintro ⟨⟨e, f⟩, ⟨he, hf⟩, rfl⟩
    exact ⟨edgePoint_mem _ _ _ _, edgePoint_mem _ _ _ _, hP.height_edgePoint he,
      hP'.height_edgePoint hf⟩

/-- The form of the chord of two edges at a height of both is `(4πi)⁻¹` times the signed form of
the pair of their points. -/
theorem mixedChords_form_eq (hK' : ∀ x, K' 0 x = K.shiftPoint ε x) (hP : M.PresentsBy K.toLink s)
    (hP' : M'.PresentsBy K' s') {q : Fin M.c × Fin M'.c} {t : ℝ}
    (hq : M.Alive q.1 t ∧ M'.Alive q.2 t) :
    (mixedChords K.toLink K' M M' s s').form q t =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (preliminaryFramedIntegral.sign (K.toFun 0) (edgePoint K.toLink s q.1 t).2 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε)
            (edgePoint K' s' q.2 t).2 *
          preliminaryFramedIntegral.pairForm K ε
            ((edgePoint K.toLink s q.1 t).2, (edgePoint K' s' q.2 t).2)) := by
  have h1 : preliminaryFramedIntegral.sign (K.toFun 0) (edgePoint K.toLink s q.1 t).2 =
      bif M.up q.1 then 1 else -1 := by
    rw [Bool.cond_eq_ite]
    exact hP.sign_edgePoint hq.1
  have h2 : preliminaryFramedIntegral.sign (K' 0) (edgePoint K' s' q.2 t).2 =
      bif M'.up q.2 then 1 else -1 := by
    rw [Bool.cond_eq_ite]
    exact hP'.sign_edgePoint hq.2
  have h3 : preliminaryFramedIntegral.slope (K.toFun 0) (edgePoint K.toLink s q.1 t).2 =
      deriv (M.pos q.1) t := hP.slope_edgePoint hq.1
  have h4 : preliminaryFramedIntegral.slope (K' 0) (edgePoint K' s' q.2 t).2 =
      deriv (M'.pos q.2) t := hP'.slope_edgePoint hq.2
  have h5 : preliminaryFramedIntegral.planar (K.toFun 0) (edgePoint K.toLink s q.1 t).2 =
      M.pos q.1 t := hP.planar_edgePoint hq.1
  have h6 : preliminaryFramedIntegral.planar (K' 0) (edgePoint K' s' q.2 t).2 =
      M'.pos q.2 t := hP'.planar_edgePoint hq.2
  unfold preliminaryFramedIntegral.pairForm
  rw [copy_eq hK', h1, h2, h3, h4, h5, h6]
  exact (if_pos hq).trans (by ring)

/-- The form of a chord is zero at a height that one of its edges does not have. -/
theorem mixedChords_form_eq_zero {K₀ K' : Knot3} {q : Fin M.c × Fin M'.c} {t : ℝ}
    (hq : ¬ (M.Alive q.1 t ∧ M'.Alive q.2 t)) : (mixedChords K₀ K' M M' s s').form q t = 0 :=
  if_neg hq

/-- At regular levels, the sum over the pairings with a given diagram is, up to the constant, the
sum over the words of chords with this diagram of the products of their forms. -/
theorem finsum_pairings_eq_sum (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s') {m : ℕ} {τ : Fin m → ℝ}
    (hτ : ∀ j, preliminaryFramedIntegral.IsRegularLevel K ε (τ j)) (D : OnCircles 1) :
    ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      (∑ᶠ P ∈ {P : Fin m → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = D},
        ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0) (P j).1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) (P j).2 *
          preliminaryFramedIntegral.pairForm K ε (P j))) =
    ∑ w : Fin m → Fin M.c × Fin M'.c,
      (∏ j, (mixedChords K.toLink K' M M' s s').form (w j) (τ j)) *
        Set.indicator {D} (fun _ => 1) ((mixedChords K.toLink K' M M' s s').diagram w τ) := by
  classical
  set F := mixedChords K.toLink K' M M' s s' with hF
  set W : Finset (Fin m → Fin M.c × Fin M'.c) := Finset.univ.filter fun w =>
    (∀ j, M.Alive (w j).1 (τ j) ∧ M'.Alive (w j).2 (τ j)) ∧ F.diagram w τ = D with hW
  set Φ : (Fin m → Fin M.c × Fin M'.c) → Fin m → ℝ × ℝ :=
    fun w j => ((edgePoint K.toLink s (w j).1 (τ j)).2, (edgePoint K' s' (w j).2 (τ j)).2) with hΦ
  have hdiag : ∀ w, preliminaryFramedIntegral.diagram (Φ w) = F.diagram w τ := fun w => rfl
  have himg : {P : Fin m → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (P j)) ∧
      preliminaryFramedIntegral.diagram P = D} = Φ '' (W : Set _) := by
    ext P
    constructor
    · rintro ⟨hc, hD⟩
      choose q hq hPq using fun j => (isPair_iff hK' hP hP' (hτ j) (P j)).1 (hc j)
      have hPΦ : P = Φ q := funext hPq
      refine ⟨q, ?_, hPΦ.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hq, by rw [← hdiag, ← hPΦ, hD]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, ha, hD⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact ⟨fun j => (isPair_iff hK' hP hP' (hτ j) _).2 ⟨w j, ha j, rfl⟩, by rw [hdiag, hD]⟩
  have hinj : Set.InjOn Φ (W : Set _) := by
    intro w hw w' hw' h
    obtain ⟨-, ha, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨-, ha', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    funext j
    have hj := Prod.ext_iff.1 (congrFun h j)
    exact Prod.ext (hP.edgePoint_injective (ha j).1 (ha' j).1 (Prod.ext rfl hj.1))
      (hP'.edgePoint_injective (ha j).2 (ha' j).2 (Prod.ext rfl hj.2))
  have hprod : ∀ w ∈ W, ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0) (Φ w j).1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) (Φ w j).2 *
          preliminaryFramedIntegral.pairForm K ε (Φ w j)) = ∏ j, F.form (w j) (τ j) := by
    intro w hw
    obtain ⟨-, ha, -⟩ := Finset.mem_filter.1 hw
    refine ((Finset.prod_congr rfl fun j _ => mixedChords_form_eq hK' hP hP' (ha j)).trans ?_).symm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.mul_sum,
    Finset.sum_congr rfl hprod, hW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : ∀ j, M.Alive (w j).1 (τ j) ∧ M'.Alive (w j).2 (τ j)
  · by_cases h2 : F.diagram w τ = D
    · rw [if_pos ⟨h1, h2⟩, Set.indicator_of_mem (Set.mem_singleton_iff.2 h2), mul_one]
    · rw [if_neg fun h => h2 h.2, Set.indicator_of_notMem fun h => h2 (Set.mem_singleton_iff.1 h),
        mul_zero]
  · obtain ⟨j, hj⟩ := not_forall.1 h1
    rw [if_neg fun h => h1 h.1,
      Finset.prod_eq_zero (Finset.mem_univ j) (mixedChords_form_eq_zero hj), zero_mul]

/-! ### The regular levels -/

/-- The regular levels are the heights with a point of the two knots strictly below and one strictly
above that are no critical values. -/
theorem isRegularLevel_iff (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s') (t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel K ε t ↔
      ((∃ x, K.toLink.height 0 x < t ∨ K'.height 0 x < t) ∧
        ∃ x, t < K.toLink.height 0 x ∨ t < K'.height 0 x) ∧
      (∀ e : Fin M.c, K.toLink.height 0 (s e.castSucc) ≠ t) ∧
        ∀ e : Fin M'.c, K'.height 0 (s' e.castSucc) ≠ t := by
  have key : ∀ {K₀ : Knot3} {M₀ : Picture} {s₀ : Fin (M₀.c + 1) → ℝ}, M₀.PresentsBy K₀ s₀ →
      ((∀ x, K₀.height 0 x = t → deriv (K₀.height 0) x ≠ 0) ↔
        ∀ e : Fin M₀.c, K₀.height 0 (s₀ e.castSucc) ≠ t) := by
    intro K₀ M₀ s₀ h
    refine ⟨fun hreg e he => hreg _ he (h.deriv_height_castSucc e), fun hne x hx h0 => ?_⟩
    obtain ⟨e, k, rfl⟩ := (h.crit x).1 h0
    exact hne e (by rw [← hx, (K₀.periodic_height 0).int_mul k])
  unfold preliminaryFramedIntegral.IsRegularLevel
  rw [copy_eq hK', ← key hP, ← key hP', ← forall_and]
  rfl

/-- The regular levels form a measurable set. -/
theorem measurableSet_isRegularLevel (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s') :
    MeasurableSet {t | preliminaryFramedIntegral.IsRegularLevel K ε t} := by
  simp only [isRegularLevel_iff hK' hP hP', ofPred_and, ofPred_exists, ofPred_forall, ofPred_or]
  refine (((isOpen_iUnion fun x => (isOpen_lt continuous_const continuous_id).union
    (isOpen_lt continuous_const continuous_id)).measurableSet).inter
    (isOpen_iUnion fun x => (isOpen_lt continuous_id continuous_const).union
    (isOpen_lt continuous_id continuous_const)).measurableSet).inter
    ((MeasurableSet.iInter fun e => ?_).inter (MeasurableSet.iInter fun e => ?_))
  · exact (measurableSet_eq_fun measurable_const measurable_id).compl
  · exact (measurableSet_eq_fun measurable_const measurable_id).compl

/-- The decreasing sequences of regular levels form a measurable set. -/
theorem measurableSet_levels (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s') (m : ℕ) :
    MeasurableSet (preliminaryFramedIntegral.levels K ε m) := by
  have h : preliminaryFramedIntegral.levels K ε m = {τ | StrictAnti τ} ∩
      ⋂ j, (fun τ : Fin m → ℝ => τ j) ⁻¹'
        {t | preliminaryFramedIntegral.IsRegularLevel K ε t} := by
    ext τ
    simp only [preliminaryFramedIntegral.levels, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_preimage]
  rw [h]
  exact (measurableSet_strictAnti m).inter (MeasurableSet.iInter fun j =>
    measurable_pi_apply j (measurableSet_isRegularLevel hK' hP hP'))

/-- The integral of a word of chords over the decreasing sequences of regular levels is its integral
over all decreasing sequences: off a null set, a form vanishes at the other sequences. -/
theorem setIntegral_levels_eq (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s') {m : ℕ}
    (w : Fin m → Fin M.c × Fin M'.c) (g : (Fin m → ℝ) → ℂ) :
    ∫ τ in preliminaryFramedIntegral.levels K ε m,
        (∏ j, (mixedChords K.toLink K' M M' s s').form (w j) (τ j)) * g τ =
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        (∏ j, (mixedChords K.toLink K' M M' s s').form (w j) (τ j)) * g τ := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_strictAnti m).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_critical_eq_zero K.toLink s m),
    measure_eq_zero_iff_ae_notMem.1 (volume_critical_eq_zero K' s' m)] with τ hτ hτ' hmem
  obtain ⟨j, hj⟩ : ∃ j, ¬ preliminaryFramedIntegral.IsRegularLevel K ε (τ j) := by
    by_contra hcon
    exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
  have hdead : ¬ (M.Alive (w j).1 (τ j) ∧ M'.Alive (w j).2 (τ j)) := fun ha => by
    refine hj ((isRegularLevel_iff hK' hP hP' _).2 ⟨?_, fun e he => hτ ⟨j, e, he.symm⟩,
      fun e he => hτ' ⟨j, e, he.symm⟩⟩)
    obtain ⟨⟨p, q, hp, hq⟩, -⟩ := (hP.isRegularLevel_iff (τ j)).2
      ⟨⟨_, ha.1⟩, fun e he => hτ ⟨j, e, he.symm⟩⟩
    rw [Subsingleton.elim p.1 0] at hp
    rw [Subsingleton.elim q.1 0] at hq
    exact ⟨⟨p.2, Or.inl hp⟩, q.2, Or.inl hq⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (mixedChords_form_eq_zero hdead), zero_mul]

/-! ### The integral -/

/-- The coefficient of a chord diagram in `Z(K, K_ε)` is the iterated integral of the words of
chords with this diagram. -/
theorem preliminaryFramedIntegral_coefficient_eq (hK' : ∀ x, K' 0 x = K.shiftPoint ε x)
    (hP : M.PresentsBy K.toLink s) (hP' : M'.PresentsBy K' s')
    (hint : ∀ q, Integrable ((mixedChords K.toLink K' M M' s s').form q)) (m : ℕ)
    (D : OnCircles 1) :
    preliminaryFramedIntegral.coefficient K ε m D =
      (mixedChords K.toLink K' M M' s s').value m (Set.indicator {D} fun _ => 1) := by
  unfold preliminaryFramedIntegral.coefficient ChordFamily.value
  rw [← integral_const_mul, setIntegral_congr_fun (measurableSet_levels hK' hP hP' m)
    fun τ hτ => finsum_pairings_eq_sum hK' hP hP' hτ.2 D, integral_finsetSum _ fun w _ =>
      (ChordFamily.integrable_integrand _ hint (measurable_mixedChords_foot hP hP')
        w _).integrableOn]
  exact Finset.sum_congr rfl fun w _ => setIntegral_levels_eq hK' hP hP' w _

end Bridge

/-- The part of degree `m` of the integral `Z(K, K_ε)` of a framed knot and its copy is the iterated
integral of the chords between the edges of the two knots. -/
theorem preliminaryFramedIntegral_term_eq (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε : ℝ) {K' : Knot3} (hK' : ∀ x, K' 0 x = K.shiftPoint ε x) {M M' : Picture}
    {s : Fin (M.c + 1) → ℝ} {s' : Fin (M'.c + 1) → ℝ} (hP : M.PresentsBy K.toLink s)
    (hP' : M'.PresentsBy K' s')
    (hint : ∀ q, Integrable ((mixedChords K.toLink K' M M' s s').form q)) (m : ℕ) :
    preliminaryFramedIntegral.term K ε m = (mixedChords K.toLink K' M M' s s').term m := by
  unfold preliminaryFramedIntegral.term ChordFamily.term
  simp only [preliminaryFramedIntegral_coefficient_eq hK' hP hP' hint]

end Kontsevich.FramedLimit

end
