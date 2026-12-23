/-
Excision at a real marked point, and the Fredholm index as a sum over the ends.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Affine
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Limits

/-!
# Excision at the ends

Cutting along a half circle about a real marked point `a` and gluing crosswise takes the half plane
with the marked points `X` to one that has the end at `a` no more.  So an operator whose term of
order zero has invertible limits at all ends is Fredholm, and its index is a sum over the ends.

## Main results

* `ScaledHalfPlane.excision`: cutting along a half circle and gluing crosswise.
* `ScaledHalfPlane.isFredholm_index`: operators with invertible limits are Fredholm.
* `ScaledHalfPlane.index_operator_eq`: the index is a sum over the ends.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X X' : Finset ℂ} {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {a : ℂ}
  {T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
  {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- Operators with the same real marked points and limits are Fredholm together and have the same
index. -/
theorem HasLimits.isFredholm_index_eq (hX : IsMarking X) (hX' : IsMarking X')
    (hXX' : ∀ x ∈ upperHalf, x ∈ X ↔ x ∈ X') (h : HasLimits X B T T') (h' : HasLimits X' B' T T')
    (hF : (operator X (fun _ => 1) F B).IsFredholm) :
    (operator X' (fun _ => 1) F B').IsFredholm ∧
      (operator X' (fun _ => 1) F B').toLinearMap.index =
        (operator X (fun _ => 1) F B).toLinearMap.index := by
  have hg : IsRotation (fun _ : Unit => X) (fun _ : Unit => X') fun _ _ _ => 1 :=
    ⟨fun _ _ => ⟨contDiff_const, ⟨1, by simpa using! HasCompactSupport.zero⟩, fun z _ => hXX' z⟩,
      by simp, by simp⟩
  have h1 : IsSmall X fun z => (1 : ℝ) • (B' z - B z) :=
    isSmall_of_ends hX (fun a ha ha' => ((h'.hasEnd a ((hXX' a ha'.ge).1 ha) ha').2.sub
      (h.hasEnd a ha ha').2).smul (χ := fun _ => 1) (by simp))
      ((h'.hasTop.2.sub h.hasTop.2).smul (χ := fun _ => 1) (by simp))
  have h2 := hg.isFredholm_index_eq (F := F) (fun _ => hX) (fun _ => hX') (fun _ => h.isTerm hX)
    (fun _ => h'.isTerm hX') (fun _ _ => h1) fun _ => hF
  exact ⟨h2.1 (), by simpa using h2.2⟩

/-- A rotation from the one axis to the other across an annulus. -/
theorem exists_rotation (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ s c : ℂ → ℝ, ContDiff ℝ ∞ s ∧
    ContDiff ℝ ∞ c ∧ (∀ z, s z ^ 2 + c z ^ 2 = 1) ∧ (∀ z, ‖z - a‖ ≤ δ → s z = 0) ∧
    ∀ z, 2 * δ ≤ ‖z - a‖ → s z = 1 := by
  let φ : ℂ → ℝ := fun z => Real.pi / 2 * Real.smoothTransition ((‖z - a‖ ^ 2 / δ ^ 2 - 1) / 3)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _).sub contDiff_const |>.div_const _))
  refine ⟨fun z => Real.sin (φ z), fun z => Real.cos (φ z), Real.contDiff_sin.comp hφ,
    Real.contDiff_cos.comp hφ, fun z => Real.sin_sq_add_cos_sq _, fun z hz => ?_, fun z hz => ?_⟩
  · have h : ‖z - a‖ ^ 2 / δ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      gcongr
    simp only [φ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero]
  · have h : 4 ≤ ‖z - a‖ ^ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    simp only [φ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.sin_pi_div_two]

theorem hasEnd_smul_of_eventually {χ : ℂ → ℝ} (h : ∀ᶠ z in 𝓝 a, χ z = 0) :
    HasEnd (fun z => χ z • B z) a fun _ => 0 := by
  refine (hasEnd_of_continuousWithinAt (B := fun _ => 0) continuousWithinAt_const).congr
    (eventually_nhdsWithin_of_eventually_nhds (h.mono fun z hz => ?_))
  exact ((congrArg (· • B z) hz).trans (zero_smul ℝ (B z))).symm

theorem hasTop_smul_of_eventually {χ : ℂ → ℝ} (h : ∀ᶠ z in cobounded ℂ, χ z = 0) :
    HasTop (fun z => χ z • B z) fun _ => 0 := by
  refine hasTop_zero.congr ((h.mono fun z hz => ?_).filter_mono inf_le_left)
  exact ((congrArg (· • B z) hz).trans (zero_smul ℝ (B z))).symm

variable {X₀ P Q : Finset ℂ} {B₀ BP BQ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- **Excision at a real point.**  Cutting along a half circle about a marked point `a` and gluing
crosswise takes the marking `X₀` and the pair `a`, `∞` to the marking `X` with the further point `a`
and a half plane with the one end at `∞`. -/
theorem excision (hX₀ : IsMarking X₀) (hQ : IsMarking Q) (hX : IsMarking X) (hP : IsMarking P)
    (ha : a ∈ upperHalf) (ha₀ : a ∉ X₀) (hXX₀ : ∀ x ∈ upperHalf, x ∈ X ↔ x = a ∨ x ∈ X₀)
    (hP' : ∀ x ∈ upperHalf, x ∉ P) (hQ' : ∀ x ∈ upperHalf, x ∈ Q ↔ x = a)
    (h₀ : HasLimits X₀ B₀ T T') (hBQ : HasLimits Q BQ T (T a)) (h : HasLimits X B T T')
    (hBP : HasLimits P BP T (T a)) (hF₀ : (operator X₀ (fun _ => 1) F B₀).IsFredholm)
    (hFQ : (operator Q (fun _ => 1) F BQ).IsFredholm) :
    ((operator X (fun _ => 1) F B).IsFredholm ∧ (operator P (fun _ => 1) F BP).IsFredholm) ∧
      (operator X (fun _ => 1) F B).toLinearMap.index +
        (operator P (fun _ => 1) F BP).toLinearMap.index =
      (operator X₀ (fun _ => 1) F B₀).toLinearMap.index +
        (operator Q (fun _ => 1) F BQ).toLinearMap.index := by
  obtain ⟨δ, hδ, hδX⟩ : ∃ δ > 0, ∀ x ∈ X₀, 2 * δ < ‖x - a‖ := by
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 X₀.finite_toSet.isClosed.isOpen_compl a ha₀
    refine ⟨ε / 3, by positivity, fun x hx => ?_⟩
    by_contra h2
    exact h1 (mem_ball_iff_norm.2 (by linarith)) hx
  obtain ⟨s, c, hs, hc, hsc, hs0, hs1⟩ := exists_rotation a hδ
  have hc0 : ∀ z, 2 * δ ≤ ‖z - a‖ → c z = 0 := fun z hz => by
    have := hsc z
    rw [hs1 z hz] at this
    nlinarith
  have hsa : ∀ᶠ z in 𝓝 a, s z = 0 := by
    filter_upwards [Metric.closedBall_mem_nhds a hδ] with z hz
    exact hs0 z (mem_closedBall_iff_norm.1 hz)
  have hcb : ∀ b ∈ X₀, ∀ᶠ z in 𝓝 b, c z = 0 := fun b hb =>
    mem_of_superset ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
      (hδX b hb)) fun z hz => hc0 z (le_of_lt hz)
  have hct : ∀ᶠ z in cobounded ℂ, 2 * δ ≤ ‖z - a‖ := by
    filter_upwards [hasBasis_cobounded_norm.mem_of_mem (i := ‖a‖ + 2 * δ) trivial] with z hz
    have : ‖a‖ + 2 * δ ≤ ‖z‖ := hz
    linarith [norm_sub_norm_le z a]
  have hs1' : ∀ z, |s z| ≤ 1 := fun z => abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hsc z])
  have hc1' : ∀ z, |c z| ≤ 1 := fun z => abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hsc z])
  have hsS : HasCompactSupport fun z => s z - 1 :=
    .intro (isCompact_closedBall a (2 * δ)) fun z hz => sub_eq_zero.2 (hs1 z (by
      rw [mem_closedBall_iff_norm, not_le] at hz
      exact hz.le))
  have hcS : HasCompactSupport fun z => c z - 0 :=
    .intro (isCompact_closedBall a (2 * δ)) fun z hz => sub_eq_zero.2 (hc0 z (by
      rw [mem_closedBall_iff_norm, not_le] at hz
      exact hz.le))
  have has : ∀ z ∈ tsupport s, z ≠ a := fun z hz h1 =>
    notMem_tsupport_iff_eventuallyEq.2 (h1 ▸ hsa) hz
  have hcX₀ : ∀ z ∈ tsupport c, z ∉ X₀ := fun z hz h1 =>
    notMem_tsupport_iff_eventuallyEq.2 (hcb z h1) hz
  have hr : IsRotation ![X₀, Q] ![X, P] ![![s, c], ![c, fun z => -s z]] := by
    refine ⟨Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨hs, ⟨1, hsS⟩, fun z hz hz' => ?_⟩,
      ⟨hc, ⟨0, hcS⟩, fun z hz hz' => ?_⟩⟩, Fin.forall_fin_two.2 ⟨⟨hc, ⟨0, hcS⟩, fun z hz hz' => ?_⟩,
      ⟨hs.neg, ⟨-1, ?_⟩, fun z hz hz' => ?_⟩⟩⟩, ?_, ?_⟩
    · exact ((hXX₀ z hz').trans (or_iff_right (has z hz))).symm
    · exact iff_of_false (hcX₀ z hz) (hP' z hz')
    · exact (hQ' z hz').trans ((hXX₀ z hz').trans (or_iff_left (hcX₀ z hz))).symm
    · have h1 : (fun z => -s z - -1) = -fun z => s z - 1 := funext fun z => (neg_sub' _ _).symm
      exact h1 ▸ hsS.neg
    · exact iff_of_false (fun h => has z (by simpa [tsupport] using! hz) ((hQ' z hz').1 h))
        (hP' z hz')
    · simp [Fin.forall_fin_two, ← sq, hsc, add_comm (c _ ^ 2), mul_comm (c _)]
    · simp [Fin.forall_fin_two, ← sq, hsc, add_comm (c _ ^ 2), mul_comm (c _)]
  have h1 := hr.isFredholm_index_eq (F := F) (B := ![B₀, BQ]) (B' := ![B, BP])
    (Fin.forall_fin_two.2 ⟨hX₀, hQ⟩) (Fin.forall_fin_two.2 ⟨hX, hP⟩)
    (Fin.forall_fin_two.2 ⟨h₀.isTerm hX₀, hBQ.isTerm hQ⟩)
    (Fin.forall_fin_two.2 ⟨h.isTerm hX, hBP.isTerm hP⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    (Fin.forall_fin_two.2 ⟨hF₀, hFQ⟩)
  · have h2 := h1.2
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
    exact ⟨Fin.forall_fin_two.1 h1.1, h2⟩
  · exact isSmall_of_ends hX₀ (fun b hb hb' => ((h.hasEnd b ((hXX₀ b hb'.ge).2 (.inr hb)) hb').2.sub
      (h₀.hasEnd b hb hb').2).smul hs1') ((h.hasTop.2.sub h₀.hasTop.2).smul hs1')
  · exact isSmall_of_ends hX₀ (fun b hb _ => hasEnd_smul_of_eventually (hcb b hb))
      (hasTop_smul_of_eventually (hct.mono hc0))
  · exact isSmall_of_ends hQ (fun b hb hb' => by
      obtain rfl := (hQ' b hb'.ge).1 hb
      exact ((h.hasEnd b ((hXX₀ b hb'.ge).2 (.inl rfl)) hb').2.sub
        (hBQ.hasEnd b hb hb').2).smul hc1') (hasTop_smul_of_eventually (hct.mono hc0))
  · exact isSmall_of_ends hQ (fun b hb hb' => hasEnd_smul_of_eventually (by
      obtain rfl := (hQ' b hb'.ge).1 hb
      simpa using! hsa)) ((hBP.hasTop.2.sub hBQ.hasTop.2).smul (χ := fun z => -s z)
        (by simpa using hs1'))

variable {S : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The operator of an invertible end about a real point is Fredholm of index zero. -/
theorem isFredholm_end (hS : IsInvertibleEnd S) (ha : a.im = 0) :
    (operator {a} (fun _ => 1) (realBoundary d) fun z => endTerm S (z - a)).IsFredholm ∧
      (operator {a} (fun _ => 1) (realBoundary d) fun z => endTerm S (z - a)).toLinearMap.index =
        0 := by
  obtain ⟨M, N, -, -, h⟩ := exists_affineEquiv (F := realBoundary d) (X := {0}) (w := fun _ => 1)
    ⟨Finset.singleton_nonempty 0, by simp⟩ isWeight_one one_pos a.re
  have h0 : (operator {0} (fun _ => 1) (realBoundary d) (endTerm S)).IsFredholm ∧
      (operator {0} (fun _ => 1) (realBoundary d) (endTerm S)).toLinearMap.index = 0 :=
    isFredholm_index_of_bijective hS.2
  have h1 : ∀ Y B, Y = ({0} : Finset ℂ).image (fun x => ((1 : ℝ) : ℂ) * x + (a.re : ℂ)) →
      B = (fun z : ℂ => (((1 : ℝ) : ℂ)⁻¹) • endTerm S ((z - a.re) / (1 : ℝ))) →
      (operator Y (fun _ => 1) (realBoundary d) B).IsFredholm ∧
        (operator Y (fun _ => 1) (realBoundary d) B).toLinearMap.index = 0 := by
    rintro _ _ rfl rfl
    have h2 := isFredholm_index_eq_of_intertwine h0.1 M.toContinuousLinearEquiv
      N.toContinuousLinearEquiv (u' := operator _ _ _ _) ((congrArg IsCompactOperator
        (funext fun ξ => (sub_eq_zero.2 (h (endTerm S) ξ).symm).symm)).mp isCompactOperator_zero)
    exact ⟨h2.1, h2.2.trans h0.2⟩
  have ha' : (a.re : ℂ) = a := Complex.ext rfl ha.symm
  exact h1 _ _ (by simp [ha']) (funext fun z => by simp [ha'])

/-- Without real marked points the operator is Fredholm. -/
theorem isFredholm_of_forall_notMem (hS : IsInvertibleEnd S) (hP : IsMarking P)
    (hP' : ∀ x ∈ upperHalf, x ∉ P) (h : HasLimits P B (fun _ => S) S) :
    (operator P (fun _ => 1) (realBoundary d) B).IsFredholm := by
  have h5 : (5 : ℂ).im ≤ 0 := by simp
  have hX : IsMarking {0, 5} := ⟨⟨0, by simp⟩, by simp⟩
  obtain ⟨B', hB'⟩ := exists_hasLimits (X := {0, 5}) (T := fun _ => S) (fun _ _ _ => hS.1) hS.1
  have h0 : HasLimits {0} (fun z => endTerm S (z - 0)) (fun _ => S) S :=
    hasLimits_endTerm hS.1 (by simp)
  exact (excision (a := 0) (isMarking_singleton h5) (isMarking_singleton (by simp)) hX hP
    (by simp [upperHalf]) (by simp) (by simp) hP' (by simp) (hasLimits_endTerm hS.1 h5) h0 hB' h
    (isFredholm_end hS (by simp)).1 (isFredholm_end hS (by simp)).1).1.2

/-- The term that defines the index of an end has this end alone. -/
theorem hasLimits_endIndex (hS : ContinuousOn S (Icc 0 Real.pi)) :
    HasLimits {-Complex.I} (fun z => Real.smoothTransition (‖z‖ - 1) • endTerm S z) (fun _ => S)
      S := by
  have hc : Continuous fun z : ℂ => Real.smoothTransition (‖z‖ - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h1 {z : ℂ} (hz : ‖z‖ ≤ 1) : Real.smoothTransition (‖z‖ - 1) • endTerm S z = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact zero_smul ℝ (endTerm S z)
  refine ⟨fun z hz => ?_, fun a ha ha' => ?_, hS, ?_⟩
  · by_cases h0 : z = 0
    · subst h0
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds ?_) (h1 (by simp))
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with y hy
      exact h1 (mem_ball_zero_iff.1 hy).le
    · exact ((hc.continuousOn.smul (continuousOn_endTerm hS)) z ⟨hz.1, h0⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
          (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0)))
  · rw [Finset.mem_singleton.1 ha] at ha'
    norm_num at ha'
  · refine (hasTop_endTerm hS (b := 0) (by simp)).congr (Eventually.filter_mono inf_le_left ?_)
    filter_upwards [hasBasis_cobounded_norm.mem_of_mem (i := 2) trivial] with z hz
    have : 2 ≤ ‖z‖ := hz
    rw [sub_zero, Real.smoothTransition.one_of_one_le (by linarith)]
    exact (one_smul ℝ (endTerm S z)).symm

/-- **Fredholm operators and their index.**  An operator with invertible limits is Fredholm, and its
index is a sum over the ends. -/
theorem isFredholm_index (hX : IsMarking X) (h : HasLimits X B T T')
    (hT : ∀ a ∈ X, a.im = 0 → IsInvertibleEnd (T a)) (hT' : IsInvertibleEnd T') :
    (operator X (fun _ => 1) (realBoundary d) B).IsFredholm ∧
      (operator X (fun _ => 1) (realBoundary d) B).toLinearMap.index =
        endIndex T' - ∑ a ∈ X with a.im = 0, endIndex (T a) := by
  have hI : IsMarking {-Complex.I} := isMarking_singleton (by simp)
  have hI' : ∀ x ∈ upperHalf, x ∉ ({-Complex.I} : Finset ℂ) := fun x hx h => by
    rw [Finset.mem_singleton.1 h] at hx
    norm_num [upperHalf] at hx
  induction hn : (X.filter fun a => a.im = 0).card generalizing X B with
  | zero =>
    have h0 := Finset.card_eq_zero.1 hn
    have hX' : ∀ x ∈ upperHalf, x ∉ X := fun x hx hxX => Finset.notMem_empty x
      (h0 ▸ Finset.mem_filter.2 ⟨hxX, (hX.2 x hxX).antisymm hx⟩)
    have h1 : HasLimits X B (fun _ => T') T' :=
      h.congr fun a ha ha' => absurd ha (hX' a ha'.ge)
    have h2 := isFredholm_of_forall_notMem hT' hX hX' h1
    refine ⟨h2, ?_⟩
    rw [h0, Finset.sum_empty, sub_zero]
    exact (h1.isFredholm_index_eq hX hI (fun x hx => iff_of_false (hX' x hx) (hI' x hx))
      (hasLimits_endIndex hT'.1) h2).2.symm
  | succ n ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    obtain ⟨haX, ha0⟩ := Finset.mem_filter.1 ha
    let X₀ := insert (a - Complex.I) (X.erase a)
    have hX₀ : IsMarking X₀ := by
      refine ⟨Finset.insert_nonempty _ _, fun b hb => ?_⟩
      obtain rfl | hb := Finset.mem_insert.1 hb
      · simp [ha0]
      · exact hX.2 b (Finset.mem_of_mem_erase hb)
    have hm : ∀ x ∈ upperHalf, x ∈ X₀ ↔ x ≠ a ∧ x ∈ X := fun x hx => by
      rw [Finset.mem_insert, Finset.mem_erase, or_iff_right]
      rintro rfl
      norm_num [upperHalf, ha0] at hx
    have hf : X₀.filter (fun a => a.im = 0) = (X.filter fun a => a.im = 0).erase a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, ← and_assoc]
      exact and_congr_left fun hx => hm x hx.ge
    obtain ⟨B₀, hB₀⟩ := exists_hasLimits (X := X₀) (T := T) (fun b hb hb' =>
      (hT b ((hm b hb'.ge).1 hb).2 hb').1) hT'.1
    obtain ⟨h1, h2⟩ := ih hX₀ hB₀ (fun b hb hb' => hT b ((hm b hb'.ge).1 hb).2 hb')
      (by rw [hf, Finset.card_erase_of_mem ha, hn, Nat.add_sub_cancel])
    obtain ⟨h3, h4⟩ := isFredholm_end (hT a haX ha0) ha0
    have h5 := excision hX₀ (isMarking_singleton ha0.le) hX hI ha0.ge
      (fun h => ((hm a ha0.ge).1 h).1 rfl) (fun x hx => by rw [hm x hx]; grind) hI' (by simp) hB₀
      ((hasLimits_endTerm (hT a haX ha0).1 ha0.le).congr (by simp)) h
      ((hasLimits_endIndex (hT a haX ha0).1).congr fun b hb hb' => absurd hb (hI' b hb'.ge)) h1 h3
    refine ⟨h5.1.1, ?_⟩
    have h6 := h5.2
    rw [h2, h4, hf] at h6
    have h7 := Finset.add_sum_erase _ (fun a => endIndex (T a)) ha
    rw [← h7]
    change _ + endIndex (T a) = _ at h6
    linarith

/-- **The index** of an operator with invertible limits is the sum of those of its ends. -/
theorem index_operator_eq (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X))
    (hT : ∀ a ∈ X, a.im = 0 → IsInvertibleEnd (T a) ∧ HasEnd B a (T a)) (hT' : IsInvertibleEnd T')
    (h : HasTop B T') : (operator X (fun _ => 1) (realBoundary d) B).toLinearMap.index =
      endIndex T' - ∑ a ∈ X with a.im = 0, endIndex (T a) :=
  (isFredholm_index hX ⟨hB, fun a ha ha' => ⟨(hT a ha ha').1.1, (hT a ha ha').2⟩, hT'.1, h⟩
    (fun a ha ha' => (hT a ha ha').1) hT').2

end ScaledHalfPlane

end
