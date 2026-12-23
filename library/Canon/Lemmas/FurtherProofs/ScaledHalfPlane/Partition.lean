/-
Patching operators on marked half planes with a partition of unity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Patching
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.GaugeInsertion

/-!
# Patching with a partition of unity

An operator on a marked half plane that is near other ones on the supports of a partition of unity,
and has the added unknowns and equations of all of these, is invertible if they are.

## Main results

* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_partition`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

variable {d : ℕ}

/-- An added right-hand side of `P` as one for `R`. -/
private theorem exists_vector {U Q U' Q' : Type*} {N : ℕ} {C ε : ℝ} {P : BorderedOperator d U Q}
    {R : BorderedOperator d U' Q'} (hP : P.IsAdmissible N C) (hR : R.IsAdmissible N C) (hε : 0 ≤ ε)
    {s : U' → Lp (Fin d → ℂ) 4 (area R.marks R.weight)}
    {l : Q' → sections R.marks R.weight R.boundary →L[ℝ] ℝ} (h : R.IsBorder s l) {j : U} {i : U'}
    (hij : eLpNorm (fun z => scale R.marks z • (R.vector i z - P.vector j z)) 4
      (area R.marks R.weight) ≤ ENNReal.ofReal ε) :
    ∃ g : Lp (Fin d → ℂ) 4 (area R.marks R.weight),
      g =ᵐ[area R.marks R.weight] (fun z => scale R.marks z • P.vector j z) ∧ ‖s i - g‖ ≤ ε := by
  have hz' {z : ℂ} (hz : z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ)) :
      z ∈ upperHalf \ P.marks ∧ z ∈ upperHalf \ R.marks := by
    simpa [hz.1, not_or] using hz.2
  have hm : MemLp (fun z => scale R.marks z • (R.vector i z - P.vector j z)) 4
      (area R.marks R.weight) :=
    ⟨(aestronglyMeasurable_of_continuousOn (X := P.marks ∪ R.marks)
      (((continuousOn_scale hR.isMarking).mono fun z hz => (hz' hz).2).smul
        (((hR.continuousOn_vector i).mono fun z hz => (hz' hz).2).sub
          ((hP.continuousOn_vector j).mono fun z hz => (hz' hz).1)))).mono_ac
            (area_absolutelyContinuous _ _), hij.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨s i - hm.toLp, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (s i) hm.toLp, h.coeFn i, hm.coeFn_toLp] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, ← smul_sub, sub_sub_cancel]
  · rw [sub_sub_cancel, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hε hij

section Insertions

variable {ι : Type*} {V S : ι → Type*} [Fintype ι] [∀ k, Fintype (V k)] [∀ k, Fintype (S k)]

/-- A combination of small elements is small. -/
private theorem norm_sum_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ι}
    {x : V k → E} {a : ℝ} (ha : 0 ≤ a) (h : ∀ j, ‖x j‖ ≤ a) (q : V k → ℝ) :
    ‖∑ j, q j • x j‖ ≤ (∑ k, (Fintype.card (V k) : ℝ) + 1) * a * ‖q‖ := by
  have h₁ : ‖∑ j, q j • x j‖ ≤ ∑ _j : V k, ‖q‖ * a := norm_sum_le_of_le _ fun j _ => by
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm q j) (h j) (norm_nonneg _) (norm_nonneg _)
  have h₂ : (Fintype.card (V k) : ℝ) ≤ ∑ k, (Fintype.card (V k) : ℝ) :=
    Finset.single_le_sum (f := fun k => (Fintype.card (V k) : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ k)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁
  refine h₁.trans ?_
  calc _ = Fintype.card (V k) * a * ‖q‖ := by ring
    _ ≤ (∑ k, (Fintype.card (V k) : ℝ) + 1) * a * ‖q‖ := by gcongr; linarith

/-- Operators with insertions and restrictions that nearly commute with them and nearly respect the
borders. -/
private theorem isInvertible_of_insertions {P : ∀ k, BorderedOperator d (V k) (S k)}
    {R : BorderedOperator d (Σ k, V k) (Σ k, S k)} {m m' : ι → ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    {c ε M : ℝ} (ins : ∀ k, (P k).Insertion R (m' k) c ε) (res : ∀ k, R.Insertion (P k) (m k) c ε)
    {s : ∀ k, V k → Lp (Fin d → ℂ) 4 (area (P k).marks (P k).weight)}
    {l : ∀ k, S k → sections (P k).marks (P k).weight (P k).boundary →L[ℝ] ℝ}
    (h : ∀ k, (P k).IsBorder (s k) (l k))
    {s' : (Σ k, V k) → Lp (Fin d → ℂ) 4 (area R.marks R.weight)}
    {l' : (Σ k, S k) → sections R.marks R.weight R.boundary →L[ℝ] ℝ} (h' : R.IsBorder s' l')
    (hc : 1 ≤ c) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hP : ∀ k, (P k).IsInvertible M)
    (hW : ∀ ξ, ∑ k, (ins k).onSections ((res k).onSections ξ) = ξ)
    (hY : ∀ f, ∑ k, (ins k).onValues ((res k).onValues f) = f)
    (h₁ : ∀ k j, ‖(ins k).onValues (s k j) - s' ⟨k, j⟩‖ ≤ ε)
    (h₂ : ∀ k j, ‖(res k).onValues (s' ⟨k, j⟩) - s k j‖ ≤ ε)
    (h₃ : ∀ k k' j, k ≠ k' → ‖(res k').onValues (s' ⟨k, j⟩)‖ ≤ ε)
    (h₄ : ∀ k i ξ, |l' ⟨k, i⟩ ((ins k).onSections ξ) - l k i ξ| ≤ ε * ‖ξ‖)
    (h₅ : ∀ k k' i ξ, k ≠ k' → l' ⟨k', i⟩ ((ins k).onSections ξ) = 0)
    (h₆ : ∀ k i ξ, |l k i ((res k).onSections ξ) - l' ⟨k, i⟩ ξ| ≤ ε * ‖ξ‖)
    (hsmall : Fintype.card ι * c * M *
      ((Fintype.card ι + 2) * ((∑ k, (Fintype.card (V k) : ℝ) + 1) * ε)) ≤ 1 / 2) :
    R.IsInvertible (2 * Fintype.card ι * c * c * M) := by
  classical
  have : CompleteSpace (sections R.marks R.weight R.boundary) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  choose a haM ha using fun k => (h k).isInvertible_iff.1 (hP k)
  have hn : 0 ≤ ∑ k, (Fintype.card (V k) : ℝ) := by positivity
  have hle : ε ≤ (∑ k, (Fintype.card (V k) : ℝ) + 1) * ε := by nlinarith
  have hle' {E : Type _} [NormedAddCommGroup E] (x : E) :
      ε * ‖x‖ ≤ (∑ k, (Fintype.card (V k) : ℝ) + 1) * ε * ‖x‖ := by gcongr
  obtain ⟨e, he, heM⟩ := KnotContact.Gluing.exists_inverse_of_bordered_patching
    (operator R.marks R.weight R.boundary R.term)
    (fun k => (Fintype.linearCombination ℝ fun j => s' ⟨k, j⟩).toContinuousLinearMap)
    (fun k => ContinuousLinearMap.pi fun i => l' ⟨k, i⟩)
    (fun k => operator (P k).marks (P k).weight (P k).boundary (P k).term)
    (fun k => (Fintype.linearCombination ℝ (s k)).toContinuousLinearMap)
    (fun k => ContinuousLinearMap.pi (l k)) a (fun k x => by rw [ha]; rfl)
    (fun k => (ins k).onSections) (fun k => (res k).onSections) (fun k => (ins k).onValues)
    (fun k => (res k).onValues) hc hM (by positivity) hW hY haM
    (fun k => (ins k).norm_onSections_le) (fun k => (res k).norm_onValues_le)
    (fun k x => ((ins k).norm_operator_sub_le x).trans (hle' x))
    (fun k x => by
      rw [norm_sub_rev]
      exact ((res k).norm_operator_sub_le x).trans (hle' x))
    (fun k q => by
      simpa [Fintype.linearCombination_apply, smul_sub] using norm_sum_smul_le hε (h₁ k) q)
    (fun k q => by
      simpa [Fintype.linearCombination_apply, smul_sub] using norm_sum_smul_le hε (h₂ k) q)
    (fun k k' q hk => by
      simpa [Fintype.linearCombination_apply] using norm_sum_smul_le hε (fun j => h₃ k k' j hk) q)
    (fun k x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h₄ k i x).trans (hle' x))
    (fun k k' x hk => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simpa [h₅ k k' i x hk] using by positivity)
    (fun k x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [← norm_neg, Pi.sub_apply, neg_sub]
      exact (h₆ k i x).trans (hle' x)) hsmall
  exact h'.isInvertible_of_blocks e heM he

variable (V S) in
/-- **Patching with a partition of unity.** -/
theorem exists_isInvertible_of_partition (d N : ℕ) (C κ M : ℝ) :
    ∃ ε M' : ℝ, 0 < ε ∧ ∀ (P : ∀ k, BorderedOperator d (V k) (S k))
      (R : BorderedOperator d (Σ k, V k) (Σ k, S k)) (O : ι → Set ℂ) (β β' : ι → ℂ → ℝ),
      (∀ k, (P k).IsAdmissible N C) → R.IsAdmissible N C → (∀ k, (P k).IsInvertible M) →
      (∀ k, IsOpen (O k)) → (∀ k, (P k).IsNear R (O k) κ ε) →
      (∀ k, IsCut R.marks (P k).marks (O k) ε (β k)) →
      (∀ k, IsCut (P k).marks R.marks (O k) ε (β' k)) →
      (∀ k z, β k z ≠ 0 → β' k z = 1) → (∀ z ∈ upperHalf, ∑ k, β k z = 1) →
      (∀ k l, l ≠ k → ∀ j, ∀ z ∈ O l ∩ upperHalf, (P k).vector j z = 0) →
      (∀ k l, l ≠ k → ∀ i, ∀ z ∈ ((P k).form i).support, z ∉ O l) →
      (∀ k j, eLpNorm (fun z => scale R.marks z • (R.vector ⟨k, j⟩ z - (P k).vector j z)) 4
        (area R.marks R.weight) ≤ ENNReal.ofReal ε) →
      (∀ k i, R.form ⟨k, i⟩ = (P k).form i) → R.IsInvertible M' := by
  rcases lt_or_ge C 0 with hC | hC
  · exact ⟨1, 0, one_pos, fun P R O β β' _ hR => (hC.not_ge hR.nonneg).elim⟩
  obtain ⟨c', hc', htest⟩ := exists_norm_test_le d N C
  obtain ⟨κ', hκ', hκκ'⟩ : ∃ κ', 1 ≤ κ' ∧ κ ≤ κ' := ⟨max 1 κ, le_max_left _ _, le_max_right _ _⟩
  set c := 162 * κ' ^ 4
  set K := κ' ^ 3 * (6 + 2 * C) * (1 + 4 * κ') + (κ' ^ 3 * (4 * κ') * (C + 1) + c + 1) +
    C * c' * (4 * κ')
  set A := Fintype.card ι * c * |M| *
    ((Fintype.card ι + 2) * ((∑ k, (Fintype.card (V k) : ℝ) + 1) * K))
  have hA : 0 ≤ A := by positivity
  obtain ⟨ε, hε, hεκ, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * κ' * ε ≤ 1 / 2 ∧ A * ε ≤ 1 / 2 := by
    refine ⟨1 / (8 * κ' + 2 * A), by positivity, ?_, ?_⟩ <;>
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
  refine ⟨ε, 2 * Fintype.card ι * c * c * |M|, hε, ?_⟩
  intro P R O β β' hP hR hPM hO hPR hβ hβ' hββ' hsum hPv hPf hRv hRf
  have hone (k z) (hz : z ∈ upperHalf) (h : ∀ l, l ≠ k → z ∉ O l) : β k z = 1 := by
    rw [← hsum z hz]
    exact (Fintype.sum_eq_single k fun l hl => image_eq_zero_of_notMem_tsupport fun h' =>
      h l hl ((hβ l).tsupport_subset h')).symm
  have hvec (k j z) (hz : z ∈ upperHalf) (hv : (P k).vector j z ≠ 0) : β k z = 1 :=
    hone k z hz fun l hl h => hv (hPv k l hl j z ⟨h, hz⟩)
  have hform (k i z) (hz : z ∈ ((P k).form i).support) : β k z = 1 ∧ ∀ l, l ≠ k → β' l z = 0 :=
    ⟨hone k z ((hP k).form_mem i z hz).1 fun l hl => hPf k l hl i z hz, fun l hl =>
      image_eq_zero_of_notMem_tsupport fun h' => hPf k l hl i z hz ((hβ' l).tsupport_subset h')⟩
  have hne (k) : (P k).IsComparable R (O k) κ' ∧ ∃ G, (P k).IsGauge R (O k) ε G :=
    ⟨(isNear_iff.1 (hPR k)).1.mono (hP k) hR hκκ', (isNear_iff.1 (hPR k)).2⟩
  choose hcomp G hG using hne
  have hε1 : ε ≤ 1 / 2 := by nlinarith
  have hG' (k) := (hG k).inverse (hcomp k) hκ' hε1 (hP k).isMarking hR.isMarking (hO k)
  have hKε : 0 ≤ K * ε := by positivity
  have hle₁ : κ' ^ 3 * (6 + 2 * C) * (ε + 4 * κ' * ε) ≤ K * ε := by
    have : 0 ≤ ((κ' ^ 3 * (4 * κ') * (C + 1) + c + 1) + C * c' * (4 * κ')) * ε := by positivity
    linarith
  have hle₂ : κ' ^ 3 * (6 + 2 * C) * (ε + ε) ≤ K * ε := hle₁.trans' (by gcongr; nlinarith)
  have ins (k) := ((hG k).nonempty_insertion (hcomp k) hκ' hε.le (by linarith) hC (hP k) hR (hO k)
    hε.le (by linarith) (hβ' k) hle₂).some
  have res (k) := ((hG' k).nonempty_insertion (hcomp k).symm hκ' (by positivity) (by linarith) hC hR
    (hP k) (hO k) hε.le (by linarith) (hβ k) hle₁).some
  have hid : ∀ z ∈ upperHalf, z ∉ R.marks → (∀ k, z ∉ (P k).marks) →
      ∑ k, (smulField (β' k) (G k) z).comp
        (smulField (β k) (fun z => Ring.inverse (G k z)) z) = .id ℝ _ := fun z hz _ hzP => by
    have h (k) : (smulField (β' k) (G k) z).comp
        (smulField (β k) (fun z => Ring.inverse (G k z)) z) = β k z • .id ℝ _ := by
      by_cases h0 : β k z = 0
      · exact ContinuousLinearMap.ext fun x => by simp [smulField, h0]
      · have hzO := (hβ k).tsupport_subset (subset_tsupport (β k) h0)
        rw [smulField, smulField, hββ' k z h0, one_smul, ContinuousLinearMap.comp_smul,
          (hG k).comp_inverse hε1 ⟨⟨hzO, hz⟩, hzP k⟩]
    simp only [h, ← Finset.sum_smul, hsum z hz, one_smul]
  choose s l hsl using fun k => (hP k).exists_isBorder
  obtain ⟨s', l', h'⟩ := hR.exists_isBorder
  choose W hW hsW using fun k j => exists_vector (hP k) hR hε.le h' (hRv k j)
  have hsC (k j) := (hsl k).norm_le (hP k) j
  have hWC (k j) : ‖W k j‖ ≤ C + 1 := by
    have h₁ := norm_le_norm_add_norm_sub' (W k j) (s' ⟨k, j⟩)
    rw [norm_sub_rev] at h₁
    linarith [hsW k j, h'.norm_le hR ⟨k, j⟩]
  have hres (k k' j) : ‖(res k').onValues (s' ⟨k, j⟩ - W k j)‖ ≤ c * ε :=
    ContinuousLinearMap.le_of_opNorm_le_of_le _ (res k').norm_onValues_le (hsW k j)
  have hβ0 (k k') (hk : k ≠ k') (z) (hz : z ∈ upperHalf) (h : β k z = 1) : β k' z = 0 := by
    have h₁ := Finset.add_le_sum (fun i _ => ((hβ i).mem_Icc z).1) (Finset.mem_univ k)
      (Finset.mem_univ k') hk
    rw [hsum z hz, h] at h₁
    exact le_antisymm (by linarith) ((hβ k').mem_Icc z).1
  have hK₁ : 0 ≤ κ' ^ 3 * (6 + 2 * C) * (1 + 4 * κ') := by positivity
  have hK₂ : κ' ^ 3 * C ≤ κ' ^ 3 * (4 * κ') * (C + 1) := by
    rw [mul_assoc]
    gcongr
    nlinarith
  have hK₃ : C * c' ≤ C * c' * (4 * κ') := le_mul_of_one_le_right (by positivity) (by linarith)
  have hK₄ : 0 ≤ κ' ^ 3 * C := by positivity
  have hK₅ : 0 ≤ C * c' := by positivity
  have hc : 0 ≤ c := by positivity
  have hmP (k) := (hP k).isMarking
  have hwP (k) := (hP k).isWeight
  refine isInvertible_of_insertions ins res hsl h'
    (by nlinarith [pow_le_pow_left₀ zero_le_one hκ' 4]) (abs_nonneg M) hKε (fun k => ?_)
    (Insertion.sum_onSections ins res hmP hR.isMarking hR.isWeight hid)
    (Insertion.sum_onValues ins res hmP hR.isMarking hR.isWeight hid)
    (fun k j => ?_) (fun k j => ?_) (fun k k' j hk => ?_) (fun k i ξ => ?_) (fun k k' i ξ hk => ?_)
    (fun k i ξ => ?_) ?_
  · obtain ⟨e, he, h⟩ := hPM k
    exact ⟨e, he.trans (le_abs_self M), h⟩
  · have h₁ := (hG k).norm_onValues_sub_le (hcomp k) hκ' hε.le (hP k) hR (hβ' k) (ins k)
      ((hsl k).coeFn j) (hW k j) fun z hz hvz => hββ' k z (by simp [hvec k j z hz hvz])
    have h₂ := hsW k j
    rw [norm_sub_rev] at h₂
    calc _ ≤ κ' ^ 3 * ε * C + ε := (norm_sub_le_norm_sub_add_norm_sub _ (W k j) _).trans
          (add_le_add (h₁.trans (by gcongr; exact hsC k j)) h₂)
      _ = (κ' ^ 3 * C + 1) * ε := by ring
      _ ≤ K * ε := by gcongr; linarith
  · have h₁ := (hG' k).norm_onValues_sub_le (hcomp k).symm hκ' (by positivity) hR (hP k) (hβ k)
      (res k) (hW k j) ((hsl k).coeFn j) (hvec k j)
    have h₂ := hres k k j
    rw [map_sub] at h₂
    calc _ ≤ c * ε + κ' ^ 3 * (4 * κ' * ε) * (C + 1) :=
          (norm_sub_le_norm_sub_add_norm_sub _ ((res k).onValues (W k j)) _).trans
            (add_le_add h₂ (h₁.trans (by gcongr; exact hWC k j)))
      _ = (c + κ' ^ 3 * (4 * κ') * (C + 1)) * ε := by ring
      _ ≤ K * ε := by gcongr; linarith
  · have h₁ : (res k').onValues (W k j) = 0 := (res k').onValues_eq_zero hR.isMarking (hmP k')
      hR.isWeight (hwP k') (hW k j) fun z hz => by
        by_cases hvz : (P k).vector j z = 0
        · rw [hvz, map_zero]
        · simp [smulField, hβ0 k k' hk z hz (hvec k j z hz hvz)]
    have h₂ := hres k k' j
    rw [map_sub, h₁, sub_zero] at h₂
    exact h₂.trans (by gcongr; linarith)
  · refine ((ins k).abs_form_sub_le (hmP k) hR.isMarking (hwP k) hR.isWeight hε.le hc'
      (htest _ _ (hmP k) (hP k).card_le (hwP k) _) (fun v hv ξ hξ => (hsl k).apply v hv ξ hξ i)
      (fun v hv ξ hξ => (h'.apply v hv ξ hξ ⟨k, i⟩).trans (by rw [hRf])) ((hP k).sum_form_le i)
      (fun z hz => ?_) ξ).trans ?_
    · have hz' := (hP k).form_mem i z hz
      exact ⟨hz', ((hG k).norm_smulField_sub_le (hβ' k) hz'
        (hββ' k z (by simp [(hform k i z hz).1]))).2⟩
    · gcongr
      linarith
  · exact (ins k).form_eq_zero (hmP k) hR.isMarking (hwP k) hR.isWeight
      (fun v hv ξ hξ => (h'.apply v hv ξ hξ ⟨k', i⟩).trans (by rw [hRf]))
      (fun z hz => by simp [smulField, (hform k' i z hz).2 k hk]) ξ
  · refine ((res k).abs_form_sub_le (η := 4 * κ' * ε) hR.isMarking (hmP k) hR.isWeight (hwP k)
      (by positivity) hc' (htest _ _ hR.isMarking hR.card_le hR.isWeight _)
      (fun v hv ξ hξ => h'.apply v hv ξ hξ ⟨k, i⟩)
      (fun v hv ξ hξ => ((hsl k).apply v hv ξ hξ i).trans (by rw [hRf])) (hR.sum_form_le ⟨k, i⟩)
      (fun z hz => ?_) ξ).trans ?_
    · have hz' := hR.form_mem _ z hz
      exact ⟨hz', ((hG' k).norm_smulField_sub_le (hβ k) hz' (hform k i z (hRf k i ▸ hz)).1).2⟩
    · calc _ = C * c' * (4 * κ') * ε * ‖ξ‖ := by ring
        _ ≤ K * ε * ‖ξ‖ := by gcongr; linarith
  · calc _ = A * ε := by ring
      _ ≤ 1 / 2 := hεA

end Insertions

end ScaledHalfPlane.BorderedOperator

end
