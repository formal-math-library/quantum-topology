/-
Monopole equations on composites with longer and longer necks, and between joined ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LongComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.ReorderedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedFamilies

/-!
# Bordisms with longer and longer necks

Let a bordism be composed of two parts, with metrics and perturbations on them.  Then there are
metrics and perturbations on the bordism which are those of the parts, with longer and longer necks.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isStretching`: composites.
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isStretching`: joined ends.
-/

open scoped ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ K : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- **The time on some of the ends.** -/
private theorem IsEndSystem.isEndTime_lateTimeOn (h : IsEndSystem τ Φ) (f : K → κ) :
    IsEndTime (fun k => Φ (f k)) (lateTimeOn τ Φ (range f)) where
  toIsNeckTime := h.isNeckTime_lateTimeOn _
  apply_map k _ hp := h.lateTimeOn_map (mem_range_self k) hp
  eq_neg_one x hx := by
    rw [lateTimeOn, indicator_of_notMem, zero_sub]
    simpa using hx

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

namespace Bordism

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {N'' : ∀ i, (Y'' i).FloerData}

section Composite

variable {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **Composites with longer and longer necks**, which are the same for all spin-c structures. -/
theorem IsComposite.exists_isStretching (h : X.IsComposite L R j j') :
    ∃ (s : L.Space → ℝ) (s' : R.Space → ℝ) (X₁ : ℕ → Bordism Y Y'')
      (i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space)
      (Z₀ : ∀ n : ℕ, LongNeck L.frame s R.frame s' (X₁ n).frame (n + 1)),
      ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
        {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {S : X.Structure N N''},
        S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' → ∀ {P₁ : M₁.bundle.Family Unit}
          {P₂ : M₂.bundle.Family Unit}, P₁.IsOver M₁.ends → P₂.IsOver M₂.ends →
          (∀ x ∈ P₁.core, M₁.ends.time x < 3) → (∀ x ∈ P₂.core, M₂.ends.time x < 3) →
        (∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)) ∧ ∃ (M : ∀ n, (X₁ n).Model N N'')
          (Z : ∀ n : ℕ, LongNeck M₁.frame s M₂.frame s' (M n).frame (n + 1))
          (P : ∀ n, (M n).bundle.Family (Unit × Unit)),
          (∀ n, (Z n).left = (Z₀ n).left ∧ (Z n).right = (Z₀ n).right) ∧
          (∀ n, (M n).bundle.AgreesAlong S.bundle (i n)) ∧ (∀ n, (P n).IsOver (M n).ends) ∧
            IsStretching atTop Z M₁.ends.swap M₂.ends (fun n => (M n).ends) P P₁ P₂
              (fun _ _ _ => ((), ())) (fun _ _ => ()) fun _ _ => () := by
  have hs := (L.later zero_le_one).isEndSystem.isEndTime_lateTimeOn
    (Sum.inr : Fin m → Fin l ⊕ Fin m)
  have hs' := (R.later zero_le_one).isEndSystem.isEndTime_lateTimeOn
    (Sum.inl : Fin m → Fin m ⊕ Fin n)
  choose X₁ i Z₀ _ _ H using fun n : ℕ => h.exists_isNeckOf hs hs' (r := n + 1) (by positivity)
  refine ⟨_, _, X₁, i, Z₀, ?_⟩
  intro N N' N'' M₁ M₂ S hS P₁ P₂ h₁ h₂ hc₁ hc₂
  choose hi M Z h2 h3 h4 h5 h6 using fun n => H n hS
  have hf : ∀ k, M₁.ends.swap.toEnd k = M₁.ends.toEnd k.swap := by rintro (k | k) <;> rfl
  have h₁' := h₁.reorder (Equiv.sumComm _ _).bijective hf
  have hP₁ := h₁'.hasRegularEnds (Sum.rec (fun k => (N' k).isRegular) fun k => (N k).isRegular)
    (SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl))
    (fun t U => M₁.exists_lt_time t)
      (M₁.bundle.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  have hP₂ := h₂.hasRegularEnds (Sum.rec (fun k => (N' k).isRegular) fun k => (N'' k).isRegular)
    (SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl))
    (fun t U => M₂.exists_lt_time t)
      (M₂.bundle.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  obtain ⟨P, hP, -, h7⟩ := MonopoleKnot.exists_isStretching h5 h6 h₁' h₂ hc₁ hc₂
    (.inr fun _ => rfl) (fun n _ => SpincBundle.Family.keepsAllowed_of_eq_univ
      (Sum.rec (fun _ => rfl) fun _ => rfl)) hP₁ hP₂ fun n t U => (M n).exists_lt_time t
  exact ⟨hi, M, Z, P, fun n => ⟨h2 n, h3 n⟩, h4, hP, h7⟩

end Composite

section Closure

theorem bijective_closureEnd : Function.Bijective (closureEnd (l := l) (m := m)) := by
  refine ⟨?_, ?_⟩
  · rintro ((_ | _) | i | i) ((_ | _) | k | k) <;>
      simp [closureEnd, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro (i | i)
    · exact Fin.cases ⟨.inl false, rfl⟩ (fun i => ⟨.inr (.inl i), rfl⟩) i
    · exact Fin.cases ⟨.inl true, rfl⟩ (fun i => ⟨.inr (.inr i), rfl⟩) i

variable {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j : OpenPartialHomeomorph L.Space X.Space}
  {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **Longer and longer necks between joined ends**, which are the same for all spin-c
structures. -/
theorem IsClosure.exists_isStretching (h : X.IsClosure L R j j') :
    ∃ (s : L.Space → ℝ) (s' : R.Space → ℝ) (X₁ : ℕ → Bordism Y Y')
      (i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space)
      (Z₀ : ∀ n : ℕ, LongNeck L.frame s R.frame s' (X₁ n).frame (n + 1)),
      ∀ {D D' : K.FloerData} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
        {M₁ : L.Model (consData D N) (consData D' N')} {M₂ : R.Model (fun _ => D') fun _ => D}
        {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
          (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
          (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
        {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
          (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)} {S : X.Structure N N'},
        (∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) → W'.time = M₁.ends.time →
        (∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) →
        W''.time = M₂.ends.time → S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' →
        ∀ {P₁ : M₁.bundle.Family Unit} {P₂ : M₂.bundle.Family Unit}, P₁.IsOver M₁.ends →
          P₂.IsOver M₂.ends → (∀ x ∈ P₁.core, M₁.ends.time x < 3) →
          (∀ x ∈ P₂.core, M₂.ends.time x < 3) →
        (∀ n, (X₁ n).IsInnerDiffeomorphism X (i n)) ∧ ∃ (M : ∀ n, (X₁ n).Model N N')
          (Z : ∀ n : ℕ, LongNeck M₁.frame s M₂.frame s' (M n).frame (n + 1))
          (W : ∀ n, (M n).bundle.Ends (Sum.elim (Sum.elim (fun i => (N i).toSliceDatum)
            fun i => (N' i).toSliceDatum) Empty.elim)
              (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim))
          (P : ∀ n, (M n).bundle.Family (Unit × Unit)),
          (∀ n, (Z n).left = (Z₀ n).left ∧ (Z n).right = (Z₀ n).right) ∧
          (∀ n, (M n).bundle.AgreesAlong S.bundle (i n)) ∧
          (∀ n k, (W n).toEnd (.inl k) = (M n).ends.toEnd k) ∧ (∀ n, (W n).time = (M n).ends.time) ∧
          (∀ n, (P n).IsOver (W n)) ∧ IsStretching atTop Z W' W'' W P P₁ P₂
            (fun _ _ _ => ((), ())) (fun _ _ => ()) fun _ _ => () := by
  obtain ⟨s, hs⟩ : ∃ s, IsEndTime (fun b => bif b then (L.later zero_le_one).outgoingEnd 0 else
      (L.later zero_le_one).incomingEnd 0) s :=
    ⟨_, (congrArg (IsEndTime · _) (funext (Bool.rec rfl rfl))).mp
      ((L.later zero_le_one).isEndSystem.isEndTime_lateTimeOn fun b =>
        bif b then .inr 0 else .inl 0)⟩
  obtain ⟨s', hs'⟩ : ∃ s', IsEndTime (fun b => bif b then (R.later zero_le_one).incomingEnd 0 else
      (R.later zero_le_one).outgoingEnd 0) s' :=
    ⟨_, (congrArg (IsEndTime · _) (funext (Bool.rec rfl rfl))).mp
      ((R.later zero_le_one).isEndSystem.isEndTime_lateTimeOn fun b =>
        bif b then .inl 0 else .inr 0)⟩
  choose X₁ i Z₀ _ _ H using fun n : ℕ => h.exists_isNeckOf hs hs' (r := n + 1) (by positivity)
  refine ⟨_, _, X₁, i, Z₀, ?_⟩
  intro D D' N N' M₁ M₂ W' W'' S hW' ht' hW'' ht'' hS P₁ P₂ h₁ h₂ hc₁ hc₂
  choose hi M Z W h2 h3 h4 h5 h6 h7 h8 using fun n => H n hW' hW'' hS
  have hb : Function.Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0) Empty.elim :
    Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide
  have h₁' := h₁.reorder bijective_closureEnd hW'
  have h₂' := h₂.reorder hb (Sum.rec hW'' fun k => k.elim)
  have hP₁ := h₁'.hasRegularEnds (by
    rintro ((_ | _) | k | k)
    exacts [D.isRegular, D'.isRegular, (N k).isRegular, (N' k).isRegular])
      (SpincBundle.Family.keepsAllowed_of_eq_univ
        (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)))
      (fun t U => ht' ▸ M₁.exists_lt_time t)
        (M₁.bundle.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  have hP₂ := h₂'.hasRegularEnds (by
    rintro ((_ | _) | ⟨⟨⟩⟩)
    exacts [D.isRegular, D'.isRegular])
      (SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun k => k.elim))
      (fun t U => ht'' ▸ M₂.exists_lt_time t)
      (M₂.bundle.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  obtain ⟨P, hP, -, h9⟩ := MonopoleKnot.exists_isStretching h5 h6 h₁' h₂'
    (fun x hx => (congrFun ht' x).trans_lt (hc₁ x hx))
    (fun x hx => (congrFun ht'' x).trans_lt (hc₂ x hx)) (.inr fun _ => rfl)
    (fun n _ => SpincBundle.Family.keepsAllowed_of_eq_univ
      (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun k => k.elim)) hP₁ hP₂
        fun n t U => h8 n ▸ (M n).exists_lt_time t
  exact ⟨hi, M, Z, W, P, fun n => ⟨h2 n, h3 n⟩, h4, h7, h8, hP, h9⟩

end Closure

end Bordism

end MonopoleKnot

end FurtherProofs
