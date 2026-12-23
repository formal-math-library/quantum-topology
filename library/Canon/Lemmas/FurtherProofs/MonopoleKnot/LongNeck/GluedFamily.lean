/-
Families of monopole equations on a four-manifold with a long neck, glued from families on its
halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedNeck

/-!
# Glued families

Let the halves of a four-manifold with a long neck have families of monopole equations, which only
change off the joined ends.  They are parts of one family, whose parameters are the pairs of theirs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.injective_endTerm`: different ends have different
  perturbations.
* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_isOver`: the glued family.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {s : L → ℝ} {r : ℝ} {j : OpenPartialHomeomorph L M} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

namespace SpincBundle

section Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- Different ends have different perturbations. -/
theorem Ends.injective_endTerm (W : S.Ends N ε) : Injective W.endTerm := fun k k' h => by
  by_contra hk
  obtain ⟨x, hx⟩ := W.nonempty_support_endTerm k
  exact disjoint_left.1 (W.isEndSystem.disjoint hk) (mem_of_mem_support_endTerm hx).1
    (mem_of_mem_support_endTerm (h ▸ hx)).1

/-- Each end has one perturbation. -/
private theorem eq_of_neckTerm_eq {P : S.Family Λ} (h : P.IsOver W) {m m' : P.Index} {k : κ}
    (hm : P.neckTerm m = W.endTerm k) (hm' : P.neckTerm m' = W.endTerm k) : m = m' := by
  by_contra h1
  have h2 := h.disjoint h1
  rw [onFun, hm, hm', disjoint_self] at h2
  exact (W.nonempty_support_endTerm k).ne_empty h2

end Ends

namespace Family

section Terms

variable {A : Type*} {P' : S'.Family Λ'} {f : A → Λ'} {ι : Type} {Q : ι → S.NeckTerm}
  {c : ι → A → ℝ} {i : P'.Index → ι}

/-- On the half `j` the perturbations `Q n` with the coefficients `c n` are those of `P'`. -/
private structure HasTerms (P' : S'.Family Λ') (j : OpenPartialHomeomorph L M) (s : L → ℝ) (r : ℝ)
    (f : A → Λ') (Q : ι → S.NeckTerm) (c : ι → A → ℝ) (i : P'.Index → ι) : Prop where
  injective : Injective i
  isHalf (m : P'.Index) : (Q (i m)).IsHalf (P'.neckTerm m) j s r
  coefficient_eq (m : P'.Index) (l : A) : c (i m) l = P'.coefficient m (f l)
  notMem {n : ι} {x : L} : n ∉ range i → s x < 2 * r → j x ∉ (Q n).support

namespace HasTerms

variable (h : P'.HasTerms j s r f Q c i)
include h

private theorem exists_mem_support {n : ι} {x : L} (hx : s x < 2 * r) (hn : j x ∈ (Q n).support) :
    ∃ m, i m = n ∧ x ∈ (P'.neckTerm m).support := by
  by_cases hi : n ∈ range i
  · obtain ⟨m, rfl⟩ := hi
    exact ⟨m, rfl, (h.isHalf m).mem_support hx hn⟩
  · exact absurd hn (h.notMem hi hx)

private theorem notMem_support (h' : Pairwise (onFun Disjoint fun m => (P'.neckTerm m).support))
    {n n' : ι} (hn : n ≠ n') {x : L} (hx : s x < 2 * r) (h1 : j x ∈ (Q n).support) :
    j x ∉ (Q n').support := fun h2 => by
  obtain ⟨m, rfl, hm⟩ := h.exists_mem_support hx h1
  obtain ⟨m', rfl, hm'⟩ := h.exists_mem_support hx h2
  exact disjoint_left.1 (h' (ne_of_apply_ne i hn)) hm hm'

private theorem sum_eq [Fintype ι] {u : L → PairSpace} {v : M → PairSpace} {b : ℝ} {x : L}
    (hb : b ≤ 2 * r) (hu : ∀ x, s x < b → u x = v (j x)) (hx : s x < b) (l : A) :
    ∑ n, c n l • (Q n).term (Q n).weight v (j x) =
      ∑ m, P'.coefficient m (f l) • (P'.neckTerm m).term (P'.neckTerm m).weight u x := by
  refine (Fintype.sum_of_injective i h.injective _ _ (fun n hn => ?_) fun m => ?_).symm
  · rw [(Q n).term_eq_zero _ (h.notMem hn (hx.trans_le hb)), smul_zero]
  · rw [h.coefficient_eq, (h.isHalf m).term_eq hb hu hx]

/-- Where the perturbations act, the metric is that of the neck. -/
private theorem isSeparated_of_half [TopologicalSpace A] (hf : Continuous f)
    (hj : j.source = {x | s x < 2 * r}) {G : A → T.Stretch}
    (hG : ∀ l x, s x < 2 * r → (G l).toFun (j x) = (P'.metric (f l)).toFun x) (l : A) {y : M}
    (hy : y ∈ j.target) : (∀ᶠ z in 𝓝 (l, y), (G z.1).toFun z.2 = 1) ∨
      ∀ᶠ z in 𝓝 (l, y), ∀ n, c n z.1 = 0 ∨ z.2 ∉ (Q n).support := by
  have h1 : Tendsto (fun z : A × M => (f z.1, j.symm z.2)) (𝓝 (l, y)) (𝓝 (f l, j.symm y)) :=
    (hf.continuousAt.comp continuousAt_fst).prodMk ((j.continuousAt_symm hy).comp continuousAt_snd)
  have h2 : ∀ᶠ z : A × M in 𝓝 (l, y), s (j.symm z.2) < 2 * r ∧ j (j.symm z.2) = z.2 := by
    filter_upwards [(j.open_target.eventually_mem hy).prod_inr_nhds l] with z hz
    exact ⟨hj.subset (j.map_target hz), j.right_inv hz⟩
  refine (P'.isSeparated (f l) (j.symm y)).imp (fun h3 => ?_) fun h3 => ?_
  · filter_upwards [h2, h1.eventually h3] with z h4 h5
    rw [← h4.2, hG _ _ h4.1, h5]
  · filter_upwards [h2, h1.eventually h3] with z h4 h5 n
    by_contra! h6
    obtain ⟨m, rfl, h7⟩ := h.exists_mem_support h4.1 (h4.2.symm ▸ h6.2)
    exact (h5 m).elim (fun h8 => h6.1 ((h.coefficient_eq m _).trans h8)) fun h8 => h8 h7

end HasTerms

end Terms

/-- The forms of a family, carried over by an identification. -/
private theorem contMDiffAt_read (P' : S'.Family Λ') (hm : S'.minus.IsIdentification S.minus j)
    (hj : j.source = {x | s x < 2 * r}) {f : Λ → Λ'} (hf : ContDiff ℝ ∞ f) {η : Λ → M → PairSpace}
    (hη : ∀ l x, s x < 2 * r → η l (j x) = P'.form (f l) x) {k : T.Index} (l : Λ) {y : M}
    (hy : y ∈ j.target) (hk : y ∈ T.source k) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (η z.1) z.2) (l, y) := by
  set q := T'.index (j.symm y)
  have h0 : ContMDiffAt (𝓘(ℝ, Λ).prod I) I' ∞ (fun z : Λ × M => j.symm z.2) (l, y) :=
    (hm.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hy)).comp (l, y) contMDiffAt_snd
  have h1 := ((SpincBundle.isIdentification_targets hm).contMDiffAt_transition (k := k)
    (j.map_target hy) (by rwa [j.right_inv hy]) (T'.mem_source_index _)).comp (l, y) h0
  have h2 := ((P'.contMDiffOn_form q).contMDiffAt (x := (f l, j.symm y)) (prod_mem_nhds univ_mem
    ((T'.isOpen_source q).mem_nhds (T'.mem_source_index _)))).comp (l, y)
      ((hf.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk h0)
  refine (h1.clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [(j.open_target.eventually_mem hy).prod_inr_nhds l] with z hz
  refine (congrArg (S.targets.read k (η z.1)) (j.right_inv hz).symm).trans
    ((MetricBundle.transition_read (F' := S'.targets) _ k q _).symm.trans
      (congrArg (fun p => S'.targets.transition S.targets j k q _ (S'.targets.turn q _ p)) ?_))
  exact hη _ _ (hj.subset (j.map_target hz))

end Family

end SpincBundle

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

/-- Where the perturbations of the joined ends do not act, the time is constant. -/
private theorem eq_neg_one (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) {x : L}
    (hx : ∀ k, x ∉ (W'.endTerm (.inl k)).support) : s x = -1 := by
  by_contra h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h1 => h (hs.eq_neg_one x h1))
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W'.map (.inl k)).source, W'.map (.inl k) p = x :=
    ⟨_, (W'.map (.inl k)).map_target hk, (W'.map (.inl k)).right_inv hk⟩
  refine hx k ⟨p, ⟨subset_tsupport _ (Real.smoothTransition.pos_of_pos ?_).ne', mem_univ _⟩, rfl⟩
  exact not_le.1 fun h1 => h ((hs.apply_map k p hp).trans (PropertyP.lateTime_of_nonpos h1))

/-- Off the joined ends the perturbations of a family on a half are perturbations on the whole. -/
private theorem exists_isHalf [T2Space M] (hp : S'.plus.IsIdentification S.plus j)
    (hm : S'.minus.IsIdentification S.minus j) (hj : j.source = {x | s x < 2 * r}) (hr : 0 < r)
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) {P' : S'.Family Λ}
    (h' : P'.IsOver W') {w : κ → S.NeckTerm}
    (hw : ∀ k, (∀ x ∈ (W'.endTerm (.inr k)).support, s x = -1) →
      (w k).IsHalf (W'.endTerm (.inr k)) j s r ∧
        (w k).support = j '' (W'.endTerm (.inr k)).support)
    {m : P'.Index} (h0 : ∀ k, P'.neckTerm m ≠ W'.endTerm (.inl k)) :
    ∃ Q : S.NeckTerm, (∀ k, P'.neckTerm m = W'.endTerm (.inr k) → Q = w k) ∧
      ((∀ k, Q ≠ w k) → Q.IsInner) ∧ Q.IsHalf (P'.neckTerm m) j s r ∧
        ∀ y ∈ Q.support, ∃ x, s x = -1 ∧ j x = y := by
  have h1 : ∀ x ∈ (P'.neckTerm m).support, s x = -1 := fun x hx => eq_neg_one hs fun k hk => by
    obtain ⟨m', hm', -⟩ := h'.exists_endTerm (.inl k)
    exact disjoint_left.1 (h'.disjoint (i := m) (j := m') fun h => h0 k (h ▸ hm')) hx
      (hm'.symm ▸ hk : x ∈ (P'.neckTerm m').support)
  have h2 {Q : S.NeckTerm} (h : Q.support = j '' (P'.neckTerm m).support) :
      ∀ y ∈ Q.support, ∃ x, s x = -1 ∧ j x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h.subset hy
    exact ⟨x, h1 x hx, rfl⟩
  by_cases hk : ∃ k, P'.neckTerm m = W'.endTerm (.inr k)
  · obtain ⟨k, hk⟩ := hk
    rw [hk] at h1 h2 ⊢
    exact ⟨w k, fun k' hk' => congrArg w (Sum.inr.inj (W'.injective_endTerm hk')),
      fun h => absurd rfl (h k), (hw k h1).1, h2 (hw k h1).2⟩
  · obtain ⟨Q, h3, h4, h5⟩ :=
      (h'.isInner m (Sum.rec h0 (not_exists.1 hk))).exists_isHalf hp hm hj hr h1
    exact ⟨Q, fun k hk' => absurd ⟨k, hk'⟩ hk, fun _ => h3, h4, h2 h5⟩

/-- **Families of equations glue** if they only change before the neck.  On a half only its own
perturbations of slices act. -/
theorem IsNeckOf.exists_isOver [T2Space M] (hX : IsNeckOf X S W' W'') (hW : HasOuterEnds X W' W'' W)
    {P' : S'.Family Λ} {P'' : S''.Family Λ'} (h' : P'.IsOver W') (h'' : P''.IsOver W'') {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hc' : ∀ x ∈ P'.core, s x < 0) (hc'' : ∀ x ∈ P''.core, s' x < 0) :
    ∃ P : S.Family (Λ × Λ'), P.IsOver W ∧ P.IsHalf P' X.left s r R₀ Prod.fst ∧
      P.IsHalf P'' X.right s' r R₀ Prod.snd ∧ ∀ m x, s x < 2 * r →
        X.left x ∈ (P.neckTerm m).support → ∃ m', x ∈ (P'.neckTerm m').support := by
  classical
  have hr : 0 < 2 * r := mul_pos two_pos X.pos
  have hj := X.isNeckHalf_left.source_eq
  have hj' := X.isNeckHalf_right.source_eq
  -- each point lies on one of the halves
  have hy (y : M) : (∃ x, s x < 2 * r ∧ X.left x = y) ∨ ∃ x, s' x < 2 * r ∧ X.right x = y := by
    rcases lt_or_ge (X.time y) r with h | h
    · have h1 := (X.isNeckHalf_left.apply_symm h).1
      exact .inl ⟨_, hj.subset (X.left.map_target h1), X.left.right_inv h1⟩
    · have h1 := (X.isNeckHalf_right.apply_symm (y := y) (by linarith)).1
      exact .inr ⟨_, hj'.subset (X.right.map_target h1), X.right.right_inv h1⟩
  -- the perturbations: those of joined ends have an index on the left half
  choose e₁ he₁ _ using fun k => h'.exists_endTerm (.inl k)
  choose e₂ he₂ _ using fun k => h''.exists_endTerm (.inl k)
  have hi₁ : Injective e₁ := fun k k' h =>
    Sum.inl.inj (W'.injective_endTerm ((he₁ k).symm.trans (h ▸ he₁ k')))
  have hi₂ : Injective e₂ := fun k k' h =>
    Sum.inl.inj (W''.injective_endTerm ((he₂ k).symm.trans (h ▸ he₂ k')))
  let J := ((range e₂)ᶜ : Set P''.Index)
  let e : K ⊕ J ≃ P''.Index :=
    ((Equiv.ofInjective e₂ hi₂).sumCongr (.refl J)).trans (Equiv.Set.sumCompl (range e₂))
  have hQ' (m : P'.Index) : ∃ Q : S.NeckTerm,
      (∀ k, P'.neckTerm m = W'.endTerm (.inr k) → Q = W.endTerm (.inl k)) ∧
      ((∀ k, Q ≠ W.endTerm (.inl k)) → Q.IsInner) ∧ Q.IsHalf (P'.neckTerm m) X.left s r ∧
      (∀ k, e₁ k = m → Q.IsHalf (W''.endTerm (.inl k)) X.right s' r) ∧
      (m ∉ range e₁ → ∀ y ∈ Q.support, ∃ x, s x = -1 ∧ X.left x = y) := by
    by_cases hm : m ∈ range e₁
    · obtain ⟨k, rfl⟩ := hm
      obtain ⟨Q, h1, h2, h3⟩ := hX.exists_neckTerm k
      exact ⟨Q, fun k' hk' => absurd (W'.injective_endTerm ((he₁ k).symm.trans hk'))
        Sum.inl_ne_inr, fun _ => h1, (he₁ k).symm ▸ h2, fun k' hk' => hi₁ hk' ▸ h3,
          fun h => absurd ⟨k, rfl⟩ h⟩
    · obtain ⟨Q, h1, h2, h3, h4⟩ := exists_isHalf hX.isIdentification_plus_left
        hX.isIdentification_minus_left hj X.pos hX.isEndTime_left h'
        (w := fun k => W.endTerm (.inl k)) (fun k => SpincBundle.NeckTerm.isHalf_of_eq
          (Q := W.endTerm (.inl k)) (Q' := W'.endTerm (.inr k)) rfl rfl hj X.pos fun t ht y =>
            hW.apply_left k (t, y) ((W.mem_source_map (.inl k) _).2
              ((W'.endTerm (.inr k)).tsupport_weight_subset ht)))
        (m := m) fun k hk => hm ⟨k, SpincBundle.eq_of_neckTerm_eq h' (he₁ k) hk⟩
      exact ⟨Q, h1, h2, h3, fun k hk => absurd ⟨k, hk⟩ hm, fun _ => h4⟩
  have hQ'' (m : J) : ∃ Q : S.NeckTerm,
      (∀ k, P''.neckTerm m = W''.endTerm (.inr k) → Q = W.endTerm (.inr k)) ∧
      ((∀ k, Q ≠ W.endTerm (.inr k)) → Q.IsInner) ∧ Q.IsHalf (P''.neckTerm m) X.right s' r ∧
      ∀ y ∈ Q.support, ∃ x, s' x = -1 ∧ X.right x = y :=
    exists_isHalf hX.isIdentification_plus_right hX.isIdentification_minus_right hj' X.pos
      hX.isEndTime_right h'' (fun k => SpincBundle.NeckTerm.isHalf_of_eq
        (Q := W.endTerm (.inr k)) (Q' := W''.endTerm (.inr k)) rfl rfl hj' X.pos fun t ht y =>
          hW.apply_right k (t, y) ((W.mem_source_map (.inr k) _).2
            ((W''.endTerm (.inr k)).tsupport_weight_subset ht)))
      fun k hk => m.2 ⟨k, SpincBundle.eq_of_neckTerm_eq h'' (he₂ k) hk⟩
  choose Q' hQe' hQi' hQ' hQr' hQs' using hQ'
  choose Q'' hQe'' hQi'' hQ'' hQs'' using hQ''
  let Q : P'.Index ⊕ J → S.NeckTerm := Sum.elim Q' Q''
  let c : P'.Index ⊕ J → Λ × Λ' → ℝ :=
    Sum.elim (fun m l => P'.coefficient m l.1) fun m l => P''.coefficient m l.2
  have hL : P'.HasTerms X.left s r Prod.fst Q c Sum.inl := by
    refine ⟨Sum.inl_injective, hQ', fun _ _ => rfl, fun {n x} hn hx h => ?_⟩
    rcases n with m | m
    · exact hn ⟨m, rfl⟩
    · obtain ⟨x', hx', h1⟩ := hQs'' m _ h
      have h2 : X.right x' ∈ X.left.target := h1 ▸ X.left.map_source (hj ▸ hx)
      linarith [(X.swap.mem_source_trans_iff.1
        ⟨hj'.symm.subset (hx'.trans_lt (by linarith)), h2⟩).1]
  have hR : P''.HasTerms X.right s' r Prod.snd Q c (Sum.map e₁ id ∘ e.symm) := by
    refine ⟨(hi₁.sumMap injective_id).comp e.symm.injective, e.surjective.forall.2 fun m => ?_,
      e.surjective.forall.2 fun m l => ?_, fun {n x} hn hx h => ?_⟩
    · rw [comp_apply, e.symm_apply_apply]
      rcases m with k | m
      exacts [(he₂ k).symm ▸ hQr' (e₁ k) k rfl, hQ'' m]
    · rw [comp_apply, e.symm_apply_apply]
      rcases m with k | m
      · exact (congrFun (h'.coefficient_eq_one (he₁ k)) l.1).trans
          (congrFun (h''.coefficient_eq_one (he₂ k)) l.2).symm
      · rfl
    · rcases n with m | m
      · obtain ⟨x', hx', h1⟩ := hQs' m (fun ⟨k, hk⟩ => hn ⟨e (.inl k), by simp [hk]⟩) _ h
        have h2 : X.left x' ∈ X.right.target := h1 ▸ X.right.map_source (hj' ▸ hx)
        linarith [(X.mem_source_trans_iff.1
          ⟨hj.symm.subset (hx'.trans_lt (by linarith)), h2⟩).1]
      · exact hn ⟨e (.inr m), by simp⟩
  -- the metrics and the forms
  obtain ⟨G, hG, hG1⟩ := X.exists_isSmoothFamily P'.isSmoothFamily_metric P''.isSmoothFamily_metric
    (fun l x hx => P'.metric_eq_one l fun h => (hc' x h).not_ge hx)
    fun l x hx => P''.metric_eq_one l fun h => (hc'' x h).not_ge hx
  have hG' (l) (x : L) (hx : s x < 2 * r) : (G l).toFun (X.left x) = (P'.metric l.1).toFun x := by
    rw [(hG1 l _).1 (by linarith [X.isNeckHalf_left.apply_eq x hx]), X.left.left_inv (hj ▸ hx)]
  have hG'' (l) (x : R) (hx : s' x < 2 * r) :
      (G l).toFun (X.right x) = (P''.metric l.2).toFun x := by
    have h1 := X.isNeckHalf_right.apply_eq x hx
    rw [(hG1 l _).2 (by linarith), X.right.left_inv (hj' ▸ hx)]
  let η (l : Λ × Λ') (y : M) : PairSpace :=
    if X.time y < r then P'.form l.1 (X.left.symm y) else P''.form l.2 (X.right.symm y)
  have hη' (l) (x : L) (hx : s x < 2 * r) : η l (X.left x) = P'.form l.1 x :=
    (if_pos (by linarith [X.isNeckHalf_left.apply_eq x hx])).trans
      (congrArg (P'.form l.1) (X.left.left_inv (hj ▸ hx)))
  have hη'' (l) (x : R) (hx : s' x < 2 * r) : η l (X.right x) = P''.form l.2 x := by
    have h1 := X.isNeckHalf_right.apply_eq x hx
    by_cases h2 : X.time (X.right x) < r
    · refine (if_pos h2).trans ((P'.form_eq_zero _ fun h => (hc' _ h).not_ge ?_).trans
        (P''.form_eq_zero _ fun h => (hc'' x h).not_ge (by linarith)).symm)
      rw [(X.isNeckHalf_left.apply_symm h2).2]
      linarith
    · exact (if_neg h2).trans (congrArg (P''.form l.2) (X.right.left_inv (hj' ▸ hx)))
  let P : S.Family (Λ × Λ') :=
    { metric := G
      isSmoothFamily_metric := hG
      core := X.left '' P'.core ∪ X.right '' P''.core
      isCompact_core := (P'.isCompact_core.image_of_continuousOn (X.left.continuousOn.mono
        fun x hx => hj ▸ (hc' x hx).trans hr)).union (P''.isCompact_core.image_of_continuousOn
          (X.right.continuousOn.mono fun x hx => hj' ▸ (hc'' x hx).trans hr))
      metric_eq_one := fun l y h => by
        rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact (hG' l x hx).trans (P'.metric_eq_one _ fun h1 => h (.inl ⟨x, h1, rfl⟩))
        · exact (hG'' l x hx).trans (P''.metric_eq_one _ fun h1 => h (.inr ⟨x, h1, rfl⟩))
      form := η
      contMDiffOn_form := fun k z hz => ContMDiffAt.contMDiffWithinAt <| by
        rcases hy z.2 with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
        · exact P'.contMDiffAt_read hX.isIdentification_minus_left hj contDiff_fst hη' z.1
            (h ▸ X.left.map_source (hj ▸ hx)) hz.2
        · exact P''.contMDiffAt_read hX.isIdentification_minus_right hj' contDiff_snd hη'' z.1
            (h ▸ X.right.map_source (hj' ▸ hx)) hz.2
      isForm := fun l y => by
        rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        exacts [hη' l x hx ▸ P'.isForm l.1 x, hη'' l x hx ▸ P''.isForm l.2 x]
      form_eq_zero := fun l y h => by
        rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact (hη' l x hx).trans (P'.form_eq_zero _ fun h1 => h (.inl ⟨x, h1, rfl⟩))
        · exact (hη'' l x hx).trans (P''.form_eq_zero _ fun h1 => h (.inr ⟨x, h1, rfl⟩))
      Index := P'.Index ⊕ J
      neckTerm := Q
      coefficient := c
      contDiff_coefficient := Sum.rec (fun m => (P'.contDiff_coefficient m).comp contDiff_fst)
        fun m => (P''.contDiff_coefficient m).comp contDiff_snd
      support_subset := by
        refine Sum.rec (fun m => ?_) fun m => ?_
        · by_cases hm : m ∈ range e₁
          · obtain ⟨k, rfl⟩ := hm
            have h1 := h'.coefficient_eq_one (he₁ k)
            exact .inr fun l l' => (congrFun h1 l.1).trans (congrFun h1 l'.1).symm
          · refine (P'.support_subset m).imp (fun h y hy => ?_) fun h l l' => h l.1 l'.1
            obtain ⟨x, hx, rfl⟩ := hQs' m hm y hy
            exact .inl ⟨x, h ((hQ' m).mem_support (by linarith) hy), rfl⟩
        · refine (P''.support_subset m).imp (fun h y hy => ?_) fun h l l' => h l.2 l'.2
          obtain ⟨x, hx, rfl⟩ := hQs'' m y hy
          exact .inr ⟨x, h ((hQ'' m).mem_support (by linarith) hy), rfl⟩
      isSeparated := fun l y => by
        rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact hL.isSeparated_of_half continuous_fst hj hG' l (X.left.map_source (hj ▸ hx))
        · exact hR.isSeparated_of_half continuous_snd hj' hG'' l (X.right.map_source (hj' ▸ hx)) }
  refine ⟨P, ⟨fun l y => ?_, fun k => ?_, Sum.rec (fun m h => hQi' m fun k => h (.inl k))
    fun m h => hQi'' m fun k => h (.inr k), fun n n' hn => disjoint_left.2 fun y h1 h2 => ?_⟩,
    ⟨hG', fun l x h => P'.metric_eq_one l fun h1 => (hc' x h1).not_ge (hR₀.trans h),
      fun l _ _ _ _ hb hu x hx => congrArg₂ (· + ·) (hη' l x (hx.trans_le hb))
        (hL.sum_eq hb hu hx l)⟩,
    ⟨hG'', fun l x h => P''.metric_eq_one l fun h1 => (hc'' x h1).not_ge (hR₀.trans h),
      fun l _ _ _ _ hb hu x hx => congrArg₂ (· + ·) (hη'' l x (hx.trans_le hb))
        (hR.sum_eq hb hu hx l)⟩,
    fun _ _ hx hm => (hL.exists_mem_support hx hm).imp fun _ h => h.2⟩
  · rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [hG' l x hx ▸ h'.posDef l.1 x, hG'' l x hx ▸ h''.posDef l.2 x]
  · rcases k with k | k
    · obtain ⟨m, hm, hm1⟩ := h'.exists_endTerm (.inr k)
      exact ⟨.inl m, hQe' m k hm, funext fun l => congrFun hm1 l.1⟩
    · obtain ⟨m, hm, hm1⟩ := h''.exists_endTerm (.inr k)
      have h1 : m ∉ range e₂ := fun ⟨k', hk'⟩ =>
        Sum.inl_ne_inr (W''.injective_endTerm ((he₂ k').symm.trans (hk' ▸ hm)))
      exact ⟨.inr ⟨m, h1⟩, hQe'' ⟨m, h1⟩ k hm, funext fun l => congrFun hm1 l.2⟩
  · rcases hy y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [hL.notMem_support h'.disjoint hn hx h1 h2, hR.notMem_support h''.disjoint hn hx h1 h2]

end FurtherProofs.MonopoleKnot
