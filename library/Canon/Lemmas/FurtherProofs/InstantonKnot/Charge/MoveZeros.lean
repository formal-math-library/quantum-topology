/-
Moving the zeros of a section.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Moving the zeros of a section

In a connected open set of a manifold of dimension at least two, the zeros of a section, if they are
finitely many, can be moved into a smaller open set by a change of the section on a compact set.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_read_eq`: a section is changed inside
  a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_forall_zero_mem`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_forall_zero_mem_of_forall`: the zeros
  are moved.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {v : M → V} {O : Set M}

/-- **A section is changed inside a gauge.** -/
theorem exists_isSmooth_read_eq (hv : F.IsSmooth v) {k : T.Index} {C : Set M} (hC : IsClosed C)
    (hCk : C ⊆ T.source k) {g : M → V} (hg : ∀ x ∈ T.source k, ContMDiffAt I 𝓘(ℝ, V) ∞ g x)
    (hgC : ∀ x ∈ T.source k, x ∉ C → g x = F.read k v x) :
    ∃ w, F.IsSmooth w ∧ (∀ x ∉ C, w x = v x) ∧ ∀ x ∈ T.source k, F.read k w x = g x := by
  classical
  let w : M → V := fun x => if x ∈ C then (F.turn k x).symm (g x) else v x
  have hwC : ∀ x ∉ C, w x = v x := fun x hx => if_neg hx
  have hwk : ∀ x ∈ T.source k, F.read k w x = g x := fun x hx => by
    by_cases h : x ∈ C
    · simp [read, w, h]
    · rw [read, hwC x h, hgC x hx h, read]
  refine ⟨w, isSmooth_of_forall fun x => ?_, hwC, hwk⟩
  by_cases hx : x ∈ T.source k
  · refine ⟨k, hx, (hg x hx).congr_of_eventuallyEq ?_⟩
    filter_upwards [(T.isOpen_source k).mem_nhds hx] with y hy using hwk y hy
  · refine ⟨_, T.mem_source_index x, (hv.isSmoothAt x).congr_of_eventuallyEq ?_⟩
    filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (hCk h)] with y hy using hwC y hy

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- **One zero is moved** past finitely many other ones. -/
theorem exists_isSmooth_zeros_eq_insert (hE : 1 < finrank ℝ E) (hO : IsOpen O)
    (hOc : IsPreconnected O) {S : Set M} (hS : S.Finite) {a b : M} (ha : a ∈ O \ S) (hb : b ∈ O \ S)
    (hv : F.IsSmooth v) (h0 : {x ∈ O | v x = 0} = insert a S) :
    ∃ (w : M → V) (L : Set M), F.IsSmooth w ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, w x = v x) ∧
      {x ∈ O | w x = 0} = insert b S := by
  have hSc : IsPreconnected (O \ S) := isPreconnected_diff_finite (I := I) (M := M) (by
    rw [← finrank_eq_rank]
    exact_mod_cast hE) hO hOc (fun x _ => BoundarylessManifold.isInteriorPoint) hS
  let P : M → M → Prop := fun a b => ∀ v, F.IsSmooth v → {x ∈ O | v x = 0} = insert a S →
    ∃ (w : M → V) (L : Set M), F.IsSmooth w ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, w x = v x) ∧
      {x ∈ O | w x = 0} = insert b S
  suffices h : P a b ∧ P b a from h.1 v hv h0
  refine hSc.induction₂ (fun a b => P a b ∧ P b a) (fun a ha => ?_) (fun a b c _ _ _ h1 h2 => ?_)
    (fun a b _ _ h => h.symm) ha hb
  · have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    set k := T.index a
    obtain ⟨C, hCa, hCk, hC⟩ := local_compact_nhds (inter_mem
      ((T.isOpen_source k).mem_nhds (T.mem_source_index a)) ((hO.sdiff hS.isClosed).mem_nhds ha))
    -- a diffeomorphism with support in the compact set moves the zeros
    have key (φ : M ≃ₘ⟮I, I⟯ M) (hφ : ∀ x ∉ C, φ x = x) (p : M) : P p (φ p) := fun v hv h0 => by
      have hφ' : ∀ x ∉ C, φ.symm x = x := fun x hx => by
        conv_lhs => rw [← hφ x hx]
        exact φ.symm_apply_apply x
      have hφC : ∀ x, φ.symm x ∈ C ↔ x ∈ C := fun x => by
        refine not_iff_not.1 ⟨fun h => ?_, fun h => by rwa [hφ' x h]⟩
        have h1 := hφ _ h
        rw [φ.apply_symm_apply] at h1
        rwa [← h1] at h
      have hφW : ∀ W : Set M, C ⊆ W → ∀ x, φ.symm x ∈ W ↔ x ∈ W := fun W hW x => by
        by_cases hx : x ∈ C
        · exact iff_of_true (hW ((hφC x).2 hx)) (hW hx)
        · rw [hφ' x hx]
      obtain ⟨w, hw, hwC, hwk⟩ := exists_isSmooth_read_eq hv hC.isClosed (fun x hx => (hCk hx).1)
        (g := fun x => F.read k v (φ.symm x)) (fun x hx => (hv.contMDiffAt
          ((hφW _ (fun x hx => (hCk hx).1) x).2 hx)).comp x φ.symm.contMDiff.contMDiffAt)
        fun x _ hx => by rw [hφ' x hx]
      refine ⟨w, C, hw, hC, fun x hx => (hCk hx).2.1, hwC, Set.ext fun x => ?_⟩
      have h1 : w x = 0 ↔ v (φ.symm x) = 0 := by
        by_cases hx : x ∈ C
        · have h2 := hwk x (hCk hx).1
          rw [read, read] at h2
          rw [← map_eq_zero_iff _ (F.turn k x).injective, h2,
            map_eq_zero_iff _ (F.turn k _).injective]
        · rw [hwC x hx, hφ' x hx]
      have h2 : φ.symm x = p ↔ x = φ p := φ.toEquiv.symm_apply_eq
      refine (and_congr (hφW O (fun x hx => (hCk hx).2.1) x).symm h1).trans ?_
      show φ.symm x ∈ {x ∈ O | v x = 0} ↔ _
      rw [h0, mem_insert_iff, mem_insert_iff, h2]
      refine or_congr_right ?_
      by_cases hx : x ∈ C
      · exact iff_of_false (hCk ((hφC x).2 hx)).2.2 (hCk hx).2.2
      · rw [hφ' x hx]
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [eventually_exists_diffeomorph_apply_eq (I := I)
      BoundarylessManifold.isInteriorPoint hCa] with b ⟨φ, h1, h2, _⟩
    refine ⟨h1 ▸ key φ h2 a, ?_⟩
    have h3 := key φ.symm (fun x hx => by
      conv_lhs => rw [← h2 x hx]
      exact φ.symm_apply_apply x) b
    rwa [← h1, φ.symm_apply_apply, h1] at h3
  · have htrans : ∀ a b c, P a b → P b c → P a c := fun a b c h1 h2 v hv h0 => by
      obtain ⟨w, L, hw, hL, hLO, hwL, hw0⟩ := h1 v hv h0
      obtain ⟨w', L', hw', hL', hLO', hwL', hw0'⟩ := h2 w hw hw0
      exact ⟨w', L ∪ L', hw', hL.union hL', union_subset hLO hLO', fun x hx =>
        (hwL' x fun h => hx (.inr h)).trans (hwL x fun h => hx (.inl h)), hw0'⟩
    exact ⟨htrans a b c h1.1 h2.1, htrans c b a h2.2 h1.2⟩

/-- **The zeros of a section are moved into an open set** which meets all parts of `O`. -/
theorem exists_isSmooth_forall_zero_mem_of_forall (hE : 1 < finrank ℝ E) {W : Set M} (hW : IsOpen W)
    (hO : ∀ x ∈ O, ∃ U ⊆ O, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ (U ∩ W).Nonempty)
    (hv : F.IsSmooth v) (h0 : {x ∈ O | v x = 0}.Finite) :
    ∃ (w : M → V) (L : Set M), F.IsSmooth w ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, w x = v x) ∧
      ∀ x ∈ O, w x = 0 → x ∈ W := by
  induction hm : ({x ∈ O | v x = 0} \ W).ncard using Nat.strong_induction_on generalizing v with
  | _ m ih =>
  by_cases hall : ∀ x ∈ O, v x = 0 → x ∈ W
  · exact ⟨v, ∅, hv, isCompact_empty, empty_subset O, fun _ _ => rfl, hall⟩
  push Not at hall
  obtain ⟨a, haO, ha, haW⟩ := hall
  obtain ⟨U, hUO, hU, hUc, haU, hUW⟩ := hO a haO
  have hinf : (U ∩ W).Infinite := fun hfin => haW (hUc.subset_isClopen
    ⟨hfin.isClosed, hU.inter hW⟩ (hUW.mono fun x hx => ⟨hx.1, hx⟩) haU).2
  obtain ⟨b, hbW, hb⟩ := hinf.exists_notMem_finite h0
  have hU0 : {x ∈ U | v x = 0} ⊆ {x ∈ O | v x = 0} := fun x hx => ⟨hUO hx.1, hx.2⟩
  obtain ⟨w, L, hw, hL, hLU, hwL, hw0⟩ := exists_isSmooth_zeros_eq_insert hE hU hUc
    (S := {x ∈ U | v x = 0} \ {a}) ((h0.subset hU0).subset sdiff_subset) (a := a) (b := b)
    ⟨haU, by simp⟩ ⟨hbW.1, fun h => hb (hU0 h.1)⟩ hv
    (insert_sdiff_self_of_mem (s := {x ∈ U | v x = 0}) ⟨haU, ha⟩).symm
  have hsub : {x ∈ O | w x = 0} ⊆ insert b ({x ∈ O | v x = 0} \ {a}) := fun x hx => by
    by_cases hxU : x ∈ U
    · exact insert_subset_insert (sdiff_subset_sdiff_left hU0) (hw0.subset ⟨hxU, hx.2⟩)
    · exact .inr ⟨⟨hx.1, hwL x (fun h => hxU (hLU h)) ▸ hx.2⟩, fun h => hxU (h ▸ haU)⟩
  have hlt : ({x ∈ O | w x = 0} \ W).ncard < m := by
    rw [← hm]
    refine ncard_lt_ncard ⟨fun x hx => ?_, fun h => ?_⟩ (h0.subset sdiff_subset)
    · rcases hsub hx.1 with rfl | h
      · exact (hx.2 hbW.2).elim
      · exact ⟨h.1, hx.2⟩
    · rcases hsub (h ⟨⟨haO, ha⟩, haW⟩).1 with rfl | h
      · exact haW hbW.2
      · exact h.2 rfl
  obtain ⟨w', L', hw', hL', hLO', hwL', hw0'⟩ := ih _ hlt hw
    (((h0.subset sdiff_subset).insert b).subset hsub) rfl
  exact ⟨w', L ∪ L', hw', hL.union hL', union_subset (hLU.trans hUO) hLO', fun x hx =>
    (hwL' x fun h => hx (.inr h)).trans (hwL x fun h => hx (.inl h)), hw0'⟩

/-- **The zeros of a section are moved into an open set.** -/
theorem exists_isSmooth_forall_zero_mem (hE : 1 < finrank ℝ E) (hO : IsOpen O)
    (hOc : IsPreconnected O) {W : Set M} (hW : IsOpen W) (hWO : (O ∩ W).Nonempty)
    (hv : F.IsSmooth v) (h0 : {x ∈ O | v x = 0}.Finite) :
    ∃ (w : M → V) (L : Set M), F.IsSmooth w ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, w x = v x) ∧
      ∀ x ∈ O, w x = 0 → x ∈ W :=
  exists_isSmooth_forall_zero_mem_of_forall hE hW (fun _ hx => ⟨O, subset_rfl, hO, hOc, hx, hWO⟩) hv
    h0

end FurtherProofs.InstantonKnot.MetricBundle
