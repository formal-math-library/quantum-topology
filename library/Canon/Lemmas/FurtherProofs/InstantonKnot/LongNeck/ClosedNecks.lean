/-
Closed four-manifolds with longer and longer necks, as manifolds with necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.NeckCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# The necks of closed manifolds

Let a closed four-manifold with a long neck have halves without other ends.  Then the perturbation
of a glued equation is given by the slice terms on the neck, and off the neck its size and the
volume of the manifold do not depend on the length of the neck.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.neck X W' a k`: the component `k` of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_hasNecks`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : ℝ}

section Neck

/-- The points of an end before a time of the neck. -/
private theorem apply_inl_lt_iff {σ : ℝ} {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {c : ℝ} (hc : 0 < c) {k : η}
    {p : ℝ × (K k).Slice} (hp : 0 < σ * p.1) :
    s ((W.endAt (.inl k)).map p) < c ↔ σ * p.1 < c + 3 := by
  rw [hs.apply_inl k hp, PropertyP.lateTime_lt_iff hc]
  constructor <;> intro h <;> linarith

/-- The points of the ends before a time of the neck. -/
private theorem exists_map_eq [IsEmpty κ] {σ : ℝ}
    {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {c : ℝ} (hc : 0 < c) {x : L}
    (hx : s x < c) (h0 : 0 < W.time x) :
    ∃ k t y, (W.endAt (.inl k)).map (t, y) = x ∧ W.time x = σ * t ∧ σ * t < c + 3 := by
  obtain ⟨k | k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  · exact ⟨k, t, y, rfl, W.isEndSystem.apply_map (.inl k) _ hp,
      (apply_inl_lt_iff hs hc (((W.endAt (.inl k)).mem_source_map _).1 hp)).1 hx⟩
  · exact (IsEmpty.false k).elim

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}

/-- The component `k` of the neck, from the time `a` up to `a` before its end. -/
def neck (X : LongNeck T' s T'' s' T r) (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (a : ℝ) (k : η) : OpenPartialHomeomorph (ℝ × (K k).Slice) M :=
  ((W'.endAt (.inl k)).map.trans X.left).restrOpen (Ioo a (2 * r + 6 - a) ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ)

variable {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'') (ha : 3 ≤ a)
include hX

/-- The points of the neck on the left half. -/
private theorem mem_source_left {k : η} {t : ℝ} (y : (K k).Slice) (ht : t ∈ Ioo 0 (2 * r + 3)) :
    (W'.endAt (.inl k)).map (t, y) ∈ X.left.source ∧
      W'.time ((W'.endAt (.inl k)).map (t, y)) = t := by
  have h1 : 0 < 1 * t := by linarith [ht.1]
  refine ⟨X.isNeckHalf_left.source_eq.ge ((apply_inl_lt_iff hX.isEndTime_left
    (by linarith [X.pos]) h1).2 ?_), ?_⟩
  · show 1 * t < 2 * r + 3
    linarith [ht.2]
  · exact (W'.isEndSystem.apply_map (.inl k) (t, y)
      (((W'.endAt (.inl k)).mem_source_map _).2 h1)).trans (one_mul t)

/-- The points of the neck on the right half. -/
private theorem mem_source_right {k : η} {t : ℝ} (y : (K k).Slice) (ht : t ∈ Ioo 3 (2 * r + 6)) :
    (W''.endAt (.inl k)).map (t - (2 * r + 6), y) ∈ X.right.source ∧
      W''.time ((W''.endAt (.inl k)).map (t - (2 * r + 6), y)) = 2 * r + 6 - t := by
  have h1 : 0 < -1 * (t - (2 * r + 6)) := by linarith [ht.2]
  refine ⟨X.isNeckHalf_right.source_eq.ge ((apply_inl_lt_iff hX.isEndTime_right
    (by linarith [X.pos]) h1).2 ?_), ?_⟩
  · show -1 * (t - (2 * r + 6)) < 2 * r + 3
    linarith [ht.1]
  · refine (W''.isEndSystem.apply_map (.inl k) (t - (2 * r + 6), y)
      (((W''.endAt (.inl k)).mem_source_map _).2 h1)).trans ?_
    show -1 * (t - (2 * r + 6)) = 2 * r + 6 - t
    ring

include ha

/-- The times of the neck. -/
theorem JoinsEnds.source_neck (k : η) :
    (X.neck W' a k).source = Ioo a (2 * r + 6 - a) ×ˢ univ :=
  inter_eq_right.2 fun p hp => ⟨((W'.endAt (.inl k)).mem_source_map p).2
    (show 0 < 1 * p.1 by linarith [hp.1.1]), (mem_source_left hX p.2
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩).1⟩

/-- The manifold off the neck. -/
private theorem compl_subset [IsEmpty κ] [IsEmpty κ'] :
    (⋃ k, (X.neck W' a k).target)ᶜ ⊆ X.left '' ({x | W'.time x ≤ a} ∩ X.left.source) ∪
      X.right '' ({x | W''.time x ≤ a} ∩ X.right.source) := by
  have hr := X.pos
  have h1 (k : η) (t : ℝ) (y : (K k).Slice) (ht : t ∈ Ioo 3 (2 * r + 3))
      (hm : X.left ((W'.endAt (.inl k)).map (t, y)) ∉ ⋃ k, (X.neck W' a k).target) :
      X.left ((W'.endAt (.inl k)).map (t, y)) ∈ X.left '' ({x | W'.time x ≤ a} ∩ X.left.source) ∪
        X.right '' ({x | W''.time x ≤ a} ∩ X.right.source) := by
    obtain ⟨h2, h3⟩ := mem_source_left hX y ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨h4, h5⟩ := mem_source_right hX y ⟨ht.1, by linarith [ht.2]⟩
    rcases le_or_gt t a with h | h
    · exact .inl ⟨_, ⟨h3.trans_le h, h2⟩, rfl⟩
    rcases le_or_gt (2 * r + 6 - a) t with h' | h'
    · exact .inr ⟨_, ⟨h5.trans_le (by linarith), h4⟩, (hX.apply_neck k t y ht).symm⟩
    · exact absurd (mem_iUnion.2 ⟨k, (X.neck W' a k).map_source
        ((hX.source_neck ha k).ge ⟨⟨h, h'⟩, mem_univ y⟩)⟩) hm
  intro m hm
  rcases lt_or_ge (X.time m) r with h | h
  · have h2 : m ∈ X.left.target := X.isNeckHalf_left.target_eq.ge h
    have h3 := X.left.map_target h2
    have h4 := X.left.right_inv h2
    rcases le_or_gt (W'.time (X.left.symm m)) a with h5 | h5
    · exact .inl ⟨_, ⟨h5, h3⟩, h4⟩
    · obtain ⟨k, t, y, h6, h7, h8⟩ := exists_map_eq hX.isEndTime_left (by linarith)
        (X.isNeckHalf_left.source_eq.le h3) (by linarith)
      rw [← h4, ← h6] at hm ⊢
      exact h1 k t y ⟨by linarith, by linarith⟩ hm
  · have h2 : m ∈ X.right.target :=
      X.isNeckHalf_right.target_eq.ge (show -X.time m < r by linarith)
    have h3 := X.right.map_target h2
    have h4 := X.right.right_inv h2
    rcases le_or_gt (W''.time (X.right.symm m)) a with h5 | h5
    · exact .inr ⟨_, ⟨h5, h3⟩, h4⟩
    · obtain ⟨k, t, y, h6, h7, h8⟩ := exists_map_eq hX.isEndTime_right (by linarith)
        (X.isNeckHalf_right.source_eq.le h3) (by linarith)
      have ht : t + (2 * r + 6) ∈ Ioo 3 (2 * r + 3) := ⟨by linarith, by linarith⟩
      have h9 := hX.apply_neck k _ y ht
      rw [add_sub_cancel_right, h6, h4] at h9
      rw [← h9] at hm ⊢
      exact h1 k _ y ht hm

end Neck

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]

/-- The term of the equation on the left half. -/
private theorem exists_term_eq [T2Space L] [SigmaCompactSpace L] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
    {X : LongNeck T' s T'' s' T r} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : Problem F.theory Λ Φ}
    {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem P P' π ϖ) (l : Λ) {A : M → FormSpace} (hA : F.IsConnection A) {x : L}
    (hx : x ∈ X.left.source) : ∃ B, F'.IsConnection B ∧ (∀ y, s y = s x → B y = A (X.left y)) ∧
      P.term l A (X.left x) = P'.term (π l) B x := by
  rw [X.isNeckHalf_left.source_eq] at hx
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_left h.isIdentification hA (b := max 0 (s x))
    (max_lt (by linarith [X.pos]) hx)
  exact ⟨B, hB, fun y hy => (hBA y (hy.trans_le (le_max_right _ _))).eq_of_nhds,
    h.term_eq l hA hB hx fun y hy =>
      (hBA y ((le_max_right 0 _).trans_eq hy)).eq_of_nhds.symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L]

/-- The volume of the image of a compact set. -/
private theorem volume_image_le [BoundarylessManifold I₁ L] [SigmaCompactSpace L] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {j : OpenPartialHomeomorph L M} (hj : T'.IsIdentification T j)
    {C : Set L} (hC : IsCompact C) : T.volume.real (j '' (C ∩ j.source)) ≤ T'.volume.real C := by
  have h1 := hj.setIntegral_image (s := C ∩ j.source) inter_subset_right fun _ => (1 : ℝ)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  exact h1.trans_le (measureReal_mono inter_subset_left hC.measure_ne_top)

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Closed manifolds with longer and longer necks** are manifolds with necks.  Neither the terms
of the equations nor the volumes off the necks depend on the lengths of the necks. -/
theorem IsStretching.eventually_hasNecks [BoundarylessManifold I₁ L] [T2Space L]
    [SigmaCompactSpace L] [BoundarylessManifold I₂ R] [T2Space R] [SigmaCompactSpace R]
    [∀ i, BoundarylessManifold I (M i)] [∀ i, CompactSpace (M i)] [IsEmpty κ] [IsEmpty κ']
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) {z : Λ' × Λ''} {P : ∀ i, Perturbation (F i)}
    (hP : ∀ i, (P i).toFun = (Q i).term z) {β : ℝ} (ha : 3 ≤ a)
    (hQ' : ∀ k, (W'.toEnd (.inl k)).IsSliceTermAfter (Q'.term z.1) a)
    (hβ' : ∀ A, F'.IsConnection A → ∀ x, ‖Q'.term z.1 A x‖ ≤ β)
    (hβ'' : ∀ A, F''.IsConnection A → ∀ x, ‖Q''.term z.2 A x‖ ≤ β) :
    ∀ᶠ i in l, (P i).HasNecks ((X i).neck W' a) (fun _ => a) (fun _ => 2 * r i + 6 - a)
        (fun k => (K k).term) ∧
      (∀ A, (F i).IsConnection A → ∀ x, ‖(P i).toFun A x‖ ≤ β) ∧
      (T i).volume.real (⋃ k, ((X i).neck W' a k).target)ᶜ ≤
        T'.volume.real {x | W'.time x ≤ a} + T''.volume.real {x | W''.time x ≤ a} := by
  filter_upwards [h.tendsto.eventually_gt_atTop a] with i hi
  have hX := h.joinsEnds i
  have hr := (X i).pos
  refine ⟨⟨fun k => ?_, fun k => by linarith, hX.source_neck ha, fun k l hkl => ?_,
    fun {A} hA k p hp j => ?_⟩, fun A hA x => ?_, ?_⟩
  · exact ((W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left).restrOpen _
  · exact ((W'.isEndSystem.disjoint (Sum.inl_injective.ne hkl)).preimage (X i).left.symm).mono
      (fun m hm => hm.1.2) fun m hm => hm.1.2
  · rw [hP]
    rw [hX.source_neck ha] at hp
    have h0 : 0 < p.1 := by linarith [hp.1.1]
    obtain ⟨B, hB, h1, h2⟩ := exists_term_eq (h.isGluedProblem i).left z hA
      (mem_source_left hX p.2 ⟨h0, by linarith [hp.1.2]⟩).1
    have h3 := hQ' k B hB p.1 p.2 (show a < 1 * p.1 by linarith [hp.1.1])
    refine (congrFun (congrArg WithLp.ofLp (h2.trans h3)) j.succ).trans ?_
    refine congrArg (fun C : (K k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      (K k).term.toFun C p.2 j) (funext fun y => ?_)
    refine congrArg (fun b : FormSpace => WithLp.toLp 2 fun j : Fin 3 => b j.succ) (h1 _ ?_)
    have h4 : 0 < 1 * p.1 := by linarith
    exact (hX.isEndTime_left.apply_inl k (p := (p.1, y)) h4).trans
      (hX.isEndTime_left.apply_inl k (p := p) h4).symm
  · rw [hP]
    rcases lt_or_ge ((X i).time x) (r i) with hx | hx
    · have h1 : x ∈ (X i).left.target := (X i).isNeckHalf_left.target_eq.ge hx
      obtain ⟨B, hB, -, h2⟩ := exists_term_eq (h.isGluedProblem i).left z hA
        ((X i).left.map_target h1)
      rw [(X i).left.right_inv h1] at h2
      exact (congrArg norm h2).trans_le (hβ' B hB _)
    · have h1 : x ∈ (X i).right.target :=
        (X i).isNeckHalf_right.target_eq.ge (show -(X i).time x < r i by linarith)
      obtain ⟨B, hB, -, h2⟩ := exists_term_eq (h.isGluedProblem i).right z hA
        ((X i).right.map_target h1)
      rw [swap_left, (X i).right.right_inv h1] at h2
      exact (congrArg norm h2).trans_le (hβ'' B hB _)
  · refine (measureReal_mono (compl_subset hX ha)).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add
      (volume_image_le (X i).isNeckHalf_left.toIsIdentification (W'.isEndSystem.isCompact_le a))
      (volume_image_le (X i).isNeckHalf_right.toIsIdentification (W''.isEndSystem.isCompact_le a))

end FurtherProofs.InstantonKnot.LongNeck
