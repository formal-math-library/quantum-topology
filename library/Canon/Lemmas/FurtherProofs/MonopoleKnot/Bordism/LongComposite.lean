/-
Longer necks in composites of bordisms and between joined ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.IsMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Later
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Twist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds

/-!
# Unions and longer necks in composites and closures

Let a bordism be the composite of two others, or let two ends of a bordism be joined.  Spin-c
structures on the parts which are exactly those of given data on the ends are joined by the identity
of the spinors on the necks.  All structures with given restrictions arise in this way, if the
structure on one part is changed by gauge transformations of the slices.  There are metrics with
necks of every length, for which the structure is the union of the same structures on the parts.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_toEnd_eq`: ends in another order.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isUnionOf`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isUnionOf`: unions exist.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_model`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_model`: structures with given restrictions
  are unions.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isNeckOf`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isNeckOf`: longer necks.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The ends in another order.** -/
theorem SpincBundle.Ends.exists_toEnd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {κ κ' : Type*} {N : κ → SliceDatum} {N' : κ' → SliceDatum} {ε : κ → ℝ}
    {ε' : κ' → ℝ} (W : S.Ends N ε) {f : κ' → κ} (hf : f.Bijective) (hN : ∀ k, N' k = N (f k))
    (hε : ∀ k, ε' k = ε (f k)) :
    ∃ W' : S.Ends N' ε', (∀ k, W'.toEnd k = W.toEnd (f k)) ∧ W'.time = W.time := by
  obtain rfl : N' = fun k => N (f k) := funext hN
  obtain rfl : ε' = fun k => ε (f k) := funext hε
  exact ⟨{
    sign_mul_self := fun k => W.sign_mul_self (f k)
    map := fun k => W.map (f k)
    mem_source_map := fun k => W.mem_source_map (f k)
    isIdentification := fun k => W.isIdentification (f k)
    time := W.time
    isEndSystem := W.isEndSystem.comp hf
    isIdentification_plus := fun k => W.isIdentification_plus (f k)
    isIdentification_minus := fun k => W.isIdentification_minus (f k) }, fun _ => rfl, rfl⟩

/-- The places on an end depend only on the end. -/
theorem SpincBundle.End.map_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {e e' : S.End} (h : e = e') {p : ℝ × e.datum.Slice}
    {p' : ℝ × e'.datum.Slice} (hp : HEq p p') : e.map p = e'.map p' := by
  subst h
  rw [eq_of_heq hp]

namespace Bordism

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {N'' : ∀ i, (Y'' i).FloerData}

/-- The bordism `X` with a metric which is the same on the ends. -/
def withFrame (X : Bordism Y Y') (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4)
    (h : ∀ i, (Y i).metric.cylinder.IsIdentification T (X.incoming i).map)
    (h' : ∀ i, (Y' i).metric.cylinder.IsIdentification T (X.outgoing i).map) : Bordism Y Y' where
  Space := X.Space
  frame := T
  incoming i := ⟨(X.incoming i).map, (X.incoming i).mem_source_map, h i⟩
  outgoing i := ⟨(X.outgoing i).map, (X.outgoing i).mem_source_map, h' i⟩
  time := X.time
  isEndSystem :=
    { contMDiff := X.isEndSystem.contMDiff
      isCompact_le := X.isEndSystem.isCompact_le
      apply_map := Sum.rec (fun i => X.isEndSystem.apply_map (.inl i)) fun i =>
        X.isEndSystem.apply_map (.inr i)
      iUnion_target := by
        rw [← X.isEndSystem.iUnion_target, iUnion_sum, iUnion_sum]
        rfl
      disjoint := by
        rintro (i | i) (j | j) h
        exacts [X.isEndSystem.disjoint h, X.isEndSystem.disjoint h, X.isEndSystem.disjoint h,
          X.isEndSystem.disjoint h] }
  exists_pos := X.exists_pos

/-- The ends which are not joined in a metric with longer necks. -/
private theorem isIdentification_end {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {T T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {K : FramedSlice} {ε : ℝ} {e : K.EndOf T₁ ε} {f : K.EndOf T ε} {i j : OpenPartialHomeomorph L M}
    (hi : T₁.IsIdentification T' i) (hj : ∀ x ∈ e.map.target, x ∈ i.source ∧ i x = j x)
    (hf : ∀ p : ℝ × K.Slice, 0 < ε * p.1 → f.map p = j (e.map p)) :
    K.metric.cylinder.IsIdentification T' f.map := by
  refine (MetricBundle.IsIdentification.of_forall_exists fun p hp => ?_ :
    (MetricBundle.trivial K.metric.cylinder ℝ).IsIdentification (.trivial T' ℝ)
      f.map).toIsIdentification
  have h1 {p : ℝ × K.Slice} (hp : p ∈ f.map.source) :
      p ∈ (e.map.trans i).source ∧ f.map p = (e.map.trans i) p := by
    have h2 := (f.mem_source_map p).1 hp
    have h3 := (e.mem_source_map p).2 h2
    obtain ⟨h4, h5⟩ := hj _ (e.map.map_source h3)
    exact ⟨⟨h3, h4⟩, (hf p h2).trans h5.symm⟩
  exact ⟨_, e.isIdentification.trivial.trans hi.trivial, (h1 hp).1,
    Filter.eventually_of_mem (f.map.open_source.mem_nhds hp) fun q hq => (h1 hq).2⟩

/-- The places on an end which begins one unit later. -/
private theorem later_map {K : FramedSlice} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {ε : ℝ}
    (e : K.EndOf T ε) (hε : ε * ε = 1) (p : ℝ × K.Slice) :
    (e.later hε zero_le_one).map p = e.map (p.1 + ε, p.2) :=
  congrArg (fun t => e.map (p.1 + t, p.2)) (mul_one ε)

section Composite

variable {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  (h : X.IsComposite L R j j') {M₁ : L.Model N N'} {M₂ : R.Model N' N''}
include h

/-- **Unions exist.** -/
theorem IsComposite.exists_isUnionOf (M₁ : L.Model N N') (M₂ : R.Model N' N'') :
    ∃ S : X.Structure N N'', S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨S, γ, h1, h2⟩ := hr.exists_isUnionOf (S₁ := M₁.toSpincStructure)
    (S₂ := M₂.toSpincStructure) M₁.isExactAt_outgoing M₂.isExactAt_incoming
  obtain ⟨S, rfl⟩ := h.exists_toSpincStructure_eq M₁.toStructure M₂.toStructure h1 h2
  exact ⟨S, γ, h1, h2⟩

/-- **Structures which are composed are unions** after a change of one part. -/
theorem IsComposite.exists_model {S : X.Structure N N''}
    (hS : S.IsComposedOf M₁.toStructure M₂.toStructure j j') :
    ∃ (M₂' : R.Model N' N'') (f : R.Space → ℂ) (v : ∀ i, (Y' i).Slice → ℂ),
      (∀ i, v i ∈ MonopoleFloer.gaugeGroup (Y' i).Slice) ∧
      M₂'.bundle.IsIso M₂.bundle (.refl R.Space) f ∧
      (∀ i t y, 2 ≤ t → f ((R.incoming i).map (-t, y)) = v i y) ∧
      (∀ i t y, 2 ≤ t → f ((R.outgoing i).map (t, y)) = 1) ∧
      S.bundle.IsUnionOf M₁.bundle M₂'.bundle j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨v, hv, h1⟩ := hr.exists_forall_isUnionOf (S₁ := M₁.toSpincStructure)
    (S₂ := M₂.toSpincStructure) M₁.isExactAt_outgoing M₂.isExactAt_incoming hS.1 hS.2
  obtain ⟨M₂', f, h2, h3, h4⟩ := M₂.exists_isIso hv (v' := fun _ _ => 1)
    fun i => ⟨contMDiff_const, fun _ => norm_one⟩
  exact ⟨M₂', f, v, hv, h2, h3, h4, h1 M₂'.toSpincStructure f M₂'.isExactAt_incoming h2
    fun k t y ht => by rw [neg_one_mul, h3 k t y ht]⟩

/-- **Composites with longer necks**, which are the same for all spin-c structures. -/
theorem IsComposite.exists_isNeckOf {s : L.Space → ℝ} {s' : R.Space → ℝ}
    (hs : IsEndTime (L.later zero_le_one).outgoingEnd s)
    (hs' : IsEndTime (R.later zero_le_one).incomingEnd s') {r : ℝ} (hr : 0 < r) :
    ∃ (X₁ : Bordism Y Y'') (i : OpenPartialHomeomorph X₁.Space X.Space)
      (Z₀ : LongNeck L.frame s R.frame s' X₁.frame r),
      (∀ x ∉ ⋃ k, (L.outgoing k).map.target, x ∈ Z₀.left.source ∧ i (Z₀.left x) = j x) ∧
      (∀ x ∉ ⋃ k, (R.incoming k).map.target, x ∈ Z₀.right.source ∧ i (Z₀.right x) = j' x) ∧
      ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
        {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {S : X.Structure N N''},
        S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' → X₁.IsInnerDiffeomorphism X i ∧
          ∃ (M : X₁.Model N N'') (Z : LongNeck M₁.frame s M₂.frame s' M.frame r),
            Z.left = Z₀.left ∧ Z.right = Z₀.right ∧ M.bundle.AgreesAlong S.bundle i ∧
              IsNeckOf Z M.bundle M₁.ends.swap M₂.ends ∧
                HasOuterEnds Z M₁.ends.swap M₂.ends M.ends := by
  obtain ⟨T', Z₀, h4, h5, H⟩ := IsOverlap.exists_isNeckOf (e := L.outgoing) (e' := R.incoming)
    h.toIsOverlap (f := (L.later zero_le_one).outgoing) (f' := (R.later zero_le_one).incoming)
    (fun k p _ => later_map (L.outgoing k) (by norm_num) p)
    (fun k p _ => later_map (R.incoming k) (by norm_num) p) hs hs' hr
  have hI (k : Fin l) {x} (hx : x ∈ (L.incoming k).map.target) :
      x ∈ Z₀.left.source ∧ Z₀.left x = j x := h4 x fun h => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl k) (j := .inr k') (by simp)) hx hk'
  have hO (k : Fin n) {x} (hx : x ∈ (R.outgoing k).map.target) :
      x ∈ Z₀.right.source ∧ Z₀.right x = j' x := h5 x fun h => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (R.isEndSystem.disjoint (i := .inr k) (j := .inl k') (by simp)) hx hk'
  have hX (k : Fin l) := isIdentification_end (f := X.incoming k)
    Z₀.isNeckHalf_left.toIsIdentification (fun _ => hI k) fun p hp => h.incoming k p (by linarith)
  have hX' (k : Fin n) := isIdentification_end (f := X.outgoing k)
    Z₀.isNeckHalf_right.toIsIdentification (fun _ => hO k) fun p hp => h.outgoing k p (by linarith)
  refine ⟨X.withFrame T' hX hX', .refl X.Space, Z₀, h4, h5, ?_⟩
  intro N N' N'' M₁ M₂ S hS
  obtain ⟨h2, S', Z, hl, hr, h1, h3⟩ := H (N := fun k => (N' k).toDatum)
    (S₁ := M₁.toSpincStructure) (S₂ := M₂.toSpincStructure) (S := S.toSpincStructure)
    (W' := M₁.ends.swap) (W'' := M₂.ends)
    (fun k p hp => (M₁.map_outgoing k p (by linarith)).trans
      (later_map (L.outgoing k) (by norm_num) p).symm)
    (fun k p hp => (M₂.map_incoming k p (by linarith)).trans
      (later_map (R.incoming k) (by norm_num) p).symm) hS
  obtain ⟨W, hW⟩ := h1.exists_hasOuterEnds
  refine ⟨⟨⟨h2, rfl, rfl, fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩,
    fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨S', W, fun k p hp => ?_, fun k p hp => ?_⟩, Z, hl, hr, h3, h1, hW⟩
  · have h6 : ((p.1 - 1, p.2) : ℝ × (Y k).Slice) ∈ (L.incoming k).map.source :=
      ((L.incoming k).mem_source_map _).2 (by linarith)
    exact (hW.apply_left k p ((W.mem_source_map (.inl k) p).2 (by simpa using hp))).trans
      ((congrArg₂ (fun f x => f x) hl (M₁.map_incoming k p hp)).trans ((hI k
        ((L.incoming k).map.map_source h6)).2.trans (h.incoming k _ (by linarith)).symm))
  · have h6 : ((p.1 + 1, p.2) : ℝ × (Y'' k).Slice) ∈ (R.outgoing k).map.source :=
      ((R.outgoing k).mem_source_map _).2 (by linarith)
    exact (hW.apply_right k p ((W.mem_source_map (.inr k) p).2 (by simpa using hp))).trans
      ((congrArg₂ (fun f x => f x) hr (M₂.map_outgoing k p hp)).trans ((hO k
        ((R.outgoing k).map.map_source h6)).2.trans (h.outgoing k _ (by linarith)).symm))

end Composite

section Closure

variable {K : FramedSlice} {D D' : K.FloerData} {X : Bordism Y Y'}
  {L : Bordism (Fin.cons K Y) (Fin.cons K Y')} {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  {M₁ : L.Model (consData D N) (consData D' N')} {M₂ : R.Model (fun _ => D') fun _ => D}

/-- The ends of the first part of a closure, those which are joined first. -/
def closureEnd : Bool ⊕ Fin l ⊕ Fin m → Fin (l + 1) ⊕ Fin (m + 1) :=
  Sum.elim (fun b => bif b then .inr 0 else .inl 0) (Sum.map Fin.succ Fin.succ)

/-- The ends of the first part, those which are joined first. -/
theorem exists_ends_closure_left (M₁ : L.Model (consData D N) (consData D' N')) :
    ∃ W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
      (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
      (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1)),
      (∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) ∧ W'.time = M₁.ends.time := by
  refine M₁.ends.exists_toEnd_eq ⟨?_, ?_⟩ (by rintro ((_ | _) | i | i) <;> rfl)
    (by rintro ((_ | _) | i | i) <;> rfl)
  · rintro ((_ | _) | i | i) ((_ | _) | k | k) <;>
      simp [closureEnd, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro (i | i)
    · exact Fin.cases ⟨.inl false, rfl⟩ (fun i => ⟨.inr (.inl i), rfl⟩) i
    · exact Fin.cases ⟨.inl true, rfl⟩ (fun i => ⟨.inr (.inr i), rfl⟩) i

/-- The ends of the second part. -/
theorem exists_ends_closure_right (M₂ : R.Model (fun _ => D') fun _ => D) :
    ∃ W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
      (Sum.elim (fun b => bif b then -1 else 1) Empty.elim),
      (∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) ∧
        W''.time = M₂.ends.time := by
  have hb : Function.Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0) Empty.elim :
    Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide
  obtain ⟨W'', h1, h2⟩ := M₂.ends.exists_toEnd_eq hb (N' := Sum.elim (fun b =>
    (bif b then D' else D).toSliceDatum) Empty.elim) (ε' := Sum.elim (fun b =>
      bif b then -1 else 1) Empty.elim) (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> rfl)
        (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> rfl)
  exact ⟨W'', fun b => h1 (.inl b), h2⟩

variable {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
    (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
    (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
  {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
    (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}

/-- The places on the joined ends of the first part. -/
theorem map_closure_left (hW' : ∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) (b : Bool)
    (p : ℝ × K.Slice) (hp : 0 < (bif b then 1 else -1) * p.1) : W'.map (.inl b) p =
      (Bool.rec (L.incoming 0) (L.outgoing 0) b : K.EndOf L.frame (bif b then 1 else -1)).map
        (p.1 + bif b then 1 else -1, p.2) := by
  cases b
  · exact (SpincBundle.End.map_congr (hW' (.inl false)) (.refl p)).trans
      (M₁.map_incoming 0 p (by simpa using hp))
  · exact (SpincBundle.End.map_congr (hW' (.inl true)) (.refl p)).trans
      (M₁.map_outgoing 0 p (by simpa using hp))

/-- The places on the ends of the second part. -/
theorem map_closure_right
    (hW'' : ∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) (b : Bool)
    (p : ℝ × K.Slice) (hp : 0 < (bif b then -1 else 1) * p.1) : W''.map (.inl b) p =
      (Bool.rec (R.outgoing 0) (R.incoming 0) b : K.EndOf R.frame (bif b then -1 else 1)).map
        (p.1 + bif b then -1 else 1, p.2) := by
  cases b
  · exact (SpincBundle.End.map_congr (hW'' false) (.refl p)).trans
      (M₂.map_outgoing 0 p (by simpa using hp))
  · exact (SpincBundle.End.map_congr (hW'' true) (.refl p)).trans
      (M₂.map_incoming 0 p (by simpa using hp))

variable (h : X.IsClosure L R j j')
include h

/-- **Unions exist.** -/
theorem IsClosure.exists_isUnionOf (M₁ : L.Model (consData D N) (consData D' N'))
    (M₂ : R.Model (fun _ => D') fun _ => D) :
    ∃ S : X.Structure N N', S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨S, γ, h1, h2⟩ := hr.exists_isUnionOf (S₁ := M₁.toSpincStructure)
    (S₂ := M₂.toSpincStructure) (N := Bool.rec D.toDatum D'.toDatum)
    (Bool.rec (M₁.isExactAt_incoming 0) (M₁.isExactAt_outgoing 0))
    (Bool.rec (M₂.isExactAt_outgoing 0) (M₂.isExactAt_incoming 0))
  obtain ⟨S, rfl⟩ := h.exists_toSpincStructure_eq M₁.toStructure h1
  exact ⟨S, γ, h1, h2⟩

/-- **Structures which are composed are unions** after a change of one part. -/
theorem IsClosure.exists_model {S : X.Structure N N'}
    (hS : S.IsComposedOf M₁.toStructure M₂.toStructure j j') :
    ∃ (M₂' : R.Model (fun _ => D') fun _ => D) (f : R.Space → ℂ) (v v' : K.Slice → ℂ),
      v ∈ MonopoleFloer.gaugeGroup K.Slice ∧ v' ∈ MonopoleFloer.gaugeGroup K.Slice ∧
      M₂'.bundle.IsIso M₂.bundle (.refl R.Space) f ∧
      (∀ t y, 2 ≤ t → f ((R.incoming 0).map (-t, y)) = v y) ∧
      (∀ t y, 2 ≤ t → f ((R.outgoing 0).map (t, y)) = v' y) ∧
      S.bundle.IsUnionOf M₁.bundle M₂'.bundle j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨v, hv, h1⟩ := hr.exists_forall_isUnionOf (S₁ := M₁.toSpincStructure)
    (S₂ := M₂.toSpincStructure) (N := Bool.rec D.toDatum D'.toDatum)
    (Bool.rec (M₁.isExactAt_incoming 0) (M₁.isExactAt_outgoing 0))
    (Bool.rec (M₂.isExactAt_outgoing 0) (M₂.isExactAt_incoming 0)) hS.1 hS.2
  obtain ⟨M₂', f, h2, h3, h4⟩ := M₂.exists_isIso (v := fun _ => v true) (v' := fun _ => v false)
    (fun _ => hv true) fun _ => hv false
  refine ⟨M₂', f, v true, v false, hv true, hv false, h2, h3 0, h4 0, h1 M₂'.toSpincStructure f
    (Bool.rec (M₂'.isExactAt_outgoing 0) (M₂'.isExactAt_incoming 0)) h2 ?_⟩
  rintro (_ | _) t y ht
  · exact (congrArg (fun t => f ((R.outgoing 0).map (t, y))) (one_mul t)).trans (h4 0 t y ht)
  · exact (congrArg (fun t => f ((R.incoming 0).map (t, y))) (neg_one_mul t)).trans (h3 0 t y ht)

/-- **Longer necks between joined ends**, which are the same for all spin-c structures. -/
theorem IsClosure.exists_isNeckOf {s : L.Space → ℝ} {s' : R.Space → ℝ}
    (hs : IsEndTime (fun b => bif b then (L.later zero_le_one).outgoingEnd 0 else
      (L.later zero_le_one).incomingEnd 0) s)
    (hs' : IsEndTime (fun b => bif b then (R.later zero_le_one).incomingEnd 0 else
      (R.later zero_le_one).outgoingEnd 0) s') {r : ℝ} (hr : 0 < r) :
    ∃ (X₁ : Bordism Y Y') (i : OpenPartialHomeomorph X₁.Space X.Space)
      (Z₀ : LongNeck L.frame s R.frame s' X₁.frame r),
      (∀ x ∉ (L.incoming 0).map.target, x ∉ (L.outgoing 0).map.target →
        x ∈ Z₀.left.source ∧ i (Z₀.left x) = j x) ∧
      (∀ x ∉ (R.incoming 0).map.target, x ∉ (R.outgoing 0).map.target →
        x ∈ Z₀.right.source ∧ i (Z₀.right x) = j' x) ∧
      ∀ {D D' : K.FloerData} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
        {M₁ : L.Model (consData D N) (consData D' N')} {M₂ : R.Model (fun _ => D') fun _ => D}
        {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum)
          (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum))
          (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
        {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D' else D).toSliceDatum) Empty.elim)
          (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)} {S : X.Structure N N'},
        (∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) →
        (∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0)) →
        S.bundle.IsUnionOf M₁.bundle M₂.bundle j j' → X₁.IsInnerDiffeomorphism X i ∧
          ∃ (M : X₁.Model N N') (Z : LongNeck M₁.frame s M₂.frame s' M.frame r)
            (W : M.bundle.Ends (Sum.elim (Sum.elim (fun i => (N i).toSliceDatum)
              fun i => (N' i).toSliceDatum) Empty.elim)
                (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim)),
            Z.left = Z₀.left ∧ Z.right = Z₀.right ∧ M.bundle.AgreesAlong S.bundle i ∧
              IsNeckOf Z M.bundle W' W'' ∧ HasOuterEnds Z W' W'' W ∧
                (∀ k, W.toEnd (.inl k) = M.ends.toEnd k) ∧ W.time = M.ends.time := by
  have h1 (b : Bool) (p : ℝ × K.Slice) : (Bool.rec ((L.later zero_le_one).incoming 0)
      ((L.later zero_le_one).outgoing 0) b : K.EndOf L.frame (bif b then 1 else -1)).map p =
      (Bool.rec (L.incoming 0) (L.outgoing 0) b : K.EndOf L.frame (bif b then 1 else -1)).map
        (p.1 + bif b then 1 else -1, p.2) := by
    cases b
    exacts [later_map (L.incoming 0) (by norm_num) p, later_map (L.outgoing 0) (by norm_num) p]
  have h2 (b : Bool) (p : ℝ × K.Slice) : (Bool.rec ((R.later zero_le_one).outgoing 0)
      ((R.later zero_le_one).incoming 0) b : K.EndOf R.frame (bif b then -1 else 1)).map p =
      (Bool.rec (R.outgoing 0) (R.incoming 0) b : K.EndOf R.frame (bif b then -1 else 1)).map
        (p.1 + bif b then -1 else 1, p.2) := by
    cases b
    exacts [later_map (R.outgoing 0) (by norm_num) p, later_map (R.incoming 0) (by norm_num) p]
  rw [show (fun b => bif b then (L.later zero_le_one).outgoingEnd 0 else
      (L.later zero_le_one).incomingEnd 0) = fun b => (Bool.rec ((L.later zero_le_one).incoming 0)
        ((L.later zero_le_one).outgoing 0) b : K.EndOf L.frame (bif b then 1 else -1)).toEnd
          (by cases b <;> norm_num) from funext (Bool.rec rfl rfl)] at hs
  rw [show (fun b => bif b then (R.later zero_le_one).incomingEnd 0 else
      (R.later zero_le_one).outgoingEnd 0) = fun b => (Bool.rec ((R.later zero_le_one).outgoing 0)
        ((R.later zero_le_one).incoming 0) b : K.EndOf R.frame (bif b then -1 else 1)).toEnd
          (by cases b <;> norm_num) from funext (Bool.rec rfl rfl)] at hs'
  obtain ⟨T', Z₀, h4, h5, H⟩ := IsOverlap.exists_isNeckOf (Z := fun _ : Bool => K) h.isOverlap
    (fun b p _ => h1 b p) (fun b p _ => h2 b p) hs hs' hr
  have hI (k : Fin (l + 1) ⊕ Fin (m + 1)) (hk : k ≠ .inl 0 ∧ k ≠ .inr 0) {x}
      (hx : x ∈ (k.elim L.incomingEnd L.outgoingEnd).map.target) :
      x ∈ Z₀.left.source ∧ Z₀.left x = j x := h4 x fun h => by
    obtain ⟨_ | _, hb⟩ := mem_iUnion.1 h
    exacts [disjoint_left.1 (L.isEndSystem.disjoint hk.1) hx hb,
      disjoint_left.1 (L.isEndSystem.disjoint hk.2) hx hb]
  have hX (k : Fin l) := isIdentification_end (f := X.incoming k) (e := L.incoming k.succ)
    Z₀.isNeckHalf_left.toIsIdentification (fun _ => hI (.inl k.succ) (by simp)) fun p hp =>
      h.incoming k p (by linarith)
  have hX' (k : Fin m) := isIdentification_end (f := X.outgoing k) (e := L.outgoing k.succ)
    Z₀.isNeckHalf_left.toIsIdentification (fun _ => hI (.inr k.succ) (by simp)) fun p hp =>
      h.outgoing k p (by linarith)
  refine ⟨X.withFrame T' hX hX', .refl X.Space, Z₀,
    fun x h h' => h4 x fun hx => (mem_iUnion.1 hx).elim (Bool.rec h h'),
    fun x h h' => h5 x fun hx => (mem_iUnion.1 hx).elim (Bool.rec h' h), ?_⟩
  intro D D' N N' M₁ M₂ W' W'' S hW' hW'' hS
  obtain ⟨h6, S', Z, hl, hr, h7, h3⟩ := H (N := fun b => (bif b then D' else D).toDatum)
    (S₁ := M₁.toSpincStructure) (S₂ := M₂.toSpincStructure) (S := S.toSpincStructure) (W' := W')
    (W'' := W'') (fun b p hp => (map_closure_left hW' b p hp).trans (h1 b p).symm)
    (fun b p hp => (map_closure_right hW'' b p hp).trans (h2 b p).symm) hS
  obtain ⟨W, hW⟩ := h7.exists_hasOuterEnds
  obtain ⟨W₀, hW₀, hWt⟩ := W.exists_toEnd_eq (f := Sum.inl)
    (N' := Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum)
    (ε' := Sum.elim (fun _ => -1) fun _ => 1)
    ⟨Sum.inl_injective, Sum.rec (fun k => ⟨k, rfl⟩) fun k => k.elim⟩ (fun _ => rfl) fun _ => rfl
  refine ⟨⟨⟨h6, rfl, rfl, fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩,
    fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨S', W₀, fun k p hp => ?_, fun k p hp => ?_⟩, Z, W, hl, hr, h3, h7, hW, fun k => (hW₀ k).symm,
    hWt.symm⟩
  · have h6 : ((p.1 - 1, p.2) : ℝ × (Y k).Slice) ∈ (L.incoming k.succ).map.source :=
      ((L.incoming k.succ).mem_source_map _).2 (by linarith)
    exact (SpincBundle.End.map_congr (hW₀ (.inl k)) (.refl p)).trans ((hW.apply_left (.inl k) p
      ((W.mem_source_map (.inl (.inl k)) p).2 (by simpa using hp))).trans ((congrArg₂
        (fun f x => f x) hl ((SpincBundle.End.map_congr (hW' (.inr (.inl k))) (.refl p)).trans
          (M₁.map_incoming k.succ p hp))).trans
            ((hI (.inl k.succ) (by simp) ((L.incoming k.succ).map.map_source h6)).2.trans
              (h.incoming k _ (by linarith)).symm)))
  · have h6 : ((p.1 + 1, p.2) : ℝ × (Y' k).Slice) ∈ (L.outgoing k.succ).map.source :=
      ((L.outgoing k.succ).mem_source_map _).2 (by linarith)
    exact (SpincBundle.End.map_congr (hW₀ (.inr k)) (.refl p)).trans ((hW.apply_left (.inr k) p
      ((W.mem_source_map (.inl (.inr k)) p).2 (by simpa using hp))).trans ((congrArg₂
        (fun f x => f x) hl ((SpincBundle.End.map_congr (hW' (.inr (.inr k))) (.refl p)).trans
          (M₁.map_outgoing k.succ p hp))).trans
            ((hI (.inr k.succ) (by simp) ((L.outgoing k.succ).map.map_source h6)).2.trans
              (h.outgoing k _ (by linarith)).symm)))

end Closure

end Bordism

end FurtherProofs.MonopoleKnot
