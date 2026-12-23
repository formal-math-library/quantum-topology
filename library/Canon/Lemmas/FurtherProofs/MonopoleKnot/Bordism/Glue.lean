/-
Spin-c structures on composites of bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedBundle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Patches
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Gluing structures on bordisms

Let a bordism consist of two parts.  Spin-c structures on the parts with the same data at the ends
which are joined are isomorphic on the necks, so they are the restrictions of one on the whole.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_structure`: structures on composites.
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_structure`: the same if two ends of one
  bordism are joined.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M' M} {g : M' → ℂ} {S' : SpincBundle T'} {S : SpincBundle T}
  {Y : FramedSlice} {c : OpenPartialHomeomorph (ℝ × Y.Slice) M}
  {c' : OpenPartialHomeomorph (ℝ × Y.Slice) M'} {v : (y : Y.Slice) → TangentSpace (𝓡 3) y}

/-- The field of a neck is the same for isomorphic structures. -/
theorem SpincBundle.HasField.of_isIso (h : S'.HasField c' v)
    (hS : S'.IsIso S j g) (hc : ∀ p ∈ c.source, p ∈ c'.source ∧ c' p ∈ j.source ∧ c p = j (c' p)) :
    S.HasField c v := by
  obtain ⟨hv, h0, f, hf⟩ := h
  exact ⟨hv, h0, _, (hf.trans hS).mono (fun p hp => ⟨(hc p hp).1, (hc p hp).2.1⟩)
    fun p hp => (hc p hp).2.2⟩

end Field

namespace Bordism

section Overlap

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {κ : Type*} {Φ : κ → T₁.End (𝓡 3)}
  {Φ' : κ → T₂.End (𝓡 3)} {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {j : OpenPartialHomeomorph L M}
  {j' : OpenPartialHomeomorph R M}

/-- Spin-c structures on two parts are isomorphic on the necks if they are isomorphic there to
structures which do not depend on the time. -/
theorem IsOverlap.exists_isIso (h : IsOverlap Φ Φ' g T j j') {S₁ : SpincStructure T₁}
    {S₂ : SpincStructure T₂}
    (hS : ∀ k, ∃ (T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × (Φ k).Slice) 4) (B : SpincBundle T₀),
      (∃ f, B.IsIso S₁.bundle (Φ k).map f) ∧ (∀ c, ∃ f, B.IsIso B (translate (Φ k).Slice c) f) ∧
        ∃ f, B.IsIso S₂.bundle (((OpenPartialHomeomorph.refl ℝ).prod
          (g k).toOpenPartialHomeomorph).trans (Φ' k).map) f) :
    ∃ f, S₁.bundle.IsIso S₂.bundle (j.trans j'.symm) f := by
  classical
  obtain ⟨a, a', c, s, s', r, b, hJ, -, -, hs, -⟩ := h.exists_longNeck
  have h1 (k : κ) : ∃ f, S₁.bundle.IsIso S₂.bundle (endShift Φ Φ' g r k) f := by
    obtain ⟨T₀, B, ⟨f, hf⟩, hB, f', hf'⟩ := hS k
    obtain ⟨q, hq⟩ := hB (-(Φ k).sign * (2 * r + 6))
    exact ⟨_, hf.symm.trans (hq.trans hf')⟩
  choose f hf using h1
  have h2 (x : L) (hx : x ∈ (j.trans j'.symm).source) := hs.exists_eventuallyEq hJ.toAreOpposite hx
  refine ⟨fun x => if h : ∃ k, x ∈ (Φ k).map.target then f h.choose x else 1,
    SpincBundle.isIso_of_nhds (MetricBundle.IsIdentification.of_forall_exists fun x hx => ?_
      : (MetricBundle.trivial S₁.frame ℝ).IsIdentification (.trivial S₂.frame ℝ)
        _).toIsIdentification fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := h2 x hx
    exact ⟨_, (hf k).toIsIdentification.trivial, hk⟩
  obtain ⟨k, hk, hk'⟩ := h2 x hx
  refine ⟨_, f k, hk, hf k, ?_⟩
  filter_upwards [(Φ k).map.open_target.mem_nhds hk.1, hk'] with y hy hy'
  have h3 : ∃ k, y ∈ (Φ k).map.target := ⟨k, hy⟩
  have h4 : h3.choose = k := by
    by_contra hne
    exact disjoint_left.1 (hJ.disjoint_left hne) h3.choose_spec hy
  exact ⟨hy'.symm, by rw [dif_pos h3, h4]⟩

/-- The union of the parts of a manifold with the metric `T` is this manifold. -/
theorem isIdentification_union {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
    {U₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    (hU : U₁.IsUnion (𝓘(ℝ, ℝ).prod (𝓡 3)) U₂ j j') (h₁ : U₁.IsIdentification T j)
    (h₂ : U₂.IsIdentification T j') : hU.union.IsIdentification T (.refl M) := by
  refine MetricFrame.isIdentification_refl_iff.2 (funext₂ fun i p => ?_)
  rcases hU.union_target.ge (mem_univ p) with hp | hp
  · have h3 := hU.isIdentification_left.mfderiv_frame i _ (j.map_target hp)
    rw [h₁.mfderiv_frame i _ (j.map_target hp), j.right_inv hp] at h3
    exact h3.symm
  · have h3 := hU.isIdentification_right.mfderiv_frame i _ (j'.map_target hp)
    rw [h₂.mfderiv_frame i _ (j'.map_target hp), j'.right_inv hp] at h3
    exact h3.symm

/-- Spin-c structures on two parts which are isomorphic where the parts overlap are restrictions of
one on the whole. -/
theorem IsOverlap.exists_spincStructure [T2Space M] [SigmaCompactSpace M]
    (h : IsOverlap Φ Φ' g T j j') {S₁ : SpincStructure T₁} {S₂ : SpincStructure T₂} {f : L → ℂ}
    (hf : S₁.bundle.IsIso S₂.bundle (j.trans j'.symm) f) : ∃ S : SpincStructure T,
      (∃ g, S₁.bundle.IsIso S.bundle j g) ∧ ∃ g, S₂.bundle.IsIso S.bundle j' g := by
  obtain ⟨-, -, -, s, s', r, -, -, -, -, -, -, X, rfl, rfl⟩ := h.exists_longNeck
  have h1 := X.isNeckHalf_left.toIsIdentification
  have h2 := X.isNeckHalf_right.toIsIdentification
  have hU : S₁.frame.IsUnion (𝓘(ℝ, ℝ).prod (𝓡 3)) S₂.frame X.left X.right := by
    refine ⟨h1.contMDiffOn, h1.contMDiffOn_symm, h2.contMDiffOn, h2.contMDiffOn_symm, ?_,
      hf.toIsIdentification⟩
    rw [X.isNeckHalf_left.target_eq, X.isNeckHalf_right.target_eq]
    refine eq_univ_of_forall fun y => (lt_or_ge (X.time y) r).imp id fun hy => ?_
    show -X.time y < r
    exact neg_lt.2 ((neg_lt_self X.pos).trans_le hy)
  obtain ⟨S, f₁, f₂, hS, hS'⟩ := SpincBundle.exists_union hU hf
  exact ⟨⟨hU.union, isIdentification_union hU (S₁.isIdentification_frame h1.symm).symm
    (S₂.isIdentification_frame h2.symm).symm, S⟩, ⟨f₁, hS⟩, f₂, hS'⟩

end Overlap

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

instance (X : Bordism Y Y') : SigmaCompactSpace X.Space :=
  ⟨⟨fun m => {x | X.time x ≤ m}, fun m => X.isEndSystem.isCompact_le m,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (X.time x))⟩⟩

section Composite

variable {l : ℕ} {Y'' : Fin l → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'}
  {R : Bordism Y' Y''} {j : OpenPartialHomeomorph L.Space X.Space}
  {j' : OpenPartialHomeomorph R.Space X.Space} (h : X.IsComposite L R j j')
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
  (S₁ : L.Structure N N') (S₂ : R.Structure N' N'')
include h

/-- The data at the ends of a composite are those of the parts. -/
theorem IsComposite.exists_toSpincStructure_eq {S : SpincStructure X.frame} {g g'}
    (hg : S₁.bundle.IsIso S.bundle j g) (hg' : S₂.bundle.IsIso S.bundle j' g') :
    ∃ S' : X.Structure N N'', S'.toSpincStructure = S := by
  obtain ⟨a, a', c, s, s', r, b, hJ, -, -, hs, -⟩ := h.exists_longNeck
  refine ⟨⟨S, fun i => (S₁.incoming i).of_isIso hg fun p hp => ?_, fun i =>
    (S₂.outgoing i).of_isIso hg' fun p hp => ?_⟩, rfl⟩
  · have hp' : p ∈ (L.incoming i).map.source :=
      ((L.incoming i).mem_source_map p).2 (((X.incoming i).mem_source_map p).1 hp)
    refine ⟨hp', (hs.apply_left _ fun hx => ?_).1, h.incoming i p ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl i) (j := .inr k) (by simp))
        ((L.incoming i).map.map_source hp') hk
    · linarith [((X.incoming i).mem_source_map p).1 hp]
  · have hp' : p ∈ (R.outgoing i).map.source :=
      ((R.outgoing i).mem_source_map p).2 (((X.outgoing i).mem_source_map p).1 hp)
    refine ⟨hp', (hs.apply_right _ fun hx => ?_).1, h.outgoing i p ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (R.isEndSystem.disjoint (i := .inr i) (j := .inl k) (by simp))
        ((R.outgoing i).map.map_source hp') hk
    · linarith [((X.outgoing i).mem_source_map p).1 hp]

/-- **Structures on the parts of a composite** with the same data at the common ends are the
restrictions of one. -/
theorem IsComposite.exists_structure : ∃ S : X.Structure N N'', S.IsComposedOf S₁ S₂ j j' := by
  obtain ⟨f, hf⟩ := h.exists_isIso (S₁ := S₁.toSpincStructure) (S₂ := S₂.toSpincStructure) <| by
    intro k
    obtain ⟨hv, h0, f, hf⟩ := S₁.outgoing k
    obtain ⟨_, _, f', hf'⟩ := S₂.incoming k
    refine ⟨_, cylinderSpinors _ hv h0, ⟨f, hf⟩, fun c => ⟨1, .of_isIdentification
      ((sliceSpinors _ hv h0).toMetricBundle.isIdentification_translate c)⟩, f',
        hf'.mono (fun p hp => hp.2) fun _ _ => rfl⟩
  obtain ⟨S, ⟨g, hg⟩, g', hg'⟩ := h.exists_spincStructure hf
  obtain ⟨S, rfl⟩ := h.exists_toSpincStructure_eq S₁ S₂ hg hg'
  exact ⟨S, ⟨g, hg⟩, g', hg'⟩

end Composite

section Closure

variable {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  (h : X.IsClosure L R j j') {D D' : K.FloerData} {N : ∀ i, (Y i).FloerData}
  {N' : ∀ i, (Y' i).FloerData} (S₁ : L.Structure (consData D N) (consData D' N'))
include h

/-- The data at the ends are those which are not at the ends that are joined. -/
theorem IsClosure.exists_toSpincStructure_eq {S : SpincStructure X.frame} {g}
    (hg : S₁.bundle.IsIso S.bundle j g) : ∃ S' : X.Structure N N', S'.toSpincStructure = S := by
  obtain ⟨a, a', c, s, s', r, b, hJ, -, -, hs, -⟩ := h.exists_longNeck
  refine ⟨⟨S, fun i => (S₁.incoming i.succ).of_isIso hg fun p hp => ?_, fun i =>
    (S₁.outgoing i.succ).of_isIso hg fun p hp => ?_⟩, rfl⟩
  · have hp' : p ∈ (L.incoming i.succ).map.source :=
      ((L.incoming i.succ).mem_source_map p).2 (((X.incoming i).mem_source_map p).1 hp)
    refine ⟨hp', (hs.apply_left _ fun hx => ?_).1, h.incoming i p ?_⟩
    · obtain ⟨_ | _, hk⟩ := mem_iUnion.1 hx
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl i.succ) (j := .inl 0) (by simp))
          ((L.incoming i.succ).map.map_source hp') hk
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inl i.succ) (j := .inr 0) (by simp))
          ((L.incoming i.succ).map.map_source hp') hk
    · linarith [((X.incoming i).mem_source_map p).1 hp]
  · have hp' : p ∈ (L.outgoing i.succ).map.source :=
      ((L.outgoing i.succ).mem_source_map p).2 (((X.outgoing i).mem_source_map p).1 hp)
    refine ⟨hp', (hs.apply_left _ fun hx => ?_).1, h.outgoing i p ?_⟩
    · obtain ⟨_ | _, hk⟩ := mem_iUnion.1 hx
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inr i.succ) (j := .inl 0) (by simp))
          ((L.outgoing i.succ).map.map_source hp') hk
      · exact disjoint_left.1 (L.isEndSystem.disjoint (i := .inr i.succ) (j := .inr 0) (by simp))
          ((L.outgoing i.succ).map.map_source hp') hk
    · linarith [((X.outgoing i).mem_source_map p).1 hp]

/-- **Structures on a bordism and on one which joins two of its ends** are the restrictions of one
on the result. -/
theorem IsClosure.exists_structure (S₂ : R.Structure (fun _ => D') fun _ => D) :
    ∃ S : X.Structure N N', S.IsComposedOf S₁ S₂ j j' := by
  have h1 {D : K.FloerData} (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, D.field y⟩ : TangentBundle (𝓡 3) K.Slice)) (h0 : ∀ y, D.field y ≠ 0) (c : ℝ) :
      (cylinderSpinors K.isLocalFrameOn hv h0).IsIso (cylinderSpinors K.isLocalFrameOn hv h0)
        (translate K.Slice c) 1 := .of_isIdentification
    ((sliceSpinors K.isLocalFrameOn hv h0).toMetricBundle.isIdentification_translate c)
  obtain ⟨f, hf⟩ := h.exists_isIso (S₁ := S₁.toSpincStructure) (S₂ := S₂.toSpincStructure) <| by
    rintro (_ | _)
    · obtain ⟨hv, h0, f, hf⟩ := S₁.incoming 0
      obtain ⟨_, _, f', hf'⟩ := S₂.outgoing 0
      exact ⟨_, cylinderSpinors _ hv h0, ⟨f, hf⟩, fun c => ⟨1, h1 hv h0 c⟩, f',
        hf'.mono (fun p hp => hp.2) fun _ _ => rfl⟩
    · obtain ⟨hv, h0, f, hf⟩ := S₁.outgoing 0
      obtain ⟨_, _, f', hf'⟩ := S₂.incoming 0
      exact ⟨_, cylinderSpinors _ hv h0, ⟨f, hf⟩, fun c => ⟨1, h1 hv h0 c⟩, f',
        hf'.mono (fun p hp => hp.2) fun _ _ => rfl⟩
  obtain ⟨S, ⟨g, hg⟩, g', hg'⟩ := h.exists_spincStructure hf
  obtain ⟨S, rfl⟩ := h.exists_toSpincStructure_eq S₁ hg
  exact ⟨S, ⟨g, hg⟩, g', hg'⟩

end Closure

end Bordism

end FurtherProofs.MonopoleKnot
