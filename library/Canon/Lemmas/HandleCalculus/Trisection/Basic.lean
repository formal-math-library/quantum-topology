/-
Elementary topology of trisections.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# Elementary topology of trisections

The pieces of a trisection are compact with disjoint interiors. The map of the model onto a piece
carries the boundary of the model onto the two faces of the piece, and these two faces make up the
frontier of the piece.

## Main results

* `HandleCalculus.IsTrisection.isCompact_piece`.
* `HandleCalculus.IsTrisection.disjoint_interior`.
* `HandleCalculus.IsTrisection.frontier_piece`: the frontier of a piece is its two faces.
* `HandleCalculus.IsTrisection.mem_frontier_model_iff`: the boundary of the model goes to the
  faces.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

omit [T2Space M] in
/-- A smooth map of an open subset of three-space into a four-manifold carries every subset onto
a set without interior. -/
theorem interior_image_eq_empty {h : EuclideanSpace ℝ (Fin 3) → M}
    {U A : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hh : ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U)
    (hA : A ⊆ U) : interior (h '' A) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  let χ := chartAt (EuclideanSpace ℝ (Fin 4)) y
  let W : Set (EuclideanSpace ℝ (Fin 3)) := U ∩ h ⁻¹' χ.source
  have hW : IsOpen W := hh.continuousOn.isOpen_inter_preimage hU χ.open_source
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1 (χ ∘ h) W :=
    ((contMDiffOn_chart (n := (∞ : WithTop ℕ∞))).comp (hh.mono inter_subset_left)
      inter_subset_right).of_le (by simp)
  have hd := Manifold.dense_compl_image_of_contMDiffOn hW hf (by simp)
  have hopen : IsOpen (χ '' (χ.source ∩ interior (h '' A))) :=
    χ.isOpen_image_source_inter isOpen_interior
  obtain ⟨z, ⟨x, ⟨hxs, hxi⟩, rfl⟩, hz⟩ :=
    hd.inter_open_nonempty _ hopen ⟨χ y, y, ⟨mem_chart_source _ y, hy⟩, rfl⟩
  obtain ⟨p, hp, rfl⟩ := interior_subset hxi
  exact hz ⟨p, ⟨hA hp, hxs⟩, rfl⟩

/-- The model lies in the closure of its interior. -/
theorem Model.subset_closure_interior (n : ℕ) :
    Trisection.model n ⊆ closure (interior (Trisection.model n)) := by
  intro q hq
  by_contra hcl
  have h0 : Model.height n q = 0 :=
    le_antisymm (Model.mem_model_iff.1 hq) (not_lt.1 fun hlt => hcl (subset_closure (by
      rw [Model.interior_model]; exact hlt)))
  refine Model.fderiv_height_ne_zero h0 (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
  rw [h0]
  refine not_lt.1 fun hlt => hx (subset_closure ?_)
  rw [Model.interior_model]
  exact hlt

private theorem fin_three_eq : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

private theorem fin_three_ne : ∀ c : Fin 3, c ≠ c + 1 ∧ c ≠ c + 2 := by decide

private theorem fin_three_pair : ∀ c d : Fin 3, c ≠ d → d = c + 2 ∨ c = d + 2 := by decide

namespace IsTrisection

omit [T2Space M] in
/-- The pieces are compact. -/
theorem isCompact_piece (h : IsTrisection g k T) (c : Fin 3) : IsCompact (T c) := by
  obtain ⟨f, hf, -, he, -, -⟩ := h.piece c
  exact he ▸ (Model.isCompact_model _).image_of_continuousOn hf

/-- The pieces are closed. -/
theorem isClosed_piece (h : IsTrisection g k T) (c : Fin 3) : IsClosed (T c) :=
  (h.isCompact_piece c).isClosed

omit [T2Space M] in
/-- A manifold with a trisection is compact. -/
theorem compactSpace (h : IsTrisection g k T) : CompactSpace M :=
  isCompact_univ_iff.1 (h.iUnion_eq ▸ isCompact_iUnion h.isCompact_piece)

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A point of the model over the triple intersection is on the boundary of the model. -/
theorem mem_frontier_of_mem_surface {c : Fin 3} {f : EuclideanSpace ℝ (Fin 4) → M}
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model (k c))
    (hfq : f q ∈ ⋂ c', T c') : q ∈ frontier (Trisection.model (k c)) := by
  obtain ⟨a, φ, ha, -, ha0, hpre, -, -⟩ := hcorner q hq hfq
  refine ⟨subset_closure hq, fun hi => ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ a ⁻¹' interior (Trisection.model (k c)) := by
    show a 0 ∈ interior (Trisection.model (k c))
    rwa [ha0]
  rw [ha.isOpenMap.preimage_interior_eq_interior_preimage ha.continuous, hpre,
    mem_interior_iff_mem_nhds] at h0
  have ht : Tendsto (fun t : ℝ => t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (𝓝[<] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul _ _)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, htmem, htneg⟩ := ((ht.eventually h0).and self_mem_nhdsWithin).exists
  have htmem' : 0 ≤ t := by simpa using htmem
  exact (lt_irrefl t) ((mem_Iio.1 htneg).trans_le htmem')

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The map of the model carries its interior into the interior of the piece. -/
theorem image_interior_subset {c : Fin 3} {f : EuclideanSpace ℝ (Fin 4) → M}
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
    (he : f '' Trisection.model (k c) = T c)
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)) :
    f '' interior (Trisection.model (k c)) ⊆ interior (T c) := by
  rintro _ ⟨q, hq, rfl⟩
  have hne : f q ∉ ⋂ c', T c' := fun hs =>
    (mem_frontier_of_mem_surface hcorner (interior_subset hq) hs).2 hq
  obtain ⟨Φ, hqΦ, heq⟩ := hfl ⟨q, interior_subset hq, hne⟩
  have hopen : IsOpen (Φ '' (Φ.source ∩ interior (Trisection.model (k c)))) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter isOpen_interior) inter_subset_left
  refine interior_maximal ?_ hopen ⟨q, ⟨hqΦ, hq⟩, (heq hqΦ).symm⟩
  rintro _ ⟨p, ⟨hp, hpi⟩, rfl⟩
  exact he ▸ ⟨p, interior_subset hpi, heq hp⟩

omit [T2Space M] in
/-- Each piece lies in the closure of its interior. -/
theorem subset_closure_interior (h : IsTrisection g k T) (c : Fin 3) :
    T c ⊆ closure (interior (T c)) := by
  obtain ⟨f, hf, -, he, hfl, hcorner⟩ := h.piece c
  have hsub : closure (interior (Trisection.model (k c))) ⊆ Trisection.model (k c) :=
    closure_minimal interior_subset (Model.isClosed_model _)
  calc T c = f '' Trisection.model (k c) := he.symm
    _ ⊆ f '' closure (interior (Trisection.model (k c))) :=
        image_mono (Model.subset_closure_interior _)
    _ ⊆ closure (f '' interior (Trisection.model (k c))) := (hf.mono hsub).image_closure
    _ ⊆ closure (interior (T c)) := closure_mono (image_interior_subset hfl he hcorner)

omit [T2Space M] in
/-- The face shared by two different pieces has no interior. -/
theorem interior_inter_eq_empty (h : IsTrisection g k T) {c d : Fin 3} (hcd : c ≠ d) :
    interior (T c ∩ T d) = ∅ := by
  obtain ⟨e, he⟩ : ∃ e : Fin 3, T c ∩ T d = T (e + 2) ∩ T e := by
    rcases fin_three_pair c d hcd with rfl | rfl
    · exact ⟨c, inter_comm _ _⟩
    · exact ⟨d, rfl⟩
  obtain ⟨h', U, hU, hsub, hh, -, -, himg, -⟩ := h.inter e
  rw [he, ← himg]
  exact interior_image_eq_empty hU hh hsub

omit [T2Space M] in
/-- The interior of a piece meets no other piece. -/
theorem disjoint_interior (h : IsTrisection g k T) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (interior (T c)) (T d) := by
  refine disjoint_left.2 fun x hx hxd => ?_
  obtain ⟨y, hyc, hyd⟩ := mem_closure_iff.1 (h.subset_closure_interior d hxd) _ isOpen_interior hx
  have : y ∈ interior (T c ∩ T d) := by rw [interior_inter]; exact ⟨hyc, hyd⟩
  rw [h.interior_inter_eq_empty hcd] at this
  exact this

/-- The frontier of a piece consists of its two faces. -/
theorem frontier_piece (h : IsTrisection g k T) (c : Fin 3) :
    frontier (T c) = T c ∩ (T (c + 1) ∪ T (c + 2)) := by
  have hcov : ∀ x, x ∈ T c ∨ x ∈ T (c + 1) ∨ x ∈ T (c + 2) := fun x => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ x))
    rcases fin_three_eq c d with rfl | rfl | rfl
    exacts [Or.inl hd, Or.inr (Or.inl hd), Or.inr (Or.inr hd)]
  obtain ⟨h1, h2⟩ := fin_three_ne c
  rw [(h.isClosed_piece c).frontier_eq]
  refine subset_antisymm (fun x hx => ⟨hx.1, by_contra fun hn => hx.2 ?_⟩) fun x hx =>
    ⟨hx.1, fun hi => hx.2.elim (disjoint_left.1 (h.disjoint_interior h1) hi)
      (disjoint_left.1 (h.disjoint_interior h2) hi)⟩
  refine interior_maximal (fun y hy => (hcov y).resolve_right hy)
    ((h.isClosed_piece _).union (h.isClosed_piece _)).isOpen_compl hn

/-- A point of the model is on its boundary exactly when it goes to a face. -/
theorem mem_frontier_model_iff (h : IsTrisection g k T) {c : Fin 3}
    {f : EuclideanSpace ℝ (Fin 4) → M}
    (hfs : ContinuousOn f (Trisection.model (k c))) (hf : InjOn f (Trisection.model (k c)))
    (he : f '' Trisection.model (k c) = T c)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model (k c)) :
    q ∈ frontier (Trisection.model (k c)) ↔ f q ∈ T (c + 1) ∪ T (c + 2) := by
  have hfc : f q ∈ T c := he ▸ mem_image_of_mem f hq
  have hiff : f q ∈ T (c + 1) ∪ T (c + 2) ↔ f q ∈ frontier (T c) := by
    rw [h.frontier_piece c]; exact (and_iff_right hfc).symm
  rw [hiff]
  refine ⟨fun hfr => ⟨subset_closure hfc, fun hi => ?_⟩, fun hfr =>
    ⟨subset_closure hq, fun hi => hfr.2 (image_interior_subset hfl he hcorner ⟨q, hi, rfl⟩)⟩⟩
  have hne : f q ∉ ⋂ c', T c' := fun hs =>
    disjoint_left.1 (h.disjoint_interior (fin_three_ne c).1) hi
      (mem_iInter.1 hs (c + 1))
  obtain ⟨Φ, hqΦ, heq⟩ := hfl ⟨q, hq, hne⟩
  -- near the point everything goes into the piece, so comes from the model
  have hC : IsCompact (f '' (Trisection.model (k c) \ Φ.source)) :=
    ((Model.isCompact_model _).diff Φ.open_source).image_of_continuousOn (hfs.mono sdiff_subset)
  have hqC : f q ∉ f '' (Trisection.model (k c) \ Φ.source) := by
    rintro ⟨p, ⟨hp, hpV⟩, hpq⟩
    exact hpV (hf hp hq hpq ▸ hqΦ)
  refine hfr.2 (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [Φ.open_source.mem_nhds hqΦ,
    (hfl ⟨q, hq, hne⟩).contMDiffAt.continuousAt.preimage_mem_nhds
      ((isOpen_interior.inter hC.isClosed.isOpen_compl).mem_nhds ⟨hi, hqC⟩)] with p hp hpi
  obtain ⟨p', hp', hpp⟩ : f p ∈ f '' Trisection.model (k c) := he ▸ interior_subset hpi.1
  have hp'V : p' ∈ Φ.source := by_contra fun hn => hpi.2 ⟨p', ⟨hp', hn⟩, hpp⟩
  rwa [Φ.toPartialEquiv.injOn hp hp'V ((heq hp).symm.trans (hpp.symm.trans (heq hp'V)))]

end IsTrisection

end HandleCalculus
