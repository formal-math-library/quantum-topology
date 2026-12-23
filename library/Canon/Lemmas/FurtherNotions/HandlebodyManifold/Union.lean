/-
The 4-manifold of a relative 2-handlebody that consists of two others.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Append
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoHandles

/-!
# Relative 2-handlebodies with two parts

Let two relative 2-handlebodies be carried into a third one, by embeddings of space with disjoint
images, so that their framed links make up that of the third one.  Then its total space consists of
the total spaces of the two parts, as disjoint open subsets, and of what the 1-handles of the third
handlebody have besides those of the parts.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.IsUnion`
* `FurtherNotions.RelativeHandlebody.Handlebody.IsUnion.tubes`: the half tubes of the two parts.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsUnion.exists_maps`: this description.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsUnion.exists_isTotalSpace`: given total spaces of the
  parts, the handlebody has a total space of this kind.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t s' t' u v : ℕ} {W : Handlebody s t} {W' : Handlebody s' t'} {Z : Handlebody u v}
  {φ φ' : Space → Space}

/-- The handlebody `Z` consists of `W` and `W'`, carried to disjoint parts of it by the embeddings
`φ` and `φ'` of space, and perhaps of further 1-handles. -/
structure IsUnion (W : Handlebody s t) (W' : Handlebody s' t') (Z : Handlebody u v)
    (φ φ' : Space → Space) : Prop where
  body : W.region.IsBodyEmbedding Z.region φ
  body' : W'.region.IsBodyEmbedding Z.region φ'
  front : W.region.IsEmbedding Z.region φ
  front' : W'.region.IsEmbedding Z.region φ'
  disjoint : Disjoint (range body.map) (range body'.map)
  link_eq : (Z.link : Set Z.region.Front) = front.map '' W.link ∪ front'.map '' W'.link

namespace IsUnion

variable (H : IsUnion W W' Z φ φ')

/-- What the 1-handles of `Z` have besides those of the two parts. -/
def rest : Set Z.region.Body :=
  (range H.body.map ∪ range H.body'.map)ᶜ

/-- The half tubes of the two parts. -/
def tubes {n n' : ℕ} (T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body)
    (T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body) :
    Fin (n + n') → Circle × EuclideanHalfSpace 3 → Z.region.Body :=
  Fin.append (fun i => H.body.map ∘ T i) fun i => H.body'.map ∘ T' i

variable {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {oY : Manifold.Orientation (𝓡∂ 4) Y} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
  {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} {k : Z.region.Body → Y}
  {l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- The half tubes of the two parts together are a family of half tubes. -/
theorem isHalfTubeFamily_tubes (hT : IsHalfTubeFamily T) (hT' : IsHalfTubeFamily T') :
    IsHalfTubeFamily (H.tubes T T') :=
  hT.append hT' H.body.isLocalDiffeomorph_map H.body.injective_map H.body'.isLocalDiffeomorph_map
    H.body'.injective_map H.disjoint

/-- The framed link consists of the bands of the half tubes. -/
theorem frontFace_image_link
    (hT : W.region.frontFace '' W.link =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x})
    (hT' : W'.region.frontFace '' W'.link =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T' i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x}) :
    Z.region.frontFace '' Z.link =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, H.tubes T T' i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} := by
  have h3 : Z.region.frontFace '' (H.front.map '' W.link) =
      H.body.map '' (W.region.frontFace '' W.link) := by
    simp only [image_image, H.body.map_frontFace H.front]
  have h4 : Z.region.frontFace '' (H.front'.map '' W'.link) =
      H.body'.map '' (W'.region.frontFace '' W'.link) := by
    simp only [image_image, H.body'.map_frontFace H.front']
  rw [H.link_eq, image_union, h3, h4, hT, hT']
  ext x
  constructor
  · rintro (⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩)
    · exact ⟨Fin.castAdd n' i, u, r, hr, by rw [tubes, Fin.append_left]; rfl⟩
    · exact ⟨Fin.natAdd n i, u, r, hr, by rw [tubes, Fin.append_right]; rfl⟩
  · rintro ⟨i, u, r, hr, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨_, ⟨i, u, r, hr, rfl⟩, by rw [tubes, Fin.append_left]; rfl⟩
    · exact Or.inr ⟨_, ⟨i, u, r, hr, rfl⟩, by rw [tubes, Fin.append_right]; rfl⟩

/-- **The total space of a handlebody with two parts** contains the total spaces of the parts as
disjoint open subsets, by extensions of the maps of the 1-handles.  When the rest is thin, it is the
frontier of each of them. -/
theorem exists_maps (hW : W.IsTotalSpace o T f h) (hW' : W'.IsTotalSpace o' T' f' h')
    (hY : Z.IsTotalSpace oY (H.tubes T T') k l) (hthin : H.rest ⊆ closure (range H.body.map))
    (hthin' : H.rest ⊆ closure (range H.body'.map)) :
    ∃ (g : X → Y) (g' : X' → Y),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧ o.Preserves oY g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ Injective g' ∧ o'.Preserves oY g' ∧
      (∀ b ∉ attachingCircles T, g (f b) = k (H.body.map b)) ∧
      (∀ b ∉ attachingCircles T', g' (f' b) = k (H.body'.map b)) ∧
      Disjoint (range g) (range g') ∧ (range g ∪ range g')ᶜ = k '' H.rest ∧
      frontier (range g) = k '' H.rest ∧ frontier (range g') = k '' H.rest := by
  have hne : ∀ b b', H.body.map b ≠ H.body'.map b' := fun b b' e =>
    disjoint_left.1 H.disjoint ⟨b, rfl⟩ ⟨b', e.symm⟩
  obtain ⟨g, g', hg, hgi, hg', hgi', hgf, hgf', hgg, hc, hfr, hfr'⟩ :=
    hW.isTwoHandleAttachment.exists_maps_append hW.isHalfTubeFamily hW'.isHalfTubeFamily
      hW'.isTwoHandleAttachment H.body.isLocalDiffeomorph_map H.body.injective_map
      H.body'.isLocalDiffeomorph_map H.body'.injective_map H.disjoint hY.isTwoHandleAttachment
  refine ⟨g, g', hg, hgi, ?_, hg', hgi', ?_, hgf, hgf', hgg, hc, hfr hthin, hfr' hthin'⟩
  · refine IsTwoHandleAttachment.preserves hW.isHalfTubeFamily hW.isTwoHandleAttachment
      hY.isTwoHandleAttachment hW.preservesAt hY.preservesAt H.body.isLocalDiffeomorph_map
      H.body.preserves_map (fun b hb => ?_) hg hgf
    obtain ⟨b', hb', e⟩ | ⟨b', -, e⟩ := attachingCircles_append.le hb
    · exact H.body.injective_map e ▸ hb'
    · exact absurd e.symm (hne _ _)
  · refine IsTwoHandleAttachment.preserves hW'.isHalfTubeFamily hW'.isTwoHandleAttachment
      hY.isTwoHandleAttachment hW'.preservesAt hY.preservesAt H.body'.isLocalDiffeomorph_map
      H.body'.preserves_map (fun b hb => ?_) hg' hgf'
    obtain ⟨b', -, e⟩ | ⟨b', hb', e⟩ := attachingCircles_append.le hb
    · exact absurd e (hne _ _)
    · exact H.body'.injective_map e ▸ hb'

/-- There is a total space with the half tubes of the parts. -/
theorem exists_isTotalSpace (hW : W.IsTotalSpace o T f h) (hW' : W'.IsTotalSpace o' T' f' h') :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) ∞ Y) (_ : IsManifold (𝓡∂ 4) 1 Y) (_ : T2Space Y)
      (oY : Manifold.Orientation (𝓡∂ 4) Y) (k : Z.region.Body → Y)
      (l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y),
      Z.IsTotalSpace oY (H.tubes T T') k l := by
  have hT := H.isHalfTubeFamily_tubes hW.isHalfTubeFamily hW'.isHalfTubeFamily
  obtain ⟨Y, _, _, _, _, _, oY, k, l, hY, ho⟩ :=
    exists_isTwoHandleAttachment Z.region.bodyOrientation hT
  exact ⟨Y, _, _, ‹_›, ‹_›, ‹_›, oY, k, l, hT, H.frontFace_image_link hW.link_eq hW'.link_eq,
    hY, ho⟩

end IsUnion

end FurtherNotions.RelativeHandlebody.Handlebody

end
