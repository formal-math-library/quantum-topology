import Canon.Lemmas.LanglandsTheory.SegalLocal.Insertion
import Canon.Lemmas.LanglandsTheory.SegalLocal.PartBundles
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms

/-!
# The frames of the cuts of a part

Let a frame be given on the disc punctured at the labels of a part, glued to the part where all
its labels are punctured.  Then every node around all labels of the part gives a frame, with the
bundle of the part put in.  Restrictions of the part are restrictions of these frames, and so
frames at two cuts agree off the labels where the lifted cuts differ.

## Main definitions

* `LanglandsTheory.partFrame`, `LanglandsTheory.toFrame`, `LanglandsTheory.topFrame`

## Main results

* `LanglandsTheory.exists_partFrame_restriction`, `LanglandsTheory.agreeOn_partFrame`
* `LanglandsTheory.agreeOn_of_toFrame`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

open Hecke (topNode)

/-- An input reaching a label of a part has one over it reaching that label in the whole. -/
theorem exists_over_reaches {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    {b : Fin ρ'.src.index.card} (hb : b ∈ heckeInputs ρ') {i : Label ρ'} (h : Reaches ρ' b i) :
    ∃ a, a ∈ inputsBelow f ∧ f.pre.index a = some b ∧ Reaches ρ a (labelMap f i) := by
  obtain ⟨h', l', rfl⟩ := h
  obtain ⟨a, ha, l, hk, rfl⟩ := f.pre.exists_eq_label b hb.1 l'
  have hbel : a ∈ inputsBelow f := ⟨hk, b, trivial, ha, h'⟩
  exact ⟨a, hbel, ha, (inputsBelow_subset hbel).2, l, label_eq ha h' _ l⟩

/-- Over a part a lifted node has the inputs over those of the node. -/
theorem mem_lift_iff {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'} (n : ChainNode ρ')
    {a : Fin ρ.src.index.card} {b : Fin ρ'.src.index.card} (ha : a ∈ inputsBelow f)
    (hab : f.pre.index a = some b) : a ∈ (n.lift f).inputs ↔ b ∈ n.inputs := by
  refine ⟨?_, fun h => Or.inl ⟨ha.1, b, h, hab, (n.inputs_subset h).2⟩⟩
  rintro (⟨-, b', hb', hab', -⟩ | ⟨h, -⟩)
  · rwa [Option.some_injective _ (hab.symm.trans hab')]
  · exact absurd ha h

/-- Labels where nodes of a part differ go to labels where their lifts differ. -/
theorem changedLabels_subset_lift {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (n n' : ChainNode ρ') :
    changedLabels n n' ⊆ labelMap f ⁻¹' changedLabels (n.lift f) (n'.lift f) := by
  rintro i ⟨b, hb, hi⟩
  have hb' : b ∈ heckeInputs ρ' := by
    by_contra h
    exact hb ⟨fun e => absurd (n.inputs_subset e) h, fun e => absurd (n'.inputs_subset e) h⟩
  obtain ⟨a, ha, hab, hr⟩ := exists_over_reaches f hb' hi
  exact ⟨a, fun e => hb ((mem_lift_iff n ha hab).symm.trans (e.trans (mem_lift_iff n' ha hab))),
    hr⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}

section TopNode

variable [IsProper X.hom] {B : ChainPoint.{u, w} X (hopfGroup k H)} {f : ρ ⟶ B.operation} {φ : R ⟶ B.algebra} [IsIso φ]
  {hp : ∀ i, B.points i = testHom φ ≫ x (labelMap f i)} {Q : Set (Label ρ)}
  {hQ : Set.range (labelMap f) = Q} {hB : (colour B.operation).isHecke = true}

/-- Every label of the part goes to one of its labels. -/
theorem le_topPart (hQ : Set.range (labelMap f) = Q)
    (hB : (colour B.operation).isHecke = true) (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    aroundAll m (labelMap f ⁻¹' J) ≤ aroundAll (topNode hB) (labelMap f ⁻¹' Q) :=
  aroundAll_preimage_le f h fun j _ => hQ ▸ Set.mem_range_self j

variable (hp hQ hB) in
/-- The map is the restriction of the part. -/
def IsTopPunct (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q)
    (r : MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q)))
      (partBundle f φ hp hQ (topNode hB) (labels_subset_refl Q)) (partBundle f φ hp hQ m h)) : Prop :=
  (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)).hom ≫ r.hom =
    (B.restrict (le_topPart hQ hB m h)).hom ≫ (fromPart f φ hp hQ m h).hom

/-- The bundle where all labels are punctured restricts to that of every node. -/
theorem exists_topPunct (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    ∃ r, IsTopPunct hp hQ hB m h r :=
  exists_partRestrict f φ hp hQ h h (labels_subset_refl Q) (le_topPart hQ hB m h)

/-- The bundle put in at a node as a restriction of that where all labels are punctured. -/
def topPunct (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q)))
      (partBundle f φ hp hQ (topNode hB) (labels_subset_refl Q)) (partBundle f φ hp hQ m h) :=
  (exists_topPunct (hp := hp) (hQ := hQ) (hB := hB) m h).choose

/-- It is that restriction. -/
theorem isTopPunct_topPunct (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    IsTopPunct hp hQ hB m h (topPunct (hp := hp) (hQ := hQ) (hB := hB) m h) :=
  (exists_topPunct (hp := hp) (hQ := hQ) (hB := hB) m h).choose_spec

/-- It is the restriction of the part. -/
theorem fromPart_topPunct (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)).hom ≫
        (topPunct (hp := hp) (hQ := hQ) (hB := hB) m h).hom =
      (B.restrict (le_topPart hQ hB m h)).hom ≫ (fromPart f φ hp hQ m h).hom :=
  isTopPunct_topPunct m h

end TopNode

variable [IsSmoothProjectiveCurve X.hom] {B : ChainPoint.{u, w} X (hopfGroup k H)}
  {f : ρ ⟶ B.operation} {φ : R ⟶ B.algebra} [IsIso φ]
  {hp : ∀ i, B.points i = testHom φ ≫ x (labelMap f i)} {Q : Set (Label ρ)}
  {hQ : Set.range (labelMap f) = Q} {hB : (colour B.operation).isHecke = true}
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {B₀ : Frame T Q}
  (eP : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q)))
    (partBundle f φ hp hQ (topNode hB) (labels_subset_refl Q)) B₀.bundle)
  [IsAlgClosed k] [Algebra.FinitePresentation k H]

/-- The frame of a node of the part. -/
def partFrame (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) : Frame T J :=
  (exists_inserted eP (topPunct (hB := hB) m h)).choose

/-- The bundle put in maps to the frame. -/
def innerMap (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    MapOver (functionsTestHom X (innerHom x h)) (partBundle f φ hp hQ m h)
      (partFrame eP m h).bundle :=
  (exists_inserted eP (topPunct (hB := hB) m h)).choose_spec.choose

/-- The frame is made with that bundle. -/
theorem isInserted_partFrame (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    IsInserted eP (topPunct (hB := hB) m h) (partFrame eP m h) (innerMap eP m h) :=
  (exists_inserted eP (topPunct (hB := hB) m h)).choose_spec.choose_spec

include hp hQ in
omit [IsIso φ] [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- The map of discs from that of a frame to that of the node of the part. -/
def frameHom (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    labelsDisc x J ⟶ (aroundAll m (labelMap f ⁻¹' J)).disc B.points :=
  innerHom x h ≫ partHom f φ hp hQ m h

/-- **The bundle of the part at a node to its frame.** -/
def toFrame (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    MapOver (functionsTestHom X (frameHom (φ := φ) (hp := hp) (hQ := hQ) m h))
      (B.torsor (aroundAll m (labelMap f ⁻¹' J))) (partFrame eP m h).bundle :=
  (fromPart f φ hp hQ m h).compOver (innerMap eP m h)
    (ChainPoint.functionsTestHom_comp _ _ _ rfl)

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- The bundle of the part where all labels are punctured to the given frame. -/
def topFrame : MapOver (functionsTestHom X (frameHom (φ := φ) (hp := hp) (hQ := hQ)
      (topNode hB) (labels_subset_refl Q)))
    (B.torsor (aroundAll (topNode hB) (labelMap f ⁻¹' Q))) B₀.bundle :=
  (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)).compOver eP
    (ChainPoint.functionsTestHom_comp _ _ _ rfl)

/-- The map to the frame goes through the bundle put in. -/
theorem toFrame_hom (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    (toFrame eP m h).hom = (fromPart f φ hp hQ m h).hom ≫ (innerMap eP m h).hom :=
  rfl

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- The map to the given frame goes through the gluing. -/
theorem topFrame_hom :
    (topFrame eP).hom = (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)).hom ≫ eP.hom :=
  rfl

/-- The frame restricts to the given one, as the part to its node where all labels are
punctured. -/
theorem exists_outer (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    ∃ m₁ : MapOver (functionsTestHom X (labelsHom x h)) B₀.bundle (partFrame eP m h).bundle,
      B₀.toBundle.hom ≫ m₁.hom = (partFrame eP m h).toBundle.hom ∧
      (topFrame eP).hom ≫ m₁.hom =
        (B.restrict (le_topPart hQ hB m h)).hom ≫ (toFrame eP m h).hom := by
  obtain ⟨m₁, h₁, h₂⟩ := isInserted_partFrame eP m h
  refine ⟨m₁, h₁, ?_⟩
  rw [toFrame_hom, topFrame_hom, Category.assoc, h₂, ← Category.assoc, fromPart_topPunct, Category.assoc]

/-- The frame restricts to the given one. -/
theorem restricts_outer (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q) :
    (partFrame eP m h).Restricts B₀ :=
  (isInserted_partFrame eP m h).restricts_outer

/-- **Restrictions of the part are restrictions of the frames.** -/
theorem exists_partFrame_restriction {m m' : ChainNode B.operation} {J J' : Set (Label ρ)}
    (hJ : J ⊆ J') (h₀ : J ⊆ Q) (h' : J' ⊆ Q)
    (hle : aroundAll m (labelMap f ⁻¹' J) ≤ aroundAll m' (labelMap f ⁻¹' J')) :
    ∃ r : MapOver (functionsTestHom X (labelsHom x hJ)) (partFrame eP m' h').bundle
        (partFrame eP m h₀).bundle,
      (partFrame eP m' h').toBundle.hom ≫ r.hom = (partFrame eP m h₀).toBundle.hom ∧
      (toFrame eP m' h').hom ≫ r.hom =
        (B.restrict hle).hom ≫ (toFrame eP m h₀).hom := by
  obtain ⟨r, hr⟩ := exists_partRestrict f φ hp hQ hJ h₀ h' hle
  have hr' : (topPunct (hp := hp) (hQ := hQ) (hB := hB) m' h').hom ≫ r.hom =
      (topPunct (hp := hp) (hQ := hQ) (hB := hB) m h₀).hom := by
    have := isIso_partHom f φ hp hQ (topNode hB) (labels_subset_refl Q)
    refine hom_ext_of_iso (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)) ?_
    rw [← Category.assoc, fromPart_topPunct, Category.assoc, hr, ← Category.assoc,
      B.restrict_trans, fromPart_topPunct]
  obtain ⟨s, hs, hs'⟩ := (isInserted_partFrame eP m h₀).exists_restriction
    (isInserted_partFrame eP m' h') r hr'
  refine ⟨s, hs, ?_⟩
  rw [toFrame_hom, toFrame_hom, Category.assoc, hs', ← Category.assoc, hr, Category.assoc]

/-- **Frames at two cuts of the part agree off the labels where the lifted cuts differ.** -/
theorem agreeOn_partFrame (m m' : ChainNode B.operation) :
    (partFrame eP m (Set.empty_subset Q)).AgreeOn (changedLabels (m.lift f) (m'.lift f))
      (partFrame eP m' (Set.empty_subset Q)) := by
  have hJ : labelMap f '' changedLabels m m' ⊆ Q :=
    hQ ▸ Set.image_subset_range _ _
  have h₁ : aroundAll m (labelMap f ⁻¹' ∅) ≤
      aroundAll m' (labelMap f ⁻¹' (labelMap f '' changedLabels m m')) :=
    aroundAll_preimage_le f (Set.empty_subset _) fun j hj => ⟨j, hj, rfl⟩
  have h₂ : aroundAll m' (labelMap f ⁻¹' ∅) ≤
      aroundAll m' (labelMap f ⁻¹' (labelMap f '' changedLabels m m')) :=
    aroundAll_preimage_le f (Set.empty_subset _) fun _ ⟨_, ha, _⟩ => absurd Iff.rfl ha
  obtain ⟨r₁, e₁, -⟩ := exists_partFrame_restriction eP (Set.empty_subset _) (Set.empty_subset Q) hJ h₁
  obtain ⟨r₂, e₂, -⟩ := exists_partFrame_restriction eP (Set.empty_subset _) (Set.empty_subset Q) hJ h₂
  refine Frame.AgreeOn.mono ⟨_, ⟨_, r₁, e₁⟩, ⟨_, r₂, e₂⟩⟩ ?_
  rintro _ ⟨i, hi, rfl⟩
  exact changedLabels_subset_lift f m m' hi

/-- **A frame to which the part maps compatibly with the given one is the frame of the node.** -/
theorem agreeOn_of_toFrame (m : ChainNode B.operation) {J : Set (Label ρ)} (h : J ⊆ Q)
    (F : Frame T J) (m₁ : MapOver (functionsTestHom X (labelsHom x h)) B₀.bundle F.bundle)
    (t : MapOver (functionsTestHom X (frameHom (φ := φ) (hp := hp) (hQ := hQ) m h))
      (B.torsor (aroundAll m (labelMap f ⁻¹' J))) F.bundle)
    (h₁ : B₀.toBundle.hom ≫ m₁.hom = F.toBundle.hom)
    (h₂ : (topFrame eP).hom ≫ m₁.hom =
      (B.restrict (le_topPart hQ hB m h)).hom ≫ t.hom) :
    F.AgreeOn J (partFrame eP m h) := by
  have := isIso_partHom f φ hp hQ m h
  obtain ⟨b₀, hb⟩ := exists_mapOver_factor (fromPart f φ hp hQ m h) t
    (ChainPoint.functionsTestHom_comp (innerHom x h) (partHom f φ hp hQ m h)
      (frameHom (φ := φ) (hp := hp) (hQ := hQ) m h) rfl)
  have w : eP.hom ≫ m₁.hom = (topPunct (hp := hp) (hQ := hQ) (hB := hB) m h).hom ≫ b₀.hom := by
    have := isIso_partHom f φ hp hQ (topNode hB) (labels_subset_refl Q)
    refine hom_ext_of_iso (fromPart f φ hp hQ (topNode hB) (labels_subset_refl Q)) ?_
    rw [← Category.assoc, ← topFrame_hom]
    refine h₂.trans ?_
    rw [← Category.assoc, fromPart_topPunct, Category.assoc, hb]
  obtain ⟨s, hs, -⟩ := (isInserted_partFrame eP m h).exists_desc
    (f := functionsTestHom X (labelsHom x (subset_refl J)))
    (fU := functionsTestHom X (labelsHom x h))
    (labelsHom_comp (x := x) (subset_refl J) h)
    (by rw [labelsHom_refl, Category.comp_id]) m₁ b₀ w
  exact Frame.Restricts.agreeOn ⟨subset_rfl, s, hs.trans h₁⟩

end LanglandsTheory

end
