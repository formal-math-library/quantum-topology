import Canon.Lemmas.Links.Proofs.Diagram.LabelledSaddle

/-!
# Steps of movies of labelled link diagrams: the two versions agree

`Diagram.PD.IsLabelledStep` and `Published.LinkMovie.IsStep` both say that an oriented link diagram
with labelled components arises from another one by a step of a movie: a sequence of Reidemeister
moves, the birth or the death of a circle, or a saddle that merges two components or splits one.
The second applies to all diagram codes. The first describes births, deaths and saddles on codes in
a special form: the new circle is the last component without crossings, and the two sides of a
saddle are the two smoothings of a crossing. Up to relabellings of the codes, the two relations are
the same.

## Main results

* `Published.Links.LabelledStep.exists_isStep`: a step of the first sort is one of the second sort.
* `Published.Links.LabelledStep.exists_isLabelledStep_iff`: the second relation is the first one up
  to relabellings of the codes.
* `Published.Links.LabelledStep.isMovieStep_iff`: steps between sequences of Reidemeister moves are
  the same in the two senses.
-/

open Diagram Diagram.PD

namespace Published.Links.LabelledStep

open LinkDiagram LinkMovie LabelledDiagram LabelledSaddle LabelledChain

variable {ι : Type*}

/-- The kind `Diagram.PD.StepKind` of the steps of the kind `Published.LinkMovie.StepKind`. It does
not record the label of a circle that is born or dies. -/
def kind : LinkMovie.StepKind ι → PD.StepKind ι
  | .moves => .chain
  | .birth _ => .birth
  | .death _ => .death
  | .merge i j => .merge i j
  | .split i j => .split i j

/-- A labelled diagram is a relabelling of itself. -/
theorem iso_refl (X : Labelled ι) : X.Iso X := by
  refine ⟨rfl, Equiv.refl _, 0, fun c i => ?_, fun c i => ?_, rfl, fun c i => ?_, fun c i => ?_⟩ <;>
    simp only [Pi.zero_apply, add_zero] <;> rfl

/-- Relabellings of labelled diagrams can be undone. -/
theorem iso_symm {X Y : Labelled ι} (h : X.Iso Y) : Y.Iso X := by
  obtain ⟨hr, h⟩ := (@iso_iff _ (equiv.symm X) (equiv.symm Y)).1 h
  exact (@iso_iff _ (equiv.symm Y) (equiv.symm X)).2 ⟨hr.symm, h.symm⟩

/-- The labels of the components without crossings are the labels that no strand through a crossing
has. -/
theorem circleLabels_eq (X : Labelled ι) : circleLabels X =
    Set.range X.label \ Set.range fun d => X.label (X.code.componentOf d) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact ⟨⟨_, rfl⟩, fun ⟨d, h⟩ => label_notMem_circleLabels X d ⟨l, h.symm⟩⟩
  · rintro _ ⟨⟨C, rfl⟩, h⟩
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := X.code.exists_eq_componentOf_or_loopComponent C
    exacts [(h ⟨d, rfl⟩).elim, ⟨l, rfl⟩]

/-- A relabelling is a bijection of the darts that carries the arcs, the crossings, the directions
and the labels. -/
theorem exists_isIsoVia_of_iso {X Y : Labelled ι} (h : X.Iso Y) :
    ∃ e r, ∃ h : X.code.IsIsoVia Y.code e r,
      (∀ d, Y.orientation.out (h.dartEquiv d) = X.orientation.out d) ∧
        ∀ d, Y.label (Y.code.componentOf (h.dartEquiv d)) = X.label (X.code.componentOf d) := by
  obtain ⟨hl, e, r, h₁, h₂, -, h₃, h₄⟩ := h
  exact ⟨e, r, ⟨hl, h₁, h₂⟩, fun d => h₃ d.1 d.2, fun d => h₄ d.1 d.2⟩

/-- A relabelling of a labelled diagram has the same labels, and the components without crossings
keep theirs. -/
theorem labels_eq_of_iso {X Y : Labelled ι} (h : X.Iso Y) :
    Set.range X.label = Set.range Y.label ∧ circleLabels X = circleLabels Y := by
  obtain ⟨e, r, h', -, hl⟩ := exists_isIsoVia_of_iso h
  obtain ⟨-, -, -, -, -, h, -⟩ := h
  refine ⟨h, ?_⟩
  rw [circleLabels_eq, circleLabels_eq, h, ← funext hl]
  exact congrArg _ (h'.dartEquiv.surjective.range_comp fun d => Y.label (Y.code.componentOf d))

/-- A labelled diagram with other arcs and other labels may be replaced by a relabelling. -/
theorem redraws_of_iso {X X' Y Y' : Labelled ι} (hX : X'.Iso X) (hY : Y.Iso Y') :
    ∃ φ : X'.code.Dart ≃ X.code.Dart, (∀ d, X.code.edge (φ d) = φ (X'.code.edge d)) ∧
      (∀ d, X.label (X.code.componentOf (φ d)) = X'.label (X'.code.componentOf d)) ∧
        ∀ {E E' f S}, Redraws X Y E f S → (∀ d, E (φ d) = φ (E' d)) → Redraws X' Y' E' f S := by
  obtain ⟨e₁, r₁, h₁, ho₁, hl₁⟩ := exists_isIsoVia_of_iso hX
  obtain ⟨e₃, r₃, h₃, ho₃, hl₃⟩ := exists_isIsoVia_of_iso hY
  refine ⟨h₁.dartEquiv, h₁.edge_dartEquiv, hl₁, ?_⟩
  rintro E E' f S ⟨hS, e₂, r₂, h₂⟩ hE
  let ψ : X.code.Dart → Y.code.Dart := fun d => (e₂ d.1, d.2 + r₂ d.1)
  have hφ : ∀ c i, ((e₁.trans e₂).trans e₃ c, i + (r₁ c + (r₂ (e₁ c) + r₃ (e₂ (e₁ c))))) =
      h₃.dartEquiv (ψ (h₁.dartEquiv (c, i))) := fun c i =>
    Prod.ext rfl (by rw [← add_assoc, ← add_assoc]; rfl)
  refine ⟨(labels_eq_of_iso hY).2.symm.trans hS, (e₁.trans e₂).trans e₃,
    fun c => r₁ c + (r₂ (e₁ c) + r₃ (e₂ (e₁ c))), fun c i => ?_⟩
  obtain ⟨h₄, h₅, h₆, h₇⟩ := h₂ (h₁.dartEquiv (c, i)).1 (h₁.dartEquiv (c, i)).2
  rw [hφ, hφ, h₃.edge_dartEquiv, h₃.isOver_dartEquiv, ho₃, hl₃]
  exact ⟨congrArg _ (h₄.trans (congrArg ψ (hE _))), h₅.trans (h₁.isOver_dartEquiv _),
    h₆.trans (ho₁ _), h₇.trans (congrArg f (hl₁ _))⟩

/-- The two diagrams in the birth of a circle may be replaced by relabellings. -/
theorem isBirth_of_iso {i : ι} {X X' Y Y' : Labelled ι} (hX : X'.Iso X) (hY : Y.Iso Y')
    (h : IsBirth i X Y) : IsBirth i X' Y' := by
  obtain ⟨φ, h₁, -, h₂⟩ := redraws_of_iso hX hY
  obtain ⟨hr, hc⟩ := labels_eq_of_iso hX
  exact ⟨hr ▸ h.1, hc ▸ h₂ h.2 h₁⟩

/-- The two diagrams in a merge of two components may be replaced by relabellings. -/
theorem isMerge_of_iso {i j : ι} {X X' Y Y' : Labelled ι} (hX : X'.Iso X) (hY : Y.Iso Y')
    (h : IsMerge i j X Y) : IsMerge i j X' Y' := by
  obtain ⟨φ, h₁, hl, h₂⟩ := redraws_of_iso hX hY
  obtain ⟨hr, hc⟩ := labels_eq_of_iso hX
  obtain ⟨hij, hi, hj, ⟨a, b, ha, hb, h⟩ | ⟨k, hk, hkij, h⟩⟩ := h
  · refine ⟨hij, hr ▸ hi, hr ▸ hj, .inl ⟨φ.symm a, φ.symm b, ?_, ?_, hc ▸ h₂ h fun d => ?_⟩⟩
    · rw [← hl, φ.apply_symm_apply, ha]
    · rw [← hl, φ.apply_symm_apply, hb]
    · have h' := detach_map φ.injective h₁ (φ.symm a) (φ.symm b) d
      rwa [φ.apply_symm_apply, φ.apply_symm_apply] at h'
  · exact ⟨hij, hr ▸ hi, hr ▸ hj, .inr ⟨k, hc ▸ hk, hkij, hc ▸ h₂ h h₁⟩⟩

/-- The two diagrams in a step of a movie may be replaced by relabellings. -/
theorem isStep_of_iso {k : LinkMovie.StepKind ι} {X X' Y Y' : Labelled ι} (hX : X'.Iso X)
    (hY : Y.Iso Y') (h : IsStep k X Y) : IsStep k X' Y' := by
  cases k
  · exact .trans _ _ _ (.rel _ _ (.inl hX)) (.trans _ _ _ h (.rel _ _ (.inl hY)))
  · exact isBirth_of_iso hX hY h
  · exact isBirth_of_iso (iso_symm hY) (iso_symm hX) h
  · exact isMerge_of_iso hX hY h
  · exact isMerge_of_iso (iso_symm hY) (iso_symm hX) h

/-- A death is a birth read backwards. -/
theorem isLabelledStep_death_iff {X Y : LabelledCode ι} :
    IsLabelledStep .death Y X ↔ IsLabelledStep .birth X Y := by
  constructor
  · rintro (_ | _ | ⟨D, o, o', ho, lab, hlab, lab', hlab', h₁, h₂⟩)
    exact .birth D o o' ho lab hlab lab' hlab' h₁ h₂
  · rintro (_ | ⟨D, o, o', ho, lab, hlab, lab', hlab', h₁, h₂⟩)
    exact .death D o o' ho lab hlab lab' hlab' h₁ h₂

/-- A birth `Diagram.PD.IsLabelledStep` is the birth of a circle with some label. -/
theorem exists_isBirth {X Y : LabelledCode ι} (h : IsLabelledStep .birth X Y) :
    ∃ i, IsBirth i (equiv X) (equiv Y) := by
  obtain _ | ⟨D, o, o', ho, lab, hlab, lab', hlab', h₁, h₂⟩ := h
  refine ⟨lab' (D.addLoop.loopComponent (Fin.last _)), ?_, ?_, Equiv.refl _, 0, fun c i => ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := D.exists_eq_componentOf_or_loopComponent C
    · exact D.addLoop.componentOf_ne_loopComponent d _ (hlab' ((h₁ d).trans hC))
    · exact (Fin.castSucc_lt_last l).ne
        (D.addLoop.loopComponent_injective (hlab' ((h₂ l).trans hC)))
  · refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨l, rfl⟩
      induction l using Fin.lastCases with
      | last => exact .inl rfl
      | cast l => exact .inr ⟨l, (h₂ l).symm⟩
    · rintro (rfl | ⟨l, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨l.castSucc, h₂ l⟩]
  · rw [Pi.zero_apply, add_zero, Pi.zero_apply, add_zero]
    exact ⟨rfl, rfl, congrFun ho (c, i), h₁ (c, i)⟩

/-- The birth of a circle is, up to relabellings, a birth `Diagram.PD.IsLabelledStep`. -/
theorem exists_isLabelledStep_birth {i : ι} {X : LabelledCode ι} {Y : Labelled ι}
    (h : IsBirth i (equiv X) Y) : ∃ Y₁, IsLabelledStep .birth X Y₁ ∧ (equiv Y₁).Iso Y := by
  obtain ⟨hi, hS, e, r, h⟩ := h
  have hC : circleLabels (equiv X) ⊆ circleLabels Y := hS ▸ Set.subset_insert _ _
  have hl : X.code.loops + 1 = Nat.card (circleLabels Y) := by
    have hi' : i ∉ circleLabels (equiv X) := fun ⟨l, h⟩ => hi ⟨_, h⟩
    rw [hS, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hi' (Set.finite_range _),
      ← Nat.card_coe_set_eq, card_circleLabels, code_equiv]
  have hY : X.code.addLoop.IsIsoVia Y.code e r :=
    ⟨hl.trans (card_circleLabels Y), fun c i => (h c i).1, fun c i => (h c i).2.1⟩
  obtain ⟨ℓ, hℓ, -⟩ := exists_numbering (Set.finite_range _) hC
    (Equiv.ofInjective _ (X.label_injective.comp X.code.loopComponent_injective)) hl
  exact ⟨rename Y hY ℓ, .birth X.code X.orient _ (funext fun d => (h d.1 d.2).2.2.1) X.label
    X.label_injective _ (rename Y hY ℓ).label_injective (fun d => (h d.1 d.2).2.2.2) hℓ,
    iso_rename Y hY ℓ⟩

/-- A merge or a split `Diagram.PD.IsLabelledStep` merges two components or splits one. -/
theorem isMerge_of_merges {b : Bool} {i j : ι} {X Y : LabelledCode ι} (h : Merges b i j X Y) :
    IsMerge i j (equiv X) (equiv Y) := by
  obtain ⟨Q, c, o, o', lab, lab', hlab, hlab', hs, rfl, rfl⟩ := merges_iff.1 h
  exact hs.isMerge hlab hlab'

/-- A step `Diagram.PD.IsLabelledStep` of a movie is a step `Published.LinkMovie.IsStep` of the
corresponding kind, where a circle that is born or dies has some label. -/
theorem exists_isStep {κ : PD.StepKind ι} {X Y : LabelledCode ι} (h : IsLabelledStep κ X Y) :
    ∃ k, kind k = κ ∧ IsStep k (equiv X) (equiv Y) := by
  cases κ with
  | chain =>
    obtain ⟨h⟩ := h
    exact ⟨.moves, rfl, trackedChain_iff.1 h⟩
  | birth => exact (exists_isBirth h).imp' .birth fun i h => ⟨rfl, h⟩
  | death => exact (exists_isBirth (isLabelledStep_death_iff.1 h)).imp' .death fun i h => ⟨rfl, h⟩
  | merge i j => exact ⟨.merge i j, rfl, isMerge_of_merges (b := true) h⟩
  | split i j => exact ⟨.split i j, rfl, isMerge_of_merges (b := false) h⟩

/-- A step `Published.LinkMovie.IsStep` of a movie is, up to relabellings of the two diagrams, a
step `Diagram.PD.IsLabelledStep` of the corresponding kind. -/
theorem exists_isLabelledStep {k : LinkMovie.StepKind ι} {X Y : LabelledCode ι}
    (h : IsStep k (equiv X) (equiv Y)) : ∃ X₁ Y₁, (equiv X₁).Iso (equiv X) ∧
      IsLabelledStep (kind k) X₁ Y₁ ∧ (equiv Y₁).Iso (equiv Y) := by
  cases k with
  | moves => exact ⟨X, Y, iso_refl _, .chain (trackedChain_iff.2 h), iso_refl _⟩
  | birth i =>
    obtain ⟨Y₁, h₁, h₂⟩ := exists_isLabelledStep_birth h
    exact ⟨X, Y₁, iso_refl _, h₁, h₂⟩
  | death i =>
    obtain ⟨X₁, h₁, h₂⟩ := exists_isLabelledStep_birth h
    exact ⟨X₁, Y, h₂, isLabelledStep_death_iff.2 h₁, iso_refl _⟩
  | merge i j => exact exists_merges_of_isMerge h true
  | split i j =>
    obtain ⟨Y₁, X₁, h₁, h, h₂⟩ := exists_merges_of_isMerge h false
    exact ⟨X₁, Y₁, h₂, h, h₁⟩

/-- **The two notions of a step of a movie agree**: two labelled diagrams are, up to relabellings of
their codes, related by a step `Diagram.PD.IsLabelledStep` of the kind `κ` exactly when they are
related by a step `Published.LinkMovie.IsStep` of a kind that corresponds to `κ`. -/
theorem exists_isLabelledStep_iff {κ : PD.StepKind ι} {X Y : LabelledCode ι} :
    (∃ X₁ Y₁, (equiv X₁).Iso (equiv X) ∧ IsLabelledStep κ X₁ Y₁ ∧ (equiv Y₁).Iso (equiv Y)) ↔
      ∃ k, kind k = κ ∧ IsStep k (equiv X) (equiv Y) := by
  constructor
  · rintro ⟨X₁, Y₁, hX, h, hY⟩
    obtain ⟨k, hk, h⟩ := exists_isStep h
    exact ⟨k, hk, isStep_of_iso (iso_symm hX) hY h⟩
  · rintro ⟨k, rfl, h⟩
    exact exists_isLabelledStep h

/-- Steps between sequences of Reidemeister moves, `Diagram.PD.IsMovieStep`, are the same in the two
senses. -/
theorem isMovieStep_iff {κ : PD.StepKind ι} {X Y : LabelledCode ι} :
    IsMovieStep κ X Y ↔ ∃ k, kind k = κ ∧ ∃ X₁ Y₁, (equiv X).ReidemeisterEquivalent X₁ ∧
      IsStep k X₁ Y₁ ∧ Y₁.ReidemeisterEquivalent (equiv Y) := by
  constructor
  · rintro ⟨X₁, Y₁, hX, h, hY⟩
    obtain ⟨k, hk, h⟩ := exists_isStep h
    exact ⟨k, hk, _, _, trackedChain_iff.1 hX, h, trackedChain_iff.1 hY⟩
  · rintro ⟨k, rfl, X₁, Y₁, hX, h, hY⟩
    obtain ⟨X₂, Y₂, hX', h, hY'⟩ :=
      exists_isLabelledStep (X := equiv.symm X₁) (Y := equiv.symm Y₁) h
    exact ⟨X₂, Y₂, trackedChain_iff.2 (.trans _ _ _ hX (.rel _ _ (.inl (iso_symm hX')))), h,
      trackedChain_iff.2 (.trans _ _ _ (.rel _ _ (.inl hY')) hY)⟩

end Published.Links.LabelledStep
