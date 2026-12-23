/-
The parity of the circles glued from two families of arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcSystems

/-!
# Splitting the parity of a number of circles

When two families of directed arcs form circles together, the parity of the number of circles is the
sum of a number that depends on the first family and one that depends on the second.  For this the
loose ends of each family are joined by arcs that are chosen once and for all.

* `GlFoam.lowerCount`, `GlFoam.upperCount`: the two numbers.
* `GlFoam.IsArcSystem.even_count_add`: the splitting.
-/

namespace GlFoam

variable {V E E₁ E₂ : Type*}

open Classical in
/-- A bijection of `A` with `B` chosen for every two sets that have one. -/
noncomputable def chosenMatch (A B : Set V) : V → V :=
  if h : ∃ f, Set.BijOn f A B then h.choose else id

theorem bijOn_chosenMatch {A B : Set V} (h : ∃ f, Set.BijOn f A B) :
    Set.BijOn (chosenMatch A B) A B := by
  rw [chosenMatch, dif_pos h]
  exact h.choose_spec

/-- The points where an arc ends and none starts. -/
def looseEnds (s t : E → V) : Set V := Set.range t \ Set.range s

/-- The number of circles of a family of arcs when every loose end is joined to a loose start. -/
noncomputable def lowerCount (s t : E → V) : ℕ :=
  arcCircleCount (Sum.elim s fun r : looseEnds s t => r.1)
    (Sum.elim t fun r => chosenMatch (looseEnds s t) (looseEnds t s) r.1)

/-- The number of circles of a family of arcs when a loose end is joined to every loose start, and
of these joints. -/
noncomputable def upperCount (s t : E → V) : ℕ :=
  arcCircleCount
    (Sum.elim s fun r : looseEnds t s => chosenMatch (looseEnds t s) (looseEnds s t) r.1)
    (Sum.elim t fun r => r.1) + Nat.card (looseEnds t s)

/-- There are as many loose ends as loose starts. -/
theorem exists_bijOn_looseEnds [Finite E] {s t : E → V} (hs : Function.Injective s)
    (ht : Function.Injective t) : ∃ f, Set.BijOn f (looseEnds s t) (looseEnds t s) := by
  cases isEmpty_or_nonempty V
  · exact ⟨id, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  refine ((Set.finite_range t).subset Set.sdiff_subset).exists_bijOn_of_encard_eq ?_
  have h := (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.finite_range t)
    (Set.finite_range s)).1 (by
      rw [Set.ncard_range_of_injective ht, Set.ncard_range_of_injective hs])
  unfold looseEnds
  rw [← ((Set.finite_range t).subset Set.sdiff_subset).cast_ncard_eq, h,
    ((Set.finite_range s).subset Set.sdiff_subset).cast_ncard_eq]

/-- **Splitting.**  The number of circles of two families of arcs that form circles together has the
parity of a number that depends on the first family and one that depends on the second. -/
theorem IsArcSystem.even_count_add [Finite E₁] [Finite E₂] {s₁ t₁ : E₁ → V} {s₂ t₂ : E₂ → V}
    (h : IsArcSystem (Sum.elim s₁ s₂) (Sum.elim t₁ t₂)) :
    Even (arcCircleCount (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) + lowerCount s₁ t₁ +
      upperCount s₂ t₂) := by
  have hs := h.start_injective
  have ht := h.end_injective
  have is₁ : Function.Injective s₁ := fun e e' he => Sum.inl_injective (hs he)
  have is₂ : Function.Injective s₂ := fun e e' he => Sum.inr_injective (hs he)
  have it₁ : Function.Injective t₁ := fun e e' he => Sum.inl_injective (ht he)
  have it₂ : Function.Injective t₂ := fun e e' he => Sum.inr_injective (ht he)
  have ds : ∀ e e', s₁ e ≠ s₂ e' := fun e e' he =>
    Sum.inl_ne_inr (hs (a₁ := Sum.inl e) (a₂ := Sum.inr e') he)
  have dt : ∀ e e', t₁ e ≠ t₂ e' := fun e e' he =>
    Sum.inl_ne_inr (ht (a₁ := Sum.inl e) (a₂ := Sum.inr e') he)
  have hA : looseEnds t₂ s₂ = looseEnds s₁ t₁ := by
    ext x
    constructor
    · rintro ⟨⟨e, rfl⟩, hx⟩
      obtain ⟨e' | e', he⟩ := h.exists_prev (Sum.inr e)
      · exact ⟨⟨e', he⟩, fun ⟨e'', he'⟩ => ds e'' e he'⟩
      · exact absurd ⟨e', he⟩ hx
    · rintro ⟨⟨e, rfl⟩, hx⟩
      obtain ⟨e' | e', he⟩ := h.exists_next (Sum.inl e)
      · exact absurd ⟨e', he⟩ hx
      · exact ⟨⟨e', he⟩, fun ⟨e'', he'⟩ => dt e e'' he'.symm⟩
  have hB : looseEnds s₂ t₂ = looseEnds t₁ s₁ := by
    ext x
    constructor
    · rintro ⟨⟨e, rfl⟩, hx⟩
      obtain ⟨e' | e', he⟩ := h.exists_next (Sum.inr e)
      · exact ⟨⟨e', he⟩, fun ⟨e'', he'⟩ => dt e'' e he'⟩
      · exact absurd ⟨e', he⟩ hx
    · rintro ⟨⟨e, rfl⟩, hx⟩
      obtain ⟨e' | e', he⟩ := h.exists_prev (Sum.inl e)
      · exact absurd ⟨e', he⟩ hx
      · exact ⟨⟨e', he⟩, fun ⟨e'', he'⟩ => ds e e'' he'.symm⟩
  have hf := bijOn_chosenMatch (exists_bijOn_looseEnds is₁ it₁)
  set A := looseEnds s₁ t₁
  set B := looseEnds t₁ s₁
  let d : A → V := fun r => chosenMatch A B r.1
  have hd : ∀ r, d r ∈ B := fun r => hf.mapsTo r.2
  have id₁ : Function.Injective d := fun r r' e => Subtype.ext (hf.injOn r.2 r'.2 e)
  have hd' : ∀ x ∈ B, ∃ r, d r = x := fun x hx =>
    let ⟨a, ha, e⟩ := hf.surjOn hx
    ⟨⟨a, ha⟩, e⟩
  have h₁ : IsArcSystem (Sum.elim s₁ fun r : A => r.1) (Sum.elim t₁ d) := by
    refine ⟨is₁.sumElim Subtype.val_injective fun e r he => r.2.2 ⟨e, he⟩,
      it₁.sumElim id₁ fun e r he => (hd r).2 ⟨e, he⟩, ?_⟩
    rintro (e | r)
    · by_cases he : t₁ e ∈ Set.range s₁
      · exact ⟨Sum.inl he.choose, he.choose_spec⟩
      · exact ⟨Sum.inr ⟨_, ⟨e, rfl⟩, he⟩, rfl⟩
    · obtain ⟨e, he⟩ := (hd r).1
      exact ⟨Sum.inl e, he⟩
  have h₂ : IsArcSystem (Sum.elim s₂ d) (Sum.elim t₂ fun r : A => r.1) := by
    refine ⟨is₂.sumElim id₁ fun e r he => (hB.ge (hd r)).2 ⟨e, he⟩,
      it₂.sumElim Subtype.val_injective fun e r he => (hA.ge r.2).2 ⟨e, he⟩, ?_⟩
    rintro (e | r)
    · by_cases he : t₂ e ∈ Set.range s₂
      · exact ⟨Sum.inl he.choose, he.choose_spec⟩
      · obtain ⟨r, hr⟩ := hd' _ (hB.le ⟨⟨e, rfl⟩, he⟩)
        exact ⟨Sum.inr r, hr⟩
    · obtain ⟨e, he⟩ := (hA.ge r.2).1
      exact ⟨Sum.inl e, he⟩
  have : Finite A := (Set.finite_range t₁).subset Set.sdiff_subset
  obtain ⟨m, hm⟩ := h₁.even_count_glue h₂ h fun r r' e => (hd r').2 (e ▸ r.2.1)
  unfold lowerCount upperCount
  rw [hA, hB]
  exact ⟨m, by rw [← hm]; ring⟩

end GlFoam
