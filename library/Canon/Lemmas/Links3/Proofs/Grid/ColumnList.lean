import Canon.Lemmas.Grid.EventDiagram

/-!
# Grid diagrams as lists of columns

A list of pairs of heights is valid, in the sense of `Grid.Events.Valid`, exactly when it is the
list of the columns of a planar grid diagram for some increasing heights of its rows, and the
diagram is then unique.

## Main results

* `Published3.Links.ColumnList.valid_iff_existsUnique`
-/

namespace Published3.Links.ColumnList

open Grid

variable {H : Type*} [LinearOrder H]

/-- The list `E` is the list of the columns of the grid diagram `D`, each given by the heights of
its `X` and of its `O`, for some increasing heights of the rows of `D` in the ordered set `H`. -/
def IsColumnList (D : (n : ℕ) × Diagram n) (E : List (H × H)) : Prop :=
  ∃ β : Fin D.1 → H, StrictMono β ∧ E = List.ofFn fun j => (β (D.2.X j), β (D.2.O j))

/-- The heights that occur in a list of columns. -/
private def heights (E : List (H × H)) : Finset H := (E.map Prod.fst ++ E.map Prod.snd).toFinset

/-- The heights that events leave occur. -/
private theorem mem_heights_of_fst {E : List (H × H)} {y : H} (hy : y ∈ E.map Prod.fst) :
    y ∈ heights E :=
  List.mem_toFinset.2 (List.mem_append.2 (Or.inl hy))

/-- The heights that events reach occur. -/
private theorem mem_heights_of_snd {E : List (H × H)} {y : H} (hy : y ∈ E.map Prod.snd) :
    y ∈ heights E :=
  List.mem_toFinset.2 (List.mem_append.2 (Or.inr hy))

/-- Some real function is increasing on the heights that occur in a list of columns. -/
private theorem exists_strictMonoOn (E : List (H × H)) :
    ∃ f : H → ℝ, StrictMonoOn f (heights E) := by
  refine ⟨fun y => ((heights E).filter (· < y)).card, fun x hx y _ h =>
    Nat.cast_lt.2 (Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩)⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · exact lt_irrefl x (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hx, h⟩))).2

/-- Validity of a list of columns does not change when the heights are renamed. -/
private theorem valid_map_iff {E : List (H × H)} {f : H → ℝ} (hf : Set.InjOn f (heights E)) :
    Events.Valid (E.map (Prod.map f f)) ↔ Events.Valid E := by
  have hfst : (E.map (Prod.map f f)).map Prod.fst = (E.map Prod.fst).map f := by simp
  have hsnd : (E.map (Prod.map f f)).map Prod.snd = (E.map Prod.snd).map f := by simp
  have hnodup : ∀ l : List H, (∀ y ∈ l, y ∈ heights E) → ((l.map f).Nodup ↔ l.Nodup) :=
    fun l hl => ⟨List.Nodup.of_map f, fun h => h.map_on fun x hx y hy => hf (hl x hx) (hl y hy)⟩
  have hmem : ∀ (l : List H) (y : H), (∀ z ∈ l, z ∈ heights E) → y ∈ heights E →
      (f y ∈ l.map f ↔ y ∈ l) := fun l y hl hy => by
    rw [List.mem_map]
    exact ⟨fun ⟨z, hz, h⟩ => hf (hl z hz) hy h ▸ hz, fun h => ⟨y, h, rfl⟩⟩
  have h₁ : ∀ y ∈ E.map Prod.fst, y ∈ heights E := fun _ => mem_heights_of_fst
  have h₂ : ∀ y ∈ E.map Prod.snd, y ∈ heights E := fun _ => mem_heights_of_snd
  unfold Events.Valid
  rw [hfst, hsnd, hnodup _ h₁, hnodup _ h₂]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr
    ⟨fun h y => ⟨fun hy => ?_, fun hy => ?_⟩, fun h y => ?_⟩ ?_
  · exact (hmem _ y h₂ (h₁ y hy)).1 ((h (f y)).1 (List.mem_map_of_mem hy))
  · exact (hmem _ y h₁ (h₂ y hy)).1 ((h (f y)).2 (List.mem_map_of_mem hy))
  · simp only [List.mem_map (f := f), h]
  · rw [List.forall_mem_map]
    refine forall₂_congr fun e he => not_congr (hf.eq_iff ?_ ?_)
    · exact h₁ _ (List.mem_map_of_mem he)
    · exact h₂ _ (List.mem_map_of_mem he)

/-- A list of columns belongs to a diagram exactly when the list with real heights in the same
order does. -/
private theorem isColumnList_iff {E : List (H × H)} {f : H → ℝ} (hf : StrictMonoOn f (heights E))
    (D : (n : ℕ) × Diagram n) :
    IsColumnList D E ↔ D.2.IsDiagOf (E.map (Prod.map f f)) := by
  obtain ⟨n, D⟩ := D
  constructor
  · rintro ⟨β, hβ, hE⟩
    have hmem : ∀ r, β r ∈ heights E := fun r => mem_heights_of_fst (by
      rw [hE, List.map_ofFn, List.mem_ofFn]
      exact ⟨D.X.symm r, by simp⟩)
    refine ⟨f ∘ β, fun r s h => hf (hmem r) (hmem s) (hβ h), ?_⟩
    rw [hE, List.map_ofFn]
    rfl
  · rintro ⟨β, hβ, hE⟩
    obtain rfl : E.length = n := by simpa using congrArg List.length hE
    have key : ∀ j : Fin E.length, f E[j].1 = β (D.X j) ∧ f E[j].2 = β (D.O j) := fun j => by
      have h := congrArg (fun l : List (ℝ × ℝ) => l[(j : ℕ)]?) hE
      simp only [List.getElem?_map, List.getElem?_ofFn, Fin.is_lt, dite_true] at h
      exact Prod.ext_iff.1 (by simpa using h : Prod.map f f E[j] = (β (D.X j), β (D.O j)))
    have h₁ : ∀ j : Fin E.length, E[j].1 ∈ heights E := fun j =>
      mem_heights_of_fst (List.mem_map_of_mem (List.getElem_mem _))
    have h₂ : ∀ j : Fin E.length, E[j].2 ∈ heights E := fun j =>
      mem_heights_of_snd (List.mem_map_of_mem (List.getElem_mem _))
    refine ⟨fun r => E[D.X.symm r].1, fun r s h => (hf.lt_iff_lt (h₁ _) (h₁ _)).1 ?_, ?_⟩
    · rw [(key _).1, (key _).1]
      simpa using hβ h
    · refine List.ext_getElem (by simp) fun k hk _ => ?_
      have hO : E[D.X.symm (D.O ⟨k, hk⟩)].1 = E[k].2 := hf.injOn (h₁ _) (h₂ ⟨k, hk⟩) (by
        rw [(key _).1]
        simpa using (key ⟨k, hk⟩).2.symm)
      simpa using Prod.ext (by simp) hO.symm

/-- **Grid diagrams as lists of columns**: a list of pairs of heights is valid exactly when it is
the list of the columns of one grid diagram. -/
theorem valid_iff_existsUnique (E : List (H × H)) :
    Events.Valid E ↔ ∃! D : (n : ℕ) × Diagram n, IsColumnList D E := by
  obtain ⟨f, hf⟩ := exists_strictMonoOn E
  simp only [isColumnList_iff hf]
  rw [← valid_map_iff hf.injOn]
  refine ⟨fun h => ?_, fun ⟨D, hD, _⟩ => hD.valid⟩
  obtain ⟨D, hD⟩ := h.exists_isDiagOf
  exact ⟨⟨_, D⟩, hD, fun D' hD' => hD'.sigma_eq hD⟩

end Published3.Links.ColumnList
