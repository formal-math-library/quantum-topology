/-
Drawings of spheres that are checked on tables.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.TabledComplex
import Canon.Lemmas.FurtherTheory.RTDefect.WallArcs

/-!
# Drawings checked on tables

On a sphere with few vertices whose labels come from finitely many shades, the order of the vertices
around a mark and the pieces of the walls are read off from finite tables.

## Main results

* `FurtherTheory.RTDefect.isInward_iff_of_table`: the directions of edges in walls.
* `FurtherTheory.RTDefect.isAround_of_table`: the order around a vertex.
* `FurtherTheory.RTDefect.exists_piece_of_table`: the pieces of the walls.
* `FurtherTheory.RTDefect.ne_of_ends`: a piece of wall ends at two marks.
-/

open Finset

noncomputable section

universe u

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex

/-- A piece of wall begins and ends at different vertices. -/
theorem ne_of_ends {l : List ℕ} (hl : l.Nodup) {v u v' u' : ℕ} (h₁ : [v, u] <+: l)
    (h₂ : [v', u'] <+: l.reverse) : v ≠ v' := by
  obtain ⟨m, rfl⟩ := h₁
  obtain ⟨m', hm⟩ := h₂
  have h : (v :: u :: m).getLast? = some v' := by
    rw [← List.head?_reverse]
    exact congrArg List.head? hm.symm
  rintro rfl
  rw [List.getLast?_cons_cons] at h
  exact (List.nodup_cons.1 hl).1 (List.mem_of_getLast? h)

variable {L : Fin 4 → Type} {L' : Fin 4 → Type u} (f : ∀ i, L i → L' i)
  {K : StratifiedComplex L 1}

/-- The dimension of a stratum of the labelled sphere is that of its shade. -/
theorem exists_label_mapLabel {s : Finset ℕ} {i : Fin 4} :
    (∃ c, (K.mapLabel f).label s = some ⟨i, c⟩) ↔ (K.label s).map Sigma.fst = some i := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
    rw [hx]
    exact congrArg (fun y : Σ i, L' i => some y.1) e
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨f x.1 x.2, congrArg (Option.map _) hx⟩

/-- The edges in walls. -/
theorem isWallEdge_mapLabel {u w : ℕ} :
    IsWallEdge (K.mapLabel f) u w ↔ u ≠ w ∧ (K.label {u, w}).map Sigma.fst = some 2 :=
  and_congr_right fun _ => exists_label_mapLabel f

variable {g : Finset ℕ → ℤˣ} (hg : HasSigns K g)
include hg

/-- The direction of an edge in a wall, read on a table. -/
theorem isInward_iff_of_table {v u : ℕ}
    (h : (K.label {v, u}).map Sigma.fst = some 2 ∧ ({v, u} : Finset ℕ).card = 2) :
    IsInward (K.mapLabel f) v u ↔ g {v, u} = shuffleSign {u} {v} := by
  obtain ⟨⟨i, x⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h.1
  exact iff_of_eq (congrArg (· = _) (hg _ ⟨_, hx, by rw [h.2]; rfl⟩))

variable {V : Finset ℕ} (hV : LiesIn K V)
include hV

/-- The order around the vertex `v`, read on a table. -/
theorem isAround_of_table {v : ℕ} {ε : ℤˣ} {l : List ℕ} (a : ℕ) (star : List ℕ)
    (h : l.Sublist (a :: star) ∧ (a :: star).Nodup ∧ (∀ u ∈ a :: star, u ∈ V) ∧
      (∀ u ∈ V, (u ∈ a :: star ↔ u ≠ v ∧ (K.label {v, u}).isSome) ∧
        (v ≠ u → (K.label {v, u}).map Sigma.fst = some 2 → u ∈ l)) ∧
      List.IsChain (fun u w => (K.label {v, u, w}).isSome ∧ ({v, u, w} : Finset ℕ).card = 3 ∧
        g {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = ε) (a :: (star ++ [a]))) :
    IsAround (K.mapLabel f) v ε l := by
  obtain ⟨hl, hn, hs, hm, hc⟩ := h
  have hmem {u : ℕ} (hu : {v, u} ∈ K.faces) : u ∈ V :=
    hV _ hu (mem_insert_of_mem (mem_singleton_self u))
  refine ⟨fun u hu => ?_, a :: star, hl, hn, fun u => ?_, ?_⟩
  · obtain ⟨hne, h2⟩ := (isWallEdge_mapLabel f).1 hu
    refine (hm u (hmem ?_)).2 hne h2
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h2
    exact mem_faces.2 (by rw [hx]; rfl)
  · rw [faces_mapLabel]
    by_cases hu : u ∈ V
    · exact (hm u hu).1
    · exact iff_of_false (fun h => hu (hs u h)) fun h => hu (hmem h.2)
  · refine (Cycle.chain_coe_cons _ a star).2 (hc.imp fun u w ⟨h1, h2, h3⟩ => ⟨?_, ?_⟩)
    · rw [faces_mapLabel]
      exact h1
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
      rw [← h3, ← hg _ ⟨x, hx, by have := K.card_le hx; have := x.1.isLt; omega⟩]
      rfl

omit hg hV in
/-- A piece of wall, read on a table. -/
theorem isArc_of_table {M : Set ℕ} {marks : List ℕ} (hM : ∀ v, v ∈ M ↔ v ∈ marks) {l : List ℕ}
    (h : l.Nodup ∧ l.IsChain (fun u w => u ≠ w ∧ (K.label {u, w}).map Sigma.fst = some 2) ∧
      ∀ v ∈ l, v ∈ marks ↔ l.head? = some v ∨ l.getLast? = some v) :
    IsArc (K.mapLabel f) M l :=
  ⟨h.1, h.2.1.imp fun _ _ => (isWallEdge_mapLabel f).2, fun v hv => (hM v).trans (h.2.2 v hv)⟩

omit hg in
/-- The pieces of the walls, read on a table. -/
theorem exists_piece_of_table {M : Set ℕ} {marks : List ℕ} (hM : ∀ v, v ∈ M ↔ v ∈ marks)
    (pieces : List (List ℕ))
    (h : (∀ l ∈ pieces, l.Nodup ∧
        l.IsChain (fun u w => u ≠ w ∧ (K.label {u, w}).map Sigma.fst = some 2) ∧
        ∀ v ∈ l, v ∈ marks ↔ l.head? = some v ∨ l.getLast? = some v) ∧
      ∀ u ∈ V, ∀ w ∈ V, u ≠ w → (K.label {u, w}).map Sigma.fst = some 2 →
        ∃ l ∈ pieces, [u, w] <:+: l) {u w : ℕ} (hw : IsWallEdge (K.mapLabel f) u w) :
    ∃ l, IsArc (K.mapLabel f) M l ∧ [u, w] <:+: l := by
  obtain ⟨hne, h2⟩ := (isWallEdge_mapLabel f).1 hw
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h2
  have hs : {u, w} ⊆ V := hV _ (mem_faces.2 (by rw [hx]; rfl))
  obtain ⟨l, hl, hi⟩ := h.2 u (hs (mem_insert_self _ _)) w
    (hs (mem_insert_of_mem (mem_singleton_self w))) hne h2
  exact ⟨l, isArc_of_table f hM (h.1 l hl), hi⟩

end FurtherTheory.RTDefect

end
