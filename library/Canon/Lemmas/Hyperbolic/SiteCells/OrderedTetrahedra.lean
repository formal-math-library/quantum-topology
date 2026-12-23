/-
The chains of four cells of a system of sites, enumerated in increasing order.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Tetrahedra

/-!
# Ordered tetrahedra of a system of sites

A chain of four cells is enumerated by the number of independent equations that cut out a cell,
so the vertices of the tetrahedra carry one of four colours: the first is a single site and the
others lie in the open cone. Two tetrahedra with a common face therefore agree in the numbering of
its vertices, and each face of a tetrahedron lies in exactly one other with the same colours.

## Main results

* `Hyperbolic.SiteCells.Sites.Tetrahedron.finrank_cellSpace`: the colour is the codimension.
* `Hyperbolic.SiteCells.Sites.Tetrahedron.existsUnique_neighbour`: each face has one neighbour.
* `Hyperbolic.SiteCells.Sites.exists_tetrahedron_range_supset`: every chain is part of one.
-/

noncomputable section

open Set

namespace Hyperbolic.SiteCells

/-- The space of Hermitian matrices has dimension four. -/
theorem finrank_space : Module.finrank ℝ Space = 4 := by
  simp [Complex.finrank_real_complex]

namespace Sites

variable {ι : Type*} {S : Sites ι}

variable (S) in
/-- A strictly increasing sequence of `k + 1` cells. -/
@[ext]
structure Flag (k : ℕ) where
  /-- The cell at a vertex. -/
  vertex : Fin (k + 1) → Finset ι
  strictMono_vertex : StrictMono vertex
  isCell_vertex : ∀ i, S.IsCell (vertex i)

namespace Flag

variable {k : ℕ}

/-- A vertex other than the first has several sites. -/
theorem one_lt_card_vertex (f : S.Flag k) {i : Fin (k + 1)} (hi : i ≠ 0) :
    1 < (f.vertex i).card :=
  (Nat.one_le_iff_ne_zero.2 (Finset.card_pos.2 (f.isCell_vertex 0).nonempty).ne').trans_lt
    (Finset.card_lt_card (f.strictMono_vertex (Fin.pos_iff_ne_zero.2 hi)))

/-- A vertex other than the first has its centre in the open cone. -/
theorem centre_mem_future (f : S.Flag k) (C : S.Centres) {i : Fin (k + 1)} (hi : i ≠ 0) :
    C.centre (f.vertex i) ∈ future :=
  (C.centre_spec _ (f.isCell_vertex i) (f.one_lt_card_vertex hi)).1

end Flag

variable (S) in
/-- A strictly increasing sequence of four cells. -/
abbrev Tetrahedron : Type _ := S.Flag 3

namespace Tetrahedron

open Centres

variable (T : S.Tetrahedron)

/-- The four cells as a set. -/
def cells : Finset (Finset ι) :=
  open Classical in Finset.univ.image T.vertex

/-- The cell at a vertex belongs to the set of cells. -/
theorem vertex_mem_cells (i : Fin 4) : T.vertex i ∈ T.cells := by
  classical
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

/-- Membership in the set of cells. -/
theorem mem_cells {A : Finset ι} : A ∈ T.cells ↔ ∃ i, T.vertex i = A := by
  classical
  simp [cells]

/-- The four cells form a chain. -/
theorem isChainOfCells_cells : IsChainOfCells S T.cells := by
  refine ⟨⟨_, T.vertex_mem_cells 0⟩, fun A hA => ?_, fun A hA B hB => ?_⟩
  · obtain ⟨i, rfl⟩ := T.mem_cells.1 hA
    exact T.isCell_vertex i
  · obtain ⟨i, rfl⟩ := T.mem_cells.1 hA
    obtain ⟨j, rfl⟩ := T.mem_cells.1 hB
    exact (le_total i j).imp (fun h => T.strictMono_vertex.monotone h)
      fun h => T.strictMono_vertex.monotone h

/-- There are four cells. -/
theorem card_cells : T.cells.card = 4 := by
  classical
  rw [cells, Finset.card_image_of_injective _ T.strictMono_vertex.injective, Finset.card_univ,
    Fintype.card_fin]

/-- **The colour is the codimension** of the subspace of agreement of the cell. -/
theorem finrank_cellSpace (C : S.Centres) (i : Fin 4) :
    Module.finrank ℝ (S.cellSpace (T.vertex i)) = 4 - (i : ℕ) := by
  have hlt : ∀ i j : Fin 4, i < j → Module.finrank ℝ (S.cellSpace (T.vertex j)) <
      Module.finrank ℝ (S.cellSpace (T.vertex i)) := fun i j hij =>
    Submodule.finrank_lt_finrank_of_lt
      (C.cellSpace_lt (T.isCell_vertex i) (T.strictMono_vertex hij))
  have htop : Module.finrank ℝ (S.cellSpace (T.vertex 0)) ≤ 4 :=
    (Submodule.finrank_le _).trans_eq finrank_space
  have hbot : 0 < Module.finrank ℝ (S.cellSpace (T.vertex 3)) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨_, C.centre_mem_cellSpace (T.isCell_vertex 3)⟩, fun h =>
        (C.centre_mem_causal (T.isCell_vertex 3)).2 (congrArg Subtype.val h)⟩
  have h01 := hlt 0 1 (by decide)
  have h12 := hlt 1 2 (by decide)
  have h23 := hlt 2 3 (by decide)
  fin_cases i <;> simp <;> omega

/-- The four centres are linearly independent. -/
theorem linearIndependent (C : S.Centres) :
    LinearIndependent ℝ fun i => C.centre (T.vertex i) :=
  (linearIndependent_centre C T.isChainOfCells_cells).comp
    (fun i => (⟨T.vertex i, T.vertex_mem_cells i⟩ : T.cells))
    fun _ _ h => T.strictMono_vertex.injective (congrArg Subtype.val h)

/-- Tetrahedra with the same cells are equal. -/
theorem eq_of_cells_eq (C : S.Centres) {T T' : S.Tetrahedron} (h : T.cells = T'.cells) :
    T = T' := by
  refine Flag.ext (funext fun i => ?_)
  obtain ⟨j, hj⟩ := T'.mem_cells.1 (h ▸ T.vertex_mem_cells i)
  have e := T'.finrank_cellSpace C j
  rw [hj, T.finrank_cellSpace C i] at e
  obtain rfl : i = j := Fin.ext (by omega)
  exact hj.symm

end Tetrahedron

open Centres

/-- A chain of four cells is the set of cells of a tetrahedron. -/
theorem exists_tetrahedron_cells_eq {σ : Finset (Finset ι)} (h : IsChainOfCells S σ)
    (h4 : σ.card = 4) : ∃ T : S.Tetrahedron, T.cells = σ := by
  classical
  have hinj : Set.InjOn Finset.card (σ : Set (Finset ι)) := fun A hA B hB e => by
    rcases h.chain A hA B hB with hs | hs
    exacts [Finset.eq_of_subset_of_card_le hs e.ge, (Finset.eq_of_subset_of_card_le hs e.le).symm]
  have hmem : ∀ i, ∃ A ∈ σ, A.card = (σ.image Finset.card).orderEmbOfFin
      (by rw [Finset.card_image_of_injOn hinj, h4]) i := fun i =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ _ i)
  choose v hv hvc using hmem
  have hmono : StrictMono v := fun i j hij => by
    have hc : (v i).card < (v j).card := by
      rw [hvc, hvc]; exact (Finset.orderEmbOfFin _ _).strictMono hij
    refine Finset.ssubset_iff_subset_ne.2
      ⟨(h.chain _ (hv i) _ (hv j)).resolve_right fun hs => ?_, fun e => hc.ne (by rw [e])⟩
    exact hc.not_ge (Finset.card_le_card hs)
  refine ⟨⟨v, hmono, fun i => h.isCell _ (hv i)⟩, Finset.eq_of_subset_of_card_le
    (fun A hA => ?_) (by rw [h4, Tetrahedron.card_cells])⟩
  obtain ⟨i, rfl⟩ := (Tetrahedron.mem_cells _).1 hA
  exact hv i

/-- Every chain is part of the chain of a tetrahedron. -/
theorem exists_tetrahedron_range_supset (C : S.Centres) {σ : Finset (Finset ι)}
    (h : IsChainOfCells S σ) : ∃ T : S.Tetrahedron, σ ⊆ T.cells := by
  obtain ⟨τ, hτ, hτ4, hsub⟩ := h.exists_superset C
  obtain ⟨T, rfl⟩ := exists_tetrahedron_cells_eq hτ hτ4
  exact ⟨T, hsub⟩

namespace Tetrahedron

/-- **Each face has one neighbour**, which numbers the vertices of the face in the same way. -/
theorem existsUnique_neighbour (C : S.Centres) (T : S.Tetrahedron) (i : Fin 4) :
    ∃! T' : S.Tetrahedron, T' ≠ T ∧ ∀ j, j ≠ i → T'.vertex j = T.vertex j := by
  classical
  set σ := T.cells.erase (T.vertex i) with hσ
  have hσ3 : σ.card = 3 := by
    rw [hσ, Finset.card_erase_of_mem (T.vertex_mem_cells i), T.card_cells]
  have hchain : IsChainOfCells S σ :=
    T.isChainOfCells_cells.subset (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
  obtain ⟨e₁, e₂, hne, he₁, he₂, hc₁, hc₂, hall⟩ := exists_two_completions C hchain hσ3
  have hT : T.vertex i = e₁ ∨ T.vertex i = e₂ :=
    hall _ (Finset.notMem_erase _ _)
      (by rw [hσ, Finset.insert_erase (T.vertex_mem_cells i)]; exact T.isChainOfCells_cells)
  obtain ⟨e, hei, he, hc, hall'⟩ : ∃ e, e ≠ T.vertex i ∧ e ∉ σ ∧ IsChainOfCells S (insert e σ) ∧
      ∀ e', e' ∉ σ → IsChainOfCells S (insert e' σ) → e' = T.vertex i ∨ e' = e := by
    rcases hT with h | h
    · exact ⟨e₂, h ▸ hne.symm, he₂, hc₂, h ▸ hall⟩
    · exact ⟨e₁, h ▸ hne, he₁, hc₁, fun e' a b => (hall e' a b).symm.imp_left fun x => x.trans
        h.symm⟩
  obtain ⟨T', hT'⟩ := exists_tetrahedron_cells_eq hc
    (by rw [Finset.card_insert_of_notMem he, hσ3])
  have hpos : ∀ j, j ≠ i → T'.vertex j = T.vertex j := fun j hj => by
    obtain ⟨l, hl⟩ := T'.mem_cells.1 (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2
      ⟨fun e => hj (T.strictMono_vertex.injective e), T.vertex_mem_cells j⟩))
    have h := T'.finrank_cellSpace C l
    rw [hl, T.finrank_cellSpace C j] at h
    rwa [show l = j from Fin.ext (by omega)] at hl
  refine ⟨T', ⟨fun h => hei ?_, hpos⟩, ?_⟩
  · have he' : e ∈ T.cells := h ▸ hT'.symm ▸ Finset.mem_insert_self e σ
    by_contra hne'
    exact he (Finset.mem_erase.2 ⟨hne', he'⟩)
  rintro T'' ⟨hne'', hpos''⟩
  have hsub : σ ⊆ T''.cells := fun A hA => by
    obtain ⟨hAne, hA⟩ := Finset.mem_erase.1 hA
    obtain ⟨j, rfl⟩ := T.mem_cells.1 hA
    exact T''.mem_cells.2 ⟨j, hpos'' j fun h => hAne (by rw [h])⟩
  obtain ⟨e'', he''⟩ : ∃ e'', T''.cells \ σ = {e''} :=
    Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset hsub, T''.card_cells, hσ3])
  have hins : insert e'' σ = T''.cells := by
    rw [Finset.insert_eq, ← he'', Finset.sdiff_union_of_subset hsub]
  have hnot : e'' ∉ σ :=
    (Finset.mem_sdiff.1 (he''.symm ▸ Finset.mem_singleton_self e'')).2
  rcases hall' e'' hnot (hins.symm ▸ T''.isChainOfCells_cells) with rfl | rfl
  · exact absurd (eq_of_cells_eq C (by
      rw [← hins, hσ, Finset.insert_erase (T.vertex_mem_cells i)])) hne''
  · exact eq_of_cells_eq C (hins.symm.trans hT'.symm)

/-- The neighbour at the face opposite to a vertex. -/
def neighbour (C : S.Centres) (T : S.Tetrahedron) (i : Fin 4) : S.Tetrahedron :=
  (existsUnique_neighbour C T i).choose

/-- A neighbour is another tetrahedron. -/
theorem neighbour_ne (C : S.Centres) (T : S.Tetrahedron) (i : Fin 4) : neighbour C T i ≠ T :=
  (existsUnique_neighbour C T i).choose_spec.1.1

/-- A neighbour has the same other vertices. -/
theorem neighbour_vertex (C : S.Centres) (T : S.Tetrahedron) {i j : Fin 4} (hj : j ≠ i) :
    (neighbour C T i).vertex j = T.vertex j :=
  (existsUnique_neighbour C T i).choose_spec.1.2 j hj

/-- Another tetrahedron with the same other vertices is the neighbour. -/
theorem eq_neighbour (C : S.Centres) {T T' : S.Tetrahedron} {i : Fin 4} (hne : T' ≠ T)
    (h : ∀ j, j ≠ i → T'.vertex j = T.vertex j) : T' = neighbour C T i :=
  (existsUnique_neighbour C T i).choose_spec.2 T' ⟨hne, h⟩

/-- Being a neighbour is mutual. -/
theorem neighbour_neighbour (C : S.Centres) (T : S.Tetrahedron) (i : Fin 4) :
    neighbour C (neighbour C T i) i = T :=
  (eq_neighbour C (neighbour_ne C T i).symm fun _ hj => (neighbour_vertex C T hj).symm).symm

end Tetrahedron

end Sites

end Hyperbolic.SiteCells
