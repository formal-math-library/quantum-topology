import Canon.Clasper.Adjacent
import Canon.Clasper.TreeClasper
import Canon.Lemmas.Clasper.BoxExample
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.RankedTree

/-!
# Flat tree claspers with three and four nodes

Two tree claspers for the empty link on the hexagonal lattice: one with three nodes in a row, and
one with a node that is joined to three other nodes.
-/

open Clasper Set
open scoped Manifold

noncomputable section

namespace Published2.TreeClasper

section HexLattice

variable {nl nd nn ne : ℕ} {γ : Set (ℝ × ℂ)}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ} {h : IsHexLayout ends k m n}
  {hl : ∀ l, ∀ p ∈ leafDomain,
      hexChart (k (Sum.inl l)) (m (Sum.inl l)) (n (Sum.inl l)) p ∉ γ}
  {hn : ∀ v, ∀ p ∈ nodeDomain, hexChart (k (Sum.inr (Sum.inr v))) (m (Sum.inr (Sum.inr v)))
      (n (Sum.inr (Sum.inr v))) p ∉ γ}
  {hd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) p ∈
        γ ↔ p.2 ∈ F}

/-- Two constituents of a flat graph clasper on the hexagonal lattice are adjacent exactly if they
lie at ends of the same edge. -/
theorem adjacent_hexLatticeClasper_iff (c c' : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    (hexLatticeClasper γ ends k m n h hl hn hd).toBoxedClasper.Adjacent c c' ↔
      ∃ e b b', endConstituent (ends.symm (e, b)) = c ∧
        endConstituent (ends.symm (e, b')) = c' := by
  have key := (isAtlas_hexLattice γ ends k m n h hl hn hd).edge_inter_nonempty_iff_exists
  constructor
  · rintro ⟨e, hc, hc'⟩
    obtain ⟨b, hb⟩ := (key e c).1 hc
    obtain ⟨b', hb'⟩ := (key e c').1 hc'
    exact ⟨e, b, b', hb, hb'⟩
  · rintro ⟨e, b, b', hb, hb'⟩
    exact ⟨e, (key e c).2 ⟨b, hb⟩, (key e c').2 ⟨b', hb'⟩⟩

/-- A flat graph clasper on the hexagonal lattice whose edges are numbered outwards, from the edge
`0` at a disk-leaf, is a tree clasper. -/
theorem isTree_hexLatticeClasper (v₀ : Fin nn)
    (hc : ∀ c, Relation.ReflTransGen (IsJoined ends) (Sum.inr (Sum.inr v₀)) c)
    (hrank : ∀ x y, (ends y).2 = true → (ends x).1 ≠ (ends y).1 →
      endConstituent x = endConstituent y → (ends y).1 < (ends x).1)
    (e₀ : Fin ne) (hroot : ∀ v s, ends (Sum.inr (Sum.inr (v, s))) ≠ (e₀, false))
    (hhome : ∀ e, e ≠ e₀ → ∃ y, (ends y).2 = true ∧ (ends y).1 ≠ e ∧
      endConstituent y = endConstituent (ends.symm (e, false))) :
    (hexLatticeClasper γ ends k m n h hl hn hd).IsTree := by
  refine ⟨⟨?_, isPreconnected_carrier_hexLatticeClasper _ hc⟩,
    (isAtlas_hexLattice γ ends k m n h hl hn hd).simplyConnectedSpace_of_rank
      (fun e => ne - e) (fun a b hab => Fin.ext ?_) (fun x y hy hne hxy => ?_) e₀ hroot hhome⟩
  · exact ⟨hexChart (k (Sum.inr (Sum.inr v₀))) (m (Sum.inr (Sum.inr v₀)))
      (n (Sum.inr (Sum.inr v₀))) (slotRot 0 (0, 2)),
      Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v₀, _, (slotRot_two_mem_stdAnnulus 0).1, rfl⟩))⟩
  · have := a.2
    have := b.2
    dsimp only at hab
    omega
  · have := hrank x y hy hne hxy
    have := (ends x).1.2
    rw [Fin.lt_def] at *
    omega

end HexLattice

/-! ### A tree with three nodes in a row -/

/-- The incidences of the tree with the nodes `1`, `0`, `2` in a row: the node `0` carries the
disk-leaf `4`, and each of the other nodes carries two disk-leaves. -/
def rowEnds : Fin 0 ⊕ Fin 5 ⊕ Fin 3 × Fin 3 ≃ Fin 7 × Bool where
  toFun := Sum.elim (fun l => l.elim0) (Sum.elim
    ![(0, false), (4, true), (5, true), (6, true), (3, true)]
    (fun vs => ![![(1, true), (2, false), (3, false)], ![(1, false), (0, true), (4, false)],
      ![(2, true), (5, false), (6, false)]] vs.1 vs.2))
  invFun eb := if eb.2 then
      ![.inr (.inr (1, 1)), .inr (.inr (0, 0)), .inr (.inr (2, 0)), .inr (.inl 4), .inr (.inl 1),
        .inr (.inl 2), .inr (.inl 3)] eb.1
    else ![.inr (.inl 0), .inr (.inr (1, 0)), .inr (.inr (0, 1)), .inr (.inr (0, 2)),
      .inr (.inr (1, 2)), .inr (.inr (2, 1)), .inr (.inr (2, 2))] eb.1
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of this tree. -/
def rowDir : Fin 0 ⊕ Fin 5 ⊕ Fin 3 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![8, 10, 10, 12, 7] ![0, 3, 5])

/-- The first lattice coordinates of the centres of its charts. -/
def rowRe : Fin 0 ⊕ Fin 5 ⊕ Fin 3 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![3, 3, 0, -3, -1] ![0, 2, -1])

/-- The second lattice coordinates of the centres of its charts. -/
def rowIm : Fin 0 ⊕ Fin 5 ⊕ Fin 3 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![-1, 1, 2, 1, -1] ![0, 0, 1])

/-- The flat tree clasper for the empty link with the nodes `1`, `0`, `2` in a row. -/
def rowTree : Clasper.TreeClasper
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
    (∅ : Set (ℝ × ℂ)) where
  toGraphClasper := hexLatticeClasper ∅ rowEnds rowDir rowRe rowIm (by decide) (fun _ _ _ => id)
    (fun _ _ _ => id) (fun _ => ⟨∅, by simp, by simp⟩)
  isTree := by
    refine isTree_hexLatticeClasper 0 (fun c => ?_) (by decide) 0 (by decide) (by decide)
    have h1 : ∀ c, IsJoined rowEnds (.inr (.inr 0)) c ∨ IsJoined rowEnds (.inr (.inr 1)) c ∨
        IsJoined rowEnds (.inr (.inr 2)) c := by decide
    have h2 : ∀ v, v ≠ 0 → IsJoined rowEnds (.inr (.inr 0)) (.inr (.inr v)) := by decide
    rcases h1 c with h | h | h
    · exact .single h
    · exact .tail (.single (h2 1 (by decide))) h
    · exact .tail (.single (h2 2 (by decide))) h

/-- Two constituents of this tree clasper are adjacent exactly if they lie at ends of one edge. -/
theorem adjacent_rowTree_iff (c c' : Fin 0 ⊕ Fin 5 ⊕ Fin 3) :
    rowTree.toBoxedClasper.Adjacent c c' ↔
      ∃ e b b', endConstituent (rowEnds.symm (e, b)) = c ∧
        endConstituent (rowEnds.symm (e, b')) = c' :=
  adjacent_hexLatticeClasper_iff (h := by decide) (hl := fun _ _ _ => id) (hn := fun _ _ _ => id)
    (hd := fun _ => ⟨∅, by simp, by simp⟩) c c'

/-! ### A tree with a node joined to three nodes -/

/-- The incidences of the tree with a node `0` that is joined to the nodes `1`, `2`, `3`, each of
which carries two disk-leaves. -/
def starEnds : Fin 0 ⊕ Fin 6 ⊕ Fin 4 × Fin 3 ≃ Fin 9 × Bool where
  toFun := Sum.elim (fun l => l.elim0) (Sum.elim
    ![(0, false), (4, true), (5, true), (6, true), (7, true), (8, true)]
    (fun vs => ![![(1, true), (2, false), (3, false)], ![(1, false), (0, true), (4, false)],
      ![(2, true), (5, false), (6, false)], ![(3, true), (7, false), (8, false)]] vs.1 vs.2))
  invFun eb := if eb.2 then
      ![.inr (.inr (1, 1)), .inr (.inr (0, 0)), .inr (.inr (2, 0)), .inr (.inr (3, 0)),
        .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)] eb.1
    else ![.inr (.inl 0), .inr (.inr (1, 0)), .inr (.inr (0, 1)), .inr (.inr (0, 2)),
      .inr (.inr (1, 2)), .inr (.inr (2, 1)), .inr (.inr (2, 2)), .inr (.inr (3, 1)),
      .inr (.inr (3, 2))] eb.1
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of this tree. -/
def starDir : Fin 0 ⊕ Fin 6 ⊕ Fin 4 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![8, 10, 10, 12, 12, 14] ![0, 3, 5, 7])

/-- The first lattice coordinates of the centres of its charts. -/
def starRe : Fin 0 ⊕ Fin 6 ⊕ Fin 4 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![3, 3, 0, -3, -3, 0] ![0, 2, -1, -1])

/-- The second lattice coordinates of the centres of its charts. -/
def starIm : Fin 0 ⊕ Fin 6 ⊕ Fin 4 → ℤ :=
  Sum.elim (fun l => l.elim0) (Sum.elim ![-1, 1, 2, 1, -1, -2] ![0, 0, 1, -1])

/-- The flat tree clasper for the empty link with a node joined to three other nodes. -/
def starTree : Clasper.TreeClasper
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
    (∅ : Set (ℝ × ℂ)) where
  toGraphClasper := hexLatticeClasper ∅ starEnds starDir starRe starIm (by decide)
    (fun _ _ _ => id) (fun _ _ _ => id) (fun _ => ⟨∅, by simp, by simp⟩)
  isTree := by
    refine isTree_hexLatticeClasper 0 (fun c => ?_) (by decide) 0 (by decide) (by decide)
    have h1 : ∀ c, IsJoined starEnds (.inr (.inr 0)) c ∨ ∃ v, v ≠ 0 ∧
        IsJoined starEnds (.inr (.inr v)) c := by decide
    have h2 : ∀ v, v ≠ 0 → IsJoined starEnds (.inr (.inr 0)) (.inr (.inr v)) := by decide
    rcases h1 c with h | ⟨v, hv, h⟩
    · exact .single h
    · exact .tail (.single (h2 v hv)) h

/-- Two constituents of this tree clasper are adjacent exactly if they lie at ends of one edge. -/
theorem adjacent_starTree_iff (c c' : Fin 0 ⊕ Fin 6 ⊕ Fin 4) :
    starTree.toBoxedClasper.Adjacent c c' ↔
      ∃ e b b', endConstituent (starEnds.symm (e, b)) = c ∧
        endConstituent (starEnds.symm (e, b')) = c' :=
  adjacent_hexLatticeClasper_iff (h := by decide) (hl := fun _ _ _ => id) (hn := fun _ _ _ => id)
    (hd := fun _ => ⟨∅, by simp, by simp⟩) c c'

end Published2.TreeClasper
