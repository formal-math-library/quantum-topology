/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusShifts
import Canon.Lemmas.KTheory.Sections.Pieces
import Mathlib.Topology.LocallyClosed

/-!
# Pieces of a space cut by closed invariant subsets

For closed invariant subsets `K i`, such as the subtori where one coordinate of a torus is zero,
the piece of disjoint sets of indices `C`, `Z` is in `K i` for `i` in `Z` and off `K i` for `i`
outside `C ∪ Z`.  A piece is cut by each index of `C` into two smaller ones.  If on the smallest
pieces the boundaries are `1 - tᵢ` after bijective shifts, the classes of the open cell that die
on the whole space are the relations of the shifts.

## Main definitions

* `KTheory.piece`: the pieces.

## Main results

* `KTheory.piece_isCut`: the cuts.
* `KTheory.CompactOperatorBundle.pushK_piece_eq_zero_iff`: the kernel of the cell.
-/

open Topology

noncomputable section

namespace KTheory

variable {G X ι : Type*} [Group G] [MulAction G X]

/-- The points in `K i` for `i` in `Z` and off `K i` for `i` outside `C` and `Z`, stable under
the group. -/
def piece (K : ι → SubMulAction G X) (C Z : Finset ι) : SubMulAction G X where
  carrier := {x | (∀ i ∈ Z, x ∈ K i) ∧ ∀ i, i ∉ C → i ∉ Z → x ∉ K i}
  smul_mem' g x hx := ⟨fun i hi => (K i).smul_mem g (hx.1 i hi), fun i hC hZ h => hx.2 i hC hZ
    (by simpa using (K i).smul_mem g⁻¹ h)⟩

variable {K : ι → SubMulAction G X}

theorem mem_piece {C Z : Finset ι} {x : X} :
    x ∈ piece K C Z ↔ (∀ i ∈ Z, x ∈ K i) ∧ ∀ i, i ∉ C → i ∉ Z → x ∉ K i :=
  Iff.rfl

variable [TopologicalSpace X] [Finite ι] (hK : ∀ i, IsClosed (K i : Set X))

include hK

/-- Pieces are locally closed. -/
theorem isLocallyClosed_piece (C Z : Finset ι) : IsLocallyClosed (piece K C Z : Set X) := by
  refine ⟨⋂ i ∈ {i | i ∉ C ∧ i ∉ Z}, (K i : Set X)ᶜ, ⋂ i ∈ Z, (K i : Set X),
    (Set.toFinite _).isOpen_biInter fun i _ => (hK i).isOpen_compl,
    isClosed_biInter fun i _ => hK i, Set.ext fun x => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq,
    SetLike.mem_coe, mem_piece, and_imp]
  exact and_comm

/-- Pieces of a locally compact space are locally compact. -/
theorem locallyCompactSpace_piece [T2Space X] [LocallyCompactSpace X] (C Z : Finset ι) :
    LocallyCompactSpace (piece K C Z) :=
  (isLocallyClosed_piece hK C Z).locallyCompactSpace

omit hK [TopologicalSpace X] [Finite ι] in
/-- A piece is in the piece with more free indices. -/
theorem piece_subset {C C' : Finset ι} (h : C ⊆ C') (Z : Finset ι) :
    (piece K C Z : Set X) ⊆ piece K C' Z :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i fun hc => hi (h hc)⟩

/-- A piece is open in the piece with more free indices. -/
theorem isOpenEmbedding_piece {C C' : Finset ι} (h : C ⊆ C') (Z : Finset ι) :
    IsOpenEmbedding (Set.inclusion (piece_subset (K := K) h Z)) := by
  refine IsOpenEmbedding.inclusion (piece_subset h Z) ?_
  rw [show (Subtype.val ⁻¹' (piece K C Z : Set X) : Set (piece K C' Z : Set X)) =
      Subtype.val ⁻¹' ⋂ i ∈ {i | i ∉ C ∧ i ∉ Z}, (K i : Set X)ᶜ from Set.ext fun x => by
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_piece, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_compl_iff, and_imp]
    exact ⟨fun hx i hC hZ => hx.2 i hC hZ, fun hx => ⟨x.2.1, hx⟩⟩]
  exact ((Set.toFinite _).isOpen_biInter fun i _ => (hK i).isOpen_compl).preimage
    continuous_subtype_val

variable [DecidableEq ι]

/-- An index of a piece cuts it into the part off its set and the part in it. -/
theorem piece_isCut {C Z : Finset ι} {i : ι} (hC : i ∉ C) (hZ : i ∉ Z) :
    CompactOperatorBundle.IsCut (piece K C Z) (piece K (insert i C) Z)
      (piece K C (insert i Z)) := by
  have hsub : (piece K C (insert i Z) : Set X) ⊆ piece K (insert i C) Z := fun x hx =>
    ⟨fun k hk => hx.1 k (Finset.mem_insert_of_mem hk), fun k hk hk' => hx.2 k
      (fun h => hk (Finset.mem_insert_of_mem h)) fun h => (Finset.mem_insert.1 h).elim
        (fun h => hk (h ▸ Finset.mem_insert_self i C)) hk'⟩
  refine ⟨piece_subset (Finset.subset_insert i C) Z, hsub, fun x hx => ?_, ?_,
    isOpenEmbedding_piece hK (Finset.subset_insert i C) Z, ⟨IsEmbedding.inclusion hsub, ?_⟩⟩
  · by_cases h : x ∈ K i
    · exact Or.inr ⟨fun k hk => (Finset.mem_insert.1 hk).elim (fun e => e ▸ h) (hx.1 k),
        fun k hk hk' => hx.2 k (fun he => (Finset.mem_insert.1 he).elim
          (fun e => hk' (Finset.mem_insert.2 (Or.inl e))) hk)
          fun he => hk' (Finset.mem_insert_of_mem he)⟩
    · exact Or.inl ⟨hx.1, fun k hk hk' => if e : k = i then e ▸ h else
        hx.2 k (fun he => (Finset.mem_insert.1 he).elim e hk) hk'⟩
  · exact Set.disjoint_left.2 fun x hx hx' => hx.2 i hC hZ (hx'.1 i (Finset.mem_insert_self i Z))
  · rw [Set.range_inclusion hsub]
    rw [show {x : (piece K (insert i C) Z : Set X) | (x : X) ∈ (piece K C (insert i Z) : Set X)} =
        Subtype.val ⁻¹' (K i : Set X) from Set.ext fun x => ⟨fun h => h.1 i
          (Finset.mem_insert_self i Z), fun h => ⟨fun k hk => (Finset.mem_insert.1 hk).elim
            (fun e => e ▸ h) (x.2.1 k), fun k hk hk' => x.2.2 k
              (fun he => (Finset.mem_insert.1 he).elim
                (fun e => hk' (Finset.mem_insert.2 (Or.inl e))) hk)
              fun he => hk' (Finset.mem_insert_of_mem he)⟩⟩]
    exact (hK i).preimage continuous_subtype_val

namespace CompactOperatorBundle

variable [TopologicalSpace G] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
  [IsTopologicalGroup G] [CompactSpace G] {H P : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P)

/-- **The classes of the cell that die on a product of circles are the relations of the shifts.**
The hypotheses: on the cells the boundary from a face is `1 - tᵢ` after a bijective shift `D`
commuting with the shifts, and `1 - tᵢ` is injective modulo the other shifts. -/
theorem pushK_piece_eq_zero_iff
    {D : ∀ Z i j, τ.PartK (piece K ∅ (insert i Z)) (j + 1) →+ τ.PartK (piece K ∅ Z) j}
    {t : ∀ Z j, ι → τ.PartK (piece K ∅ Z) j →+ τ.PartK (piece K ∅ Z) j}
    (hD : ∀ Z i j, i ∉ Z → Function.Bijective (D Z i j))
    (hDt : ∀ Z i j c, i ∉ Z → c ∉ Z → c ≠ i → ∀ x,
      D Z i j (t (insert i Z) (j + 1) c x) = t Z j c (D Z i j x))
    (hedge : ∀ Z i j (_ : i ∉ Z) (_ : LocallyCompactSpace (piece K (insert i ∅) Z))
      (z : τ.PartK (piece K ∅ (insert i Z)) (j + 1)),
      ∀ hcut : IsCut (piece K ∅ Z) (piece K (insert i ∅) Z) (piece K ∅ (insert i Z)),
      hcut.boundary j z = D Z i j z - t Z j i (D Z i j z))
    (hinj : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → C.card + Z.card < j → ∀ x,
      x - t Z j i x ∈ shiftRelations (t Z j) C → x ∈ shiftRelations (t Z j) C)
    {C Z : Finset ι} {j : ℕ} (hd : Disjoint C Z) (hle : C.card + Z.card ≤ j)
    (x : τ.PartK (piece K ∅ Z) j) :
    τ.isBundleMap_id.pushK (piece_subset (K := K) C.empty_subset Z)
        (isOpenEmbedding_piece hK C.empty_subset Z) j x = 0 ↔
      x ∈ shiftRelations (t Z j) C := by
  classical
  have hlc := fun C Z => locallyCompactSpace_piece hK C Z
  let incl : ∀ C Z j, τ.PartK (piece K ∅ Z) j →+ τ.PartK (piece K C Z) j := fun C Z j =>
    τ.isBundleMap_id.pushK (piece_subset (K := K) C.empty_subset Z)
      (isOpenEmbedding_piece hK C.empty_subset Z) j
  let ext : ∀ C Z i j, τ.PartK (piece K C Z) j →+ τ.PartK (piece K (insert i C) Z) j :=
    fun C Z i j => τ.isBundleMap_id.pushK (piece_subset (K := K) (Finset.subset_insert i C) Z)
      (isOpenEmbedding_piece hK (Finset.subset_insert i C) Z) j
  let res : ∀ C Z i j, τ.PartK (piece K (insert i C) Z) j →+
      τ.PartK (piece K C (insert i Z)) j := fun C Z i j =>
    if h : i ∉ C ∧ i ∉ Z then (piece_isCut hK h.1 h.2).pull j else 0
  let δ : ∀ C Z i j, τ.PartK (piece K C (insert i Z)) (j + 1) →+ τ.PartK (piece K C Z) j :=
    fun C Z i j => if h : i ∉ C ∧ i ∉ Z then
      (have := hlc (insert i C) Z; (piece_isCut hK h.1 h.2).boundary j) else 0
  refine (shiftRelations_eq_ker_and_surjective (incl := incl) (ext := ext) (res := res) (δ := δ)
    (D := D) (t := t) ?_ ?_ ?_ ?_ ?_ ?_ hD hDt hinj C Z j hd hle).1 x
  · exact fun Z j => IsBundleMap.bijective_pushK _ _ _ (fun y => ⟨y, rfl⟩) j
  · intro C Z i j _ _ _ x
    exact IsBundleMap.pushK_pushK _ _ _ _ _ _
      (isOpenEmbedding_piece hK (insert i C).empty_subset Z) j x
  · intro C Z i j hC hZ _ x
    have := hlc (insert i C) Z
    simp only [δ, dif_pos (And.intro hC hZ)]
    exact (piece_isCut hK hC hZ).exact_boundary_push j x
  · intro C Z i j hC hZ _ x hx
    have := hlc (insert i C) Z
    simp only [res, dif_pos (And.intro hC hZ)] at hx
    exact ((piece_isCut hK hC hZ).exact_push_pull (j + 1) x).1 hx
  · intro C Z i j hC hZ _ x
    have := hlc (insert i C) Z
    simp only [res, δ, dif_pos (And.intro hC hZ)]
    exact ((piece_isCut hK hC hZ).exact_pull_boundary j _).2 ⟨x, rfl⟩
  · intro C Z i j hC hZ _ z
    have := hlc (insert i C) Z
    have := hlc (insert i ∅) Z
    have hcut := piece_isCut hK (C := ∅) (Finset.notMem_empty i) hZ
    have hsub : insert i ∅ ⊆ insert i C := Finset.insert_subset_insert i C.empty_subset
    simp only [δ, dif_pos (And.intro hC hZ), incl]
    rw [← hedge Z i j hZ (hlc _ _) z hcut]
    exact (hcut.boundary_pushK (piece_isCut hK hC hZ) τ.isBundleMap_id (piece_subset hsub Z)
      (piece_subset C.empty_subset Z) (piece_subset C.empty_subset (insert i Z))
      (isOpenEmbedding_piece hK hsub Z) (isOpenEmbedding_piece hK C.empty_subset Z)
      (isOpenEmbedding_piece hK C.empty_subset (insert i Z)) j z).symm

end CompactOperatorBundle

end KTheory
