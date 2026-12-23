/-
The fundamental group of blocks glued along rectangles.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.BlockSpans
import Canon.Lemmas.FundamentalGroup.FreeOfSheets

/-!
# The fundamental group of blocks

A connected union of `b` blocks glued along `k` pairs of rectangles has a free fundamental group
of rank `1 - b + k`.  The blocks merge to a single one.  Cut along its rectangles, the union is a
block without its arcs, which is contractible; the thickened rectangles are contractible too, and
each meets the cut union in the two sides of its rectangle.

## Main result

* `FurtherTheory.exists_mulEquiv_freeGroup_of_blocks`
-/

open Set Topology Metric SkeinStructure.Guts SkeinStructure.Guts.Blocks
open scoped unitInterval

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] [T2Space X] {P W : Set X}

/-- A single block glued to itself along `k` pairs of rectangles has a free fundamental group of
rank `k`. -/
theorem nonempty_mulEquiv_freeGroup_of_single {k : ℕ} (B : Blocks P W 1 k) {y : ↥W}
    (hy : y ∈ B.blockMap 0 '' {p | p.1 ∈ B.core 0}) :
    Nonempty (FundamentalGroup ↥W y ≃* FreeGroup (Fin k)) := by
  obtain ⟨N, hN⟩ := B.exists_isThickening
  let S : Fin k × Bool → Set ↥W := fun j => B.blockMap 0 ''
    {p | p.1 ∈ {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ N j ∧ z ∈ B.core 0}}
  have h0 : ∀ r : Fin 1, r = 0 := fun r => Subsingleton.elim r 0
  have hsurj : ∀ x : ↥W, ∃ p, B.blockMap 0 p = x := fun x => by
    obtain ⟨⟨r, p⟩, rfl⟩ := B.surjective_cover x
    exact ⟨p, by rw [← h0 r]; rfl⟩
  have hcore : ∀ p, B.blockMap 0 p ∈ B.blockMap 0 '' {p | p.1 ∈ B.core 0} ↔ p.1 ∈ B.core 0 :=
    fun p => blockMap_mem_image_core.trans (and_iff_right rfl)
  have hrect : ∀ e p, B.blockMap 0 p ∈
      ⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)} ↔
      ∃ s, (p.1 : ℂ) ∈ N (e, s) := fun e p =>
    hN.blockMap_mem_image.trans (exists_congr fun s => and_iff_right (h0 _))
  have hS : ∀ j p, B.blockMap 0 p ∈ S j ↔ (p.1 : ℂ) ∈ N j ∧ p.1 ∈ B.core 0 := fun j p =>
    ⟨fun ⟨q, hq, h⟩ => (B.eq_of_mem_core hq.2 h).2 ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have hopen : ∀ {U : Set ↥W}, IsOpen (B.blockMap 0 ⁻¹' U) → IsOpen U := fun h =>
    B.isOpen_of_forall fun r => h0 r ▸ h
  have hN' : ∀ j, IsOpen {p : closedBall (0 : ℂ) 1 × I | (p.1 : ℂ) ∈ N j} := fun j =>
    (hN.isOpen j).preimage (continuous_subtype_val.comp continuous_fst)
  have hc : IsOpen {p : closedBall (0 : ℂ) 1 × I | p.1 ∈ B.core 0} :=
    (B.isOpen_core 0).preimage continuous_fst
  have hYo : IsOpen (B.blockMap 0 '' {p | p.1 ∈ B.core 0}) :=
    hopen (by
      rw [show B.blockMap 0 ⁻¹' (B.blockMap 0 '' {p | p.1 ∈ B.core 0}) = _ from ext hcore]
      exact hc)
  have hSo : ∀ j, IsOpen (S j) := fun j => hopen (by
    rw [show B.blockMap 0 ⁻¹' S j = _ from ext (hS j)]
    exact (hN' j).inter hc)
  have hSc : ∀ j, IsPathConnected (S j) := fun j => by
    have := contractibleSpace_over (B.convex_core (hN.convex j) 0)
      (h0 (B.owner j) ▸ hN.exists_near j)
    have := contractibleSpace_image (B.blockMap 0) (ext (hS j))
      fun p hp q _ h => (B.eq_of_mem_core hp.2 h).2
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hd : ∀ {i j}, i ≠ j → Disjoint (N i) (N j) := fun h =>
    hN.disjoint h ((h0 _).trans (h0 _).symm)
  have := FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets_univ
    (Y₀ := B.blockMap 0 '' {p | p.1 ∈ B.core 0})
    (O := fun e => ⋃ s : Bool, B.blockMap (B.owner (e, s)) '' {p | (p.1 : ℂ) ∈ N (e, s)})
    (Sm := fun e => S (e, false)) (Sp := fun e => S (e, true)) (y₀ := y)
    hYo (fun e => hopen ?_) ?_ ?_ (fun e => ?_) ?_ (fun e => hSo _) (fun e => hSo _) ?_ ?_
    (fun e => hSc _) (fun e => hSc _) hy
  · exact ⟨this.choose⟩
  · rw [show B.blockMap 0 ⁻¹' _ = ⋃ s, {p : closedBall (0 : ℂ) 1 × I | (p.1 : ℂ) ∈ N (e, s)} from
      ext fun p => by rw [mem_preimage, hrect, mem_iUnion]; rfl]
    exact isOpen_iUnion fun s => hN' _
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := hsurj x
    by_cases hp : p.1 ∈ B.core 0
    · exact Or.inl (mem_image_of_mem _ hp)
    · simp only [Blocks.core, mem_ofPred_eq, not_forall, not_not, mem_range, exists_prop] at hp
      obtain ⟨⟨e, s⟩, -, t, ht⟩ := hp
      exact Or.inr (mem_iUnion.2 ⟨e, (hrect e p).2 ⟨s, ht ▸ hN.arc_mem _ t⟩⟩)
  · have := contractibleSpace_over (T := B.core 0) (by simpa using B.convex_core convex_univ 0)
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, B.mem_core_of_norm_lt (by simp)⟩
    have := contractibleSpace_image (B.blockMap 0) (ext hcore)
      fun p hp q _ h => (B.eq_of_mem_core hp h).2
    exact SimplyConnectedSpace.ofContractible _
  · have := hN.contractibleSpace_rectangle e
    exact SimplyConnectedSpace.ofContractible _
  · refine fun e e' hne => disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨s, h⟩ := (hrect e p).1 hx
    obtain ⟨s', h'⟩ := (hrect e' p).1 hx'
    exact disjoint_left.1 (hd fun h => hne (congrArg Prod.fst h)) h h'
  · refine fun e => ext fun x => ?_
    obtain ⟨p, rfl⟩ := hsurj x
    rw [mem_inter_iff, hrect, hcore, mem_union, hS, hS, ← or_and_right, Bool.exists_bool]
  · refine fun e => disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, rfl⟩ := hsurj x
    exact disjoint_left.1 (hd (by simp)) ((hS _ _).1 hx).1 ((hS _ _).1 hx').1

/-- **The fundamental group of blocks.**  A connected union of `b` blocks glued along `k` pairs of
rectangles has a free fundamental group of rank `1 - b + k`. -/
theorem exists_mulEquiv_freeGroup_of_blocks {b k : ℕ} (B : Blocks P W b k) (hW : IsConnected W)
    (x : ↥W) :
    ∃ n : ℕ, (n : ℤ) - 1 = k - b ∧ Nonempty (FundamentalGroup ↥W x ≃* FreeGroup (Fin n)) := by
  obtain ⟨r, p, -⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset x.2)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 r.pos)
  obtain ⟨n, B', hn⟩ := exists_single hW.isPreconnected B
  have hs : Function.Surjective (B'.blockMap 0) := fun y => by
    obtain ⟨⟨r, p⟩, rfl⟩ := B'.surjective_cover y
    exact ⟨p, by rw [← Subsingleton.elim r 0]; rfl⟩
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall 0 1).isPathConnected (nonempty_closedBall.2 zero_le_one))
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc 0 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have := hs.pathConnectedSpace (B'.blockMap 0).continuous
  obtain ⟨e⟩ := nonempty_mulEquiv_freeGroup_of_single B' (mem_image_of_mem _
    (show ((⟨0, mem_closedBall_self zero_le_one⟩, 0) : closedBall (0 : ℂ) 1 × I).1 ∈ B'.core 0
      from B'.mem_core_of_norm_lt (by simp)))
  exact ⟨n, hn, ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _).trans e⟩⟩

end FurtherTheory
