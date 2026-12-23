import Canon.Lemmas.Cluster.MutationFinite.Block
import Canon.Published3.Cluster.BlockDecomposable

/-!
# Block decompositions of quivers

The proof lists the vertices of a block, and bounds by two the total use that the blocks make of a
vertex, an outlet being used once and every other vertex twice.  The official blocks are embedded
in the set of vertices of the quiver, and common vertices of two blocks have to be outlets.  Both
notions of a block decomposition agree.
-/

namespace Published3.Links.BlockDecomposition

open Published3.Cluster (IsGluing gluedGraph IsBlockDecomposition IsBlockDecomposableQuiver)
open Cluster.Quiv (blockSum slotSum IsDecomposition Decomposable)

variable {V : Type*}

/-- The name of the type of a block in the proof.  The proof gives the two types III the opposite
names: its `threeB` has two edges into the outlet, as `IIIa` has here (`arrows_toQuiv`). -/
def kind : Cluster.BlockType → ClusterAlgebra.BlockType
  | .I => .one
  | .II => .two
  | .IIIa => .threeB
  | .IIIb => .threeA
  | .IV => .four
  | .V => .five

/-- The order in which the proof lists the vertices of a block. -/
def order : (t : Cluster.BlockType) → List (Fin t.card)
  | .I => ([0, 1] : List (Fin 2))
  | .II | .IIIa | .IIIb => ([0, 1, 2] : List (Fin 3))
  | .IV => ([1, 0, 2, 3] : List (Fin 4))
  | .V => ([0, 1, 2, 3, 4] : List (Fin 5))

theorem nodup_order (t : Cluster.BlockType) : (order t).Nodup := by
  cases t <;> decide

theorem mem_order {t : Cluster.BlockType} (x : Fin t.card) : x ∈ order t := by
  cases t <;> revert x <;> decide

theorem length_order (t : Cluster.BlockType) : (order t).length = (kind t).card := by
  cases t <;> rfl

/-- The block of the proof that belongs to an official block. -/
def toQuiv (b : Cluster.Block V) : Cluster.Quiv.Block V :=
  ⟨kind b.type, (order b.type).map b.vertex⟩

theorem valid_toQuiv (b : Cluster.Block V) : (toQuiv b).Valid :=
  ⟨by simp [toQuiv, length_order], (nodup_order _).map b.vertex.injective⟩

theorem toQuiv_injective : Function.Injective (toQuiv (V := V)) := by
  rintro ⟨t, v⟩ ⟨t', v'⟩ h
  have ht : t = t' := by
    have := congrArg Cluster.Quiv.Block.kind h
    cases t <;> cases t' <;> first | rfl | cases this
  subst ht
  congr 1
  ext x
  have h2 : (order t).map v = (order t).map v' := congrArg Cluster.Quiv.Block.vert h
  exact List.map_inj_left.1 h2 x (mem_order x)

theorem exists_toQuiv {b : Cluster.Quiv.Block V} (hb : b.Valid) : ∃ b', toQuiv b' = b := by
  obtain ⟨k, l⟩ := b
  obtain ⟨hl, hn⟩ := hb
  obtain ⟨t, rfl⟩ : ∃ t, kind t = k := by
    cases k
    exacts [⟨.I, rfl⟩, ⟨.II, rfl⟩, ⟨.IIIb, rfl⟩, ⟨.IIIa, rfl⟩, ⟨.IV, rfl⟩, ⟨.V, rfl⟩]
  have hl' : (order t).length = l.length := (length_order t).trans hl.symm
  have hx (x : Fin t.card) : (order t).idxOf x < l.length :=
    hl' ▸ List.idxOf_lt_length_of_mem (mem_order x)
  refine ⟨⟨t, fun x => l[(order t).idxOf x]'(hx x), fun x y h => ?_⟩, ?_⟩
  · exact (List.idxOf_inj (mem_order x)).1 ((List.Nodup.getElem_inj_iff hn).1 h)
  · refine congrArg (Cluster.Quiv.Block.mk (kind t)) (List.ext_getElem (by simpa using hl') ?_)
    intro i h1 h2
    rw [List.getElem_map]
    change l[(order t).idxOf (order t)[i]]'(hx _) = l[i]
    simp [(nodup_order t).idxOf_getElem]

/-- The official blocks are the valid blocks of the proof. -/
noncomputable def blockEquiv : Cluster.Block V ≃ {b : Cluster.Quiv.Block V // b.Valid} :=
  Equiv.ofBijective (fun b => ⟨toQuiv b, valid_toQuiv b⟩)
    ⟨fun _ _ h => toQuiv_injective (congrArg Subtype.val h),
      fun b => (exists_toQuiv b.2).imp fun _ h => Subtype.ext h⟩

variable [DecidableEq V]

/-- Corresponding blocks have the same edges. -/
theorem arrows_toQuiv (b : Cluster.Block V) (u v : V) : (toQuiv b).arrows u v = b.arrows u v := by
  obtain ⟨t, x⟩ := b
  have key : ∀ i j, (kind t).edges.countP
      (fun e => (order t)[e.1]? = some i ∧ (order t)[e.2]? = some j) = t.arrows i j := by
    cases t <;> decide
  simp only [Cluster.Quiv.Block.arrows, toQuiv, Cluster.Block.arrows, List.getElem?_map,
    Option.map_eq_some_iff]
  by_cases hu : ∃ i, x i = u
  · obtain ⟨i, rfl⟩ := hu
    by_cases hv : ∃ j, x j = v
    · obtain ⟨j, rfl⟩ := hv
      simpa [ite_and] using key i j
    · push Not at hv
      simp [hv]
  · push Not at hu
    simp [hu]

/-- An outlet is used once and every other vertex twice. -/
theorem slots_toQuiv (b : Cluster.Block V) (v : V) :
    (toQuiv b).slots v = if v ∈ b.outlets then 1 else if v ∈ b.vertices then 2 else 0 := by
  obtain ⟨t, x⟩ := b
  have key : ∀ i, i ∈ (order t).take (kind t).numOutlets ↔ i ∈ t.outlets := by
    cases t <;> decide
  simp only [Cluster.Quiv.Block.slots, toQuiv, Cluster.Block.outlets, Cluster.Block.vertices,
    ← List.map_take, List.mem_map, Finset.mem_map, key, mem_order, Finset.mem_univ]

theorem entry_toQuiv (b : Cluster.Block V) (u v : V) :
    (toQuiv b).entry u v = (b.arrows u v : ℤ) - b.arrows v u := by
  rw [Cluster.Quiv.Block.entry, arrows_toQuiv, arrows_toQuiv]

/-- The sum of the contributions of the blocks is the difference of the numbers of edges of the
glued graph in both directions. -/
theorem blockSum_eq {n : ℕ} (B : Fin n → Cluster.Block V) (u v : V) :
    blockSum (List.ofFn fun i => toQuiv (B i)) u v = (gluedGraph B u v : ℤ) - gluedGraph B v u := by
  simp [blockSum, gluedGraph, List.map_ofFn, List.sum_ofFn, entry_toQuiv]

/-- The blocks use every vertex at most twice if and only if they are glued along a partial matching
of their outlets. -/
theorem slotSum_le_two_iff {n : ℕ} (B : Fin n → Cluster.Block V) :
    (∀ v, slotSum (List.ofFn fun i => toQuiv (B i)) v ≤ 2) ↔ IsGluing B := by
  have hs (v : V) : slotSum (List.ofFn fun i => toQuiv (B i)) v = ∑ i, (toQuiv (B i)).slots v := by
    simp [slotSum, List.map_ofFn, List.sum_ofFn]
  have ho (i : Fin n) (v : V) (hv : v ∈ (B i).outlets) : v ∈ (B i).vertices :=
    Finset.map_subset_map.2 (Finset.subset_univ _) hv
  have h1 (i : Fin n) (v : V) (hv : v ∈ (B i).vertices) : 1 ≤ (toQuiv (B i)).slots v := by
    rw [slots_toQuiv, if_pos hv]
    split_ifs <;> simp
  simp only [hs]
  constructor
  · refine fun h => ⟨fun i j hij v hv => ?_, fun i j k hij hjk hki => ?_⟩
    · by_contra hv'
      rw [Finset.mem_inter] at hv
      have h2 := (Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j})).trans (h v)
      rw [Finset.sum_pair hij, slots_toQuiv, if_neg hv', if_pos hv.1] at h2
      have := h1 j v hv.2
      omega
    · refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      simp only [Finset.mem_inter] at hv
      have h2 := (Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j, k})).trans (h v)
      rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hjk] at h2
      have := h1 i v hv.1.1
      have := h1 j v hv.1.2
      have := h1 k v hv.2
      omega
  · rintro ⟨h2, h3⟩ v
    have h0 (i : Fin n) (hv : v ∉ (B i).vertices) : (toQuiv (B i)).slots v = 0 := by
      rw [slots_toQuiv, if_neg fun h => hv (ho i v h), if_neg hv]
    have hle (i : Fin n) : (toQuiv (B i)).slots v ≤ 2 := by
      rw [slots_toQuiv]
      split_ifs <;> simp
    by_cases hi : ∃ i, v ∈ (B i).vertices
    · obtain ⟨i, hi⟩ := hi
      by_cases hj : ∃ j, i ≠ j ∧ v ∈ (B j).vertices
      · obtain ⟨j, hij, hj⟩ := hj
        rw [← Finset.sum_subset (Finset.subset_univ {i, j}) ?_, Finset.sum_pair hij, slots_toQuiv,
          slots_toQuiv, if_pos (h2 i j hij (Finset.mem_inter.2 ⟨hi, hj⟩)),
          if_pos (h2 j i hij.symm (Finset.mem_inter.2 ⟨hj, hi⟩))]
        intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        refine h0 k fun hk' => ?_
        have := h3 i j k hij (Ne.symm hk.2) hk.1
        simp_all [Finset.eq_empty_iff_forall_notMem]
      · push Not at hj
        rw [Finset.sum_eq_single i (fun k _ hk => h0 k (hj k hk.symm)) (by simp)]
        exact hle i
    · push Not at hi
      simp [h0 _ (hi _)]

/-- Both notions of a block decomposition agree. -/
theorem isDecomposition_iff {n : ℕ} (B : Fin n → Cluster.Block V) (M : Matrix V V ℤ) :
    IsDecomposition (List.ofFn fun i => toQuiv (B i)) M ↔ IsBlockDecomposition B M := by
  rw [IsBlockDecomposition, ← slotSum_le_two_iff]
  constructor
  · intro h
    refine ⟨h.slots_le, ?_⟩
    ext u v
    rw [h.sum_eq, blockSum_eq]
    rfl
  · rintro ⟨h, rfl⟩
    refine ⟨?_, h, fun u v => (blockSum_eq B u v).symm⟩
    simp [List.mem_ofFn, valid_toQuiv]

/-- Both notions of a block-decomposable quiver agree. -/
theorem decomposable_iff (M : Matrix V V ℤ) : Decomposable M ↔ IsBlockDecomposableQuiver M := by
  constructor
  · rintro ⟨L, hL⟩
    choose B hB using fun i : Fin L.length => exists_toQuiv (hL.valid L[i] (List.getElem_mem _))
    refine ⟨L.length, B, (isDecomposition_iff B M).1 ?_⟩
    simp only [hB]
    simpa using hL
  · rintro ⟨n, B, hB⟩
    exact ⟨_, (isDecomposition_iff B M).2 hB⟩

end Published3.Links.BlockDecomposition
