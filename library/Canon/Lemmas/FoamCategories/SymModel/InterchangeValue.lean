/-
The exchanges of heights that occur in the relations of foams.
-/
import Canon.Lemmas.FoamCategories.SymModel.Interchange

/-!
# Exchanges of heights with erased facets

* `FoamCat.SymModel.stateOp_interchange_mergeMerge`,
  `FoamCat.SymModel.stateOp_interchange_splitMerge`,
  `FoamCat.SymModel.stateOp_interchange_splitSplit`: the values for two neighbouring vertices,
  with their reverses where the relations use them.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- The colouring beyond a merge of exactly two facets. -/
theorem union_mem_webSucc_merge {A B : Finset (Fin n)} {a b : ℕ} (h : Disjoint A B) (hA : A ≠ ∅)
    (hB : B ≠ ∅) :
    [A ∪ B] ∈ webSucc ((Vertex.merge a b).step 0) [A, B] :=
  mem_mergeSucc.2 ⟨[], A, B, [], rfl, h, ⟨Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA),
    Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB)⟩, rfl, rfl⟩

/-- The colouring beyond a split of exactly one facet. -/
theorem mem_webSucc_split {A B : Finset (Fin n)} {b : ℕ} (h : Disjoint A B) (hA : A ≠ ∅)
    (hB : B ≠ ∅) : [A, B] ∈ webSucc ((Vertex.split A.card b).step 0) [A ∪ B] :=
  mem_splitSucc.2 ⟨[], A, B, [], rfl, h, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA), rfl,
    Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB), rfl, rfl⟩

variable {K : Type*} [Field K] (x : Fin n → K) {L R : List ℕ} {CL CR : List (Finset (Fin n))}
  (hL : CL.map Finset.card = L) {A B C D : Finset (Fin n)}
include hL

/-- **Two merges.** -/
theorem stateOp_interchange_mergeMerge (hAB : Disjoint A B) (hCD : Disjoint C D) :
    stateOp (foamLoc x)
        (pieceCell K L (.interchange (.merge A.card B.card) [] (.merge C.card D.card)) R)
        (single (pathOf [CL ++ [A ∪ B, C ∪ D] ++ CR, CL ++ [A, B, C ∪ D] ++ CR,
          CL ++ [A, B, C, D] ++ CR]) 1) =
      single (pathOf [CL ++ [A ∪ B, C ∪ D] ++ CR, CL ++ [A ∪ B, C, D] ++ CR,
        CL ++ [A, B, C, D] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · rw [pieceCell, if_pos (by
      simpa [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    refine congrArg (single · (1 : K)) ?_
    by_cases A = ∅ <;> by_cases B = ∅ <;> by_cases C = ∅ <;> by_cases D = ∅ <;>
      simp_all [pathOf]
  · simp only [not_or] at h0
    obtain ⟨hA, hB, hC, hD⟩ := h0
    rw [pieceCell, if_neg (by
      simp [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero, hA, hB, hC, hD])]
    have h := stateOp_interchange x (u := .merge A.card B.card) (v := .merge C.card D.card)
      (uw := []) (vw := []) (pre := []) (post := []) (L := eraseZeros L) (R := eraseZeros R)
      (N := []) (CL := visible CL) (CR := visible CR) (M := []) rfl rfl
      (length_eraseZeros_eq L hL).symm (U := [A, B]) (V := [C, D]) rfl rfl rfl
      (union_mem_webSucc_merge hAB hA hB) (union_mem_webSucc_merge hCD hC hD)
    have hAB0 : A ∪ B ≠ ∅ := fun e => hA (Finset.union_eq_empty.1 e).1
    have hCD0 : C ∪ D ≠ ∅ := fun e => hC (Finset.union_eq_empty.1 e).1
    simpa [pathOf, hA, hB, hC, hD, hAB0, hCD0] using h

/-- **A split and a merge to its right**: the split moves below. -/
theorem stateOp_interchange_splitMerge (hAB : Disjoint A B) (hCD : Disjoint C D) :
    stateOp (foamLoc x)
        (pieceCell K L (.interchange (.split A.card B.card) [] (.merge C.card D.card)) R)
        (single (pathOf [CL ++ [A, B, C ∪ D] ++ CR, CL ++ [A ∪ B, C ∪ D] ++ CR,
          CL ++ [A ∪ B, C, D] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C ∪ D] ++ CR, CL ++ [A, B, C, D] ++ CR,
        CL ++ [A ∪ B, C, D] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · rw [pieceCell, if_pos (by
      simpa [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    refine congrArg (single · (1 : K)) ?_
    by_cases A = ∅ <;> by_cases B = ∅ <;> by_cases C = ∅ <;> by_cases D = ∅ <;>
      simp_all [pathOf]
  · simp only [not_or] at h0
    obtain ⟨hA, hB, hC, hD⟩ := h0
    rw [pieceCell, if_neg (by
      simp [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero, hA, hB, hC, hD])]
    have h := stateOp_interchange x (u := .split A.card B.card) (v := .merge C.card D.card)
      (uw := []) (vw := []) (pre := []) (post := []) (L := eraseZeros L) (R := eraseZeros R)
      (N := []) (CL := visible CL) (CR := visible CR) (M := []) rfl rfl
      (length_eraseZeros_eq L hL).symm (U := [A ∪ B]) (V := [C, D]) rfl rfl rfl
      (mem_webSucc_split hAB hA hB) (union_mem_webSucc_merge hCD hC hD)
    have hAB0 : A ∪ B ≠ ∅ := fun e => hA (Finset.union_eq_empty.1 e).1
    have hCD0 : C ∪ D ≠ ∅ := fun e => hC (Finset.union_eq_empty.1 e).1
    simpa [pathOf, hA, hB, hC, hD, hAB0, hCD0] using h

/-- **A split and a merge to its right**: the split moves above. -/
theorem stateOp_interchangeInv_splitMerge (hAB : Disjoint A B) (hCD : Disjoint C D) :
    stateOp (foamLoc x)
        (pieceCell K L (.interchangeInv (.split A.card B.card) [] (.merge C.card D.card)) R)
        (single (pathOf [CL ++ [A, B, C ∪ D] ++ CR, CL ++ [A, B, C, D] ++ CR,
          CL ++ [A ∪ B, C, D] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C ∪ D] ++ CR, CL ++ [A ∪ B, C ∪ D] ++ CR,
        CL ++ [A ∪ B, C, D] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · rw [pieceCell, if_pos (by
      simpa [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    refine congrArg (single · (1 : K)) ?_
    by_cases A = ∅ <;> by_cases B = ∅ <;> by_cases C = ∅ <;> by_cases D = ∅ <;>
      simp_all [pathOf]
  · simp only [not_or] at h0
    obtain ⟨hA, hB, hC, hD⟩ := h0
    rw [pieceCell, if_neg (by
      simp [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero, hA, hB, hC, hD])]
    have h := stateOp_interchangeInv x (u := .split A.card B.card) (v := .merge C.card D.card)
      (uw := []) (vw := []) (pre := []) (post := []) (L := eraseZeros L) (R := eraseZeros R)
      (N := []) (CL := visible CL) (CR := visible CR) (M := []) rfl rfl
      (length_eraseZeros_eq L hL).symm (U := [A ∪ B]) (V := [C, D]) rfl rfl rfl
      (mem_webSucc_split hAB hA hB) (union_mem_webSucc_merge hCD hC hD)
    have hAB0 : A ∪ B ≠ ∅ := fun e => hA (Finset.union_eq_empty.1 e).1
    have hCD0 : C ∪ D ≠ ∅ := fun e => hC (Finset.union_eq_empty.1 e).1
    simpa [pathOf, hA, hB, hC, hD, hAB0, hCD0] using h

/-- **Two splits**: the left one moves below. -/
theorem stateOp_interchange_splitSplit (hAB : Disjoint A B) (hCD : Disjoint C D) :
    stateOp (foamLoc x)
        (pieceCell K L (.interchange (.split A.card B.card) [] (.split C.card D.card)) R)
        (single (pathOf [CL ++ [A, B, C, D] ++ CR, CL ++ [A ∪ B, C, D] ++ CR,
          CL ++ [A ∪ B, C ∪ D] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C, D] ++ CR, CL ++ [A, B, C ∪ D] ++ CR,
        CL ++ [A ∪ B, C ∪ D] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · rw [pieceCell, if_pos (by
      simpa [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    refine congrArg (single · (1 : K)) ?_
    by_cases A = ∅ <;> by_cases B = ∅ <;> by_cases C = ∅ <;> by_cases D = ∅ <;>
      simp_all [pathOf]
  · simp only [not_or] at h0
    obtain ⟨hA, hB, hC, hD⟩ := h0
    rw [pieceCell, if_neg (by
      simp [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero, hA, hB, hC, hD])]
    have h := stateOp_interchange x (u := .split A.card B.card) (v := .split C.card D.card)
      (uw := []) (vw := []) (pre := []) (post := []) (L := eraseZeros L) (R := eraseZeros R)
      (N := []) (CL := visible CL) (CR := visible CR) (M := []) rfl rfl
      (length_eraseZeros_eq L hL).symm (U := [A ∪ B]) (V := [C ∪ D]) rfl rfl rfl
      (mem_webSucc_split hAB hA hB) (mem_webSucc_split hCD hC hD)
    have hAB0 : A ∪ B ≠ ∅ := fun e => hA (Finset.union_eq_empty.1 e).1
    have hCD0 : C ∪ D ≠ ∅ := fun e => hC (Finset.union_eq_empty.1 e).1
    simpa [pathOf, hA, hB, hC, hD, hAB0, hCD0] using h

/-- **Two splits**: the left one moves above. -/
theorem stateOp_interchangeInv_splitSplit (hAB : Disjoint A B) (hCD : Disjoint C D) :
    stateOp (foamLoc x)
        (pieceCell K L (.interchangeInv (.split A.card B.card) [] (.split C.card D.card)) R)
        (single (pathOf [CL ++ [A, B, C, D] ++ CR, CL ++ [A, B, C ∪ D] ++ CR,
          CL ++ [A ∪ B, C ∪ D] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C, D] ++ CR, CL ++ [A ∪ B, C, D] ++ CR,
        CL ++ [A ∪ B, C ∪ D] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · rw [pieceCell, if_pos (by
      simpa [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    refine congrArg (single · (1 : K)) ?_
    by_cases A = ∅ <;> by_cases B = ∅ <;> by_cases C = ∅ <;> by_cases D = ∅ <;>
      simp_all [pathOf]
  · simp only [not_or] at h0
    obtain ⟨hA, hB, hC, hD⟩ := h0
    rw [pieceCell, if_neg (by
      simp [FoamPiece.labels, Vertex.labels, eq_comm, Finset.card_eq_zero, hA, hB, hC, hD])]
    have h := stateOp_interchangeInv x (u := .split A.card B.card) (v := .split C.card D.card)
      (uw := []) (vw := []) (pre := []) (post := []) (L := eraseZeros L) (R := eraseZeros R)
      (N := []) (CL := visible CL) (CR := visible CR) (M := []) rfl rfl
      (length_eraseZeros_eq L hL).symm (U := [A ∪ B]) (V := [C ∪ D]) rfl rfl rfl
      (mem_webSucc_split hAB hA hB) (mem_webSucc_split hCD hC hD)
    have hAB0 : A ∪ B ≠ ∅ := fun e => hA (Finset.union_eq_empty.1 e).1
    have hCD0 : C ∪ D ≠ ∅ := fun e => hC (Finset.union_eq_empty.1 e).1
    simpa [pathOf, hA, hB, hC, hD, hAB0, hCD0] using h

end FoamCat.SymModel
