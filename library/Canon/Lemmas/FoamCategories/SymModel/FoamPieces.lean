/-
The values of the generating foams in the colouring model, with erased facets allowed.
-/
import Canon.Lemmas.FoamCategories.SymModel.ExtendedPath

/-!
# The pieces of foams on coloured paths

The values below hold for all labels: when a label is zero the piece is an identity foam and the
formula reads the same.  Colourings are written with the erased facets as empty sets.

* `FoamCat.SymModel.stateOp_cup`, `stateOp_cap`, `stateOp_zip`, `stateOp_unzip`,
  `stateOp_assoc`, `stateOp_coassoc`, `stateOp_dot`: the values.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] (x : Fin n → K) {L R : List ℕ}
  {CL CR : List (Finset (Fin n))}

/-- A live piece acts on a path of the web below it by the sum over the paths above it. -/
theorem stateOp_pieceCell {π : FoamPiece} (hπ : 0 ∉ π.labels) {c c' : List (Finset (Fin n))}
    {t : List (List (Finset (Fin n)))}
    (ht : IsPath (succStep webSucc) (π.bottom.map (WebStep.shift (eraseZeros L).length)) c c' t) :
    stateOp (foamLoc x) (pieceCell K L π R) (single t 1) =
      ∑ t' ∈ pathsBetween webSucc (π.top.map (WebStep.shift (eraseZeros L).length)) c c',
        single t' (foamWeight x ⟨eraseZeros L, π, eraseZeros R⟩ t t') := by
  rw [pieceCell, if_neg hπ]
  have h := stateOp_layer_weightLoc webSucc FoamGen.cod (foamWeight x)
    ([], (⟨eraseZeros L, π, eraseZeros R⟩ : FoamGen), []) (pre := []) (post := []) rfl rfl ht
  simpa [foamLoc, FoamGen.cod] using h

/-- The entries of a colouring at a vertex after the left context. -/
theorem getD_visible (hL : CL.map Finset.card = L) {A B : Finset (Fin n)} (hA : A ≠ ∅)
    (hB : B ≠ ∅) :
    (visible (CL ++ [A, B] ++ CR)).getD (eraseZeros L).length ∅ = A ∧
      (visible (CL ++ [A, B] ++ CR)).getD ((eraseZeros L).length + 1) ∅ = B := by
  have e : visible (CL ++ [A, B] ++ CR) = visible CL ++ A :: B :: visible CR := by
    simp [hA, hB]
  rw [e, length_eraseZeros_eq L hL]
  constructor <;> simp [List.getD_eq_getElem?_getD]

/-- A path of two webs is made of a path of each. -/
theorem exists_of_isPath_append {u v : List WebStep} {c c'' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (h : IsPath (succStep webSucc) (u ++ v) c c'' s) :
    ∃ c' s₁ s₂, IsPath (succStep webSucc) u c' c'' s₁ ∧ IsPath (succStep webSucc) v c c' s₂ ∧
      s = s₁.dropLast ++ s₂ := by
  obtain ⟨c', pre, t, hu, hv, rfl⟩ := isPath_append.1 h
  exact ⟨c', pre ++ [c'], t, hu, hv, by rw [List.dropLast_concat]⟩

variable (hL : CL.map Finset.card = L)
include hL

/-- The paths of a digon between two equal colourings. -/
theorem pathsBetween_digon {S : Finset (Fin n)} {a b : ℕ} (hS : S.card = a + b) :
    pathsBetween webSucc (mergeWord L a b ++ splitWord L a b) (visible (CL ++ [S] ++ CR))
        (visible (CL ++ [S] ++ CR)) =
      (S.powersetCard a).image fun A =>
        pathOf [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR] := by
  ext s
  rw [mem_pathsBetween, Finset.mem_image]
  have hcard : ∀ A ∈ S.powersetCard a, A.card = a ∧ (S \ A).card = b ∧ A ∪ S \ A = S := by
    intro A hA
    obtain ⟨hAS, hA⟩ := Finset.mem_powersetCard.1 hA
    exact ⟨hA, by rw [Finset.card_sdiff_of_subset hAS, hA, hS, Nat.add_sub_cancel_left],
      Finset.union_sdiff_of_subset hAS⟩
  constructor
  · intro h
    obtain ⟨c', s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append h
    obtain ⟨A, hA, rfl, rfl⟩ := (isPath_splitWord L hL hS _ _).1 h₂
    obtain ⟨hA', hB', hu⟩ := hcard A hA
    rw [← hA', ← hB', isPath_mergeWord L hL] at h₁
    obtain ⟨-, -, rfl⟩ := h₁
    refine ⟨A, hA, ?_⟩
    rw [hu]
    exact pathOf_append_cons [CL ++ [S] ++ CR] _ [CL ++ [S] ++ CR]
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hA', hB', hu⟩ := hcard A hA
    refine isPath_pathOf_append (U := [CL ++ [S] ++ CR]) (a := CL ++ [A, S \ A] ++ CR) ?_
      ((isPath_splitWord L hL hS _ _).2 ⟨A, hA, rfl, rfl⟩)
    rw [← hA', ← hB', isPath_mergeWord L hL, hu]
    exact ⟨Finset.disjoint_sdiff, rfl, rfl⟩

/-- **The cup**: all the ways to colour the digon. -/
theorem stateOp_cup {S : Finset (Fin n)} {a b : ℕ} (hS : S.card = a + b) :
    stateOp (foamLoc x) (pieceCell K L (.cup a b) R) (single (pathOf [CL ++ [S] ++ CR]) 1) =
      ∑ A ∈ S.powersetCard a,
        single (pathOf [CL ++ [S] ++ CR, CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR]) 1 := by
  by_cases h : a = 0 ∨ b = 0
  · rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm] using h), stateOp_one,
      LinearMap.id_apply]
    obtain ⟨A₀, hA₀⟩ : ∃ A₀, S.powersetCard a = {A₀} := by
      rcases h with rfl | rfl
      · exact ⟨∅, Finset.powersetCard_zero _⟩
      · exact ⟨S, by rw [show a = S.card by omega, Finset.powersetCard_self]⟩
    rw [hA₀, Finset.sum_singleton]
    have hA := Finset.mem_powersetCard.1 (hA₀ ▸ Finset.mem_singleton_self A₀)
    have e : visible (CL ++ [A₀, S \ A₀] ++ CR) = visible (CL ++ [S] ++ CR) := by
      rcases h with rfl | rfl
      · obtain rfl := Finset.card_eq_zero.1 hA.2
        simp
      · obtain rfl := Finset.eq_of_subset_of_card_le hA.1 (by omega)
        simp
    rw [pathOf, pathOf, if_pos e.symm, pathOf, if_pos e, pathOf]
  · rw [not_or] at h
    rw [stateOp_pieceCell x (by simp [FoamPiece.labels, Ne.symm h.1, Ne.symm h.2])
      (c := visible (CL ++ [S] ++ CR)) (c' := visible (CL ++ [S] ++ CR))
      (by exact ⟨rfl, rfl⟩),
      show List.map (WebStep.shift (eraseZeros L).length) (FoamPiece.cup a b).top =
        mergeWord L a b ++ splitWord L a b by
          simp [FoamPiece.top, WebStep.shift, mergeWord, splitWord, h.1, h.2],
      pathsBetween_digon hL hS, Finset.sum_image]
    · exact Finset.sum_congr rfl fun A _ => by simp [foamWeight]
    · intro A hA A' hA' e
      have hvis : ∀ D ∈ S.powersetCard a, D ≠ ∅ ∧ S \ D ≠ ∅ ∧
          pathOf [CL ++ [S] ++ CR, CL ++ [D, S \ D] ++ CR, CL ++ [S] ++ CR] =
            [visible (CL ++ [S] ++ CR), visible (CL ++ [D, S \ D] ++ CR),
              visible (CL ++ [S] ++ CR)] := by
        intro D hD
        obtain ⟨hDS, hD⟩ := Finset.mem_powersetCard.1 hD
        have h₁ : D ≠ ∅ := fun e => h.1 (by rw [← hD, e, Finset.card_empty])
        have h₂ : S \ D ≠ ∅ := fun e => h.2 (by
          have := Finset.card_sdiff_of_subset hDS
          rw [e, Finset.card_empty] at this
          omega)
        have hne : visible (CL ++ [D, S \ D] ++ CR) ≠ visible (CL ++ [S] ++ CR) := fun e => by
          have := congrArg List.length e
          by_cases hSe : S = ∅ <;> simp [h₁, h₂, hSe] at this
        exact ⟨h₁, h₂, by rw [pathOf, if_neg hne.symm, pathOf, if_neg hne, pathOf]⟩
      obtain ⟨h₁, h₂, e₁⟩ := hvis A hA
      obtain ⟨h₁', h₂', e₂⟩ := hvis A' hA'
      simp only [e₁, e₂, List.cons.injEq, true_and, and_true] at e
      simp [h₁, h₂, h₁', h₂'] at e
      exact e.1

/-- **The cap**: the inverse of the product of the differences, front minus back. -/
theorem stateOp_cap {A B : Finset (Fin n)} (h : Disjoint A B) :
    stateOp (foamLoc x) (pieceCell K L (.cap A.card B.card) R)
        (single (pathOf [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) 1) =
      (discriminant x B A)⁻¹ • single (pathOf [CL ++ [A ∪ B] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅
  · rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    have e : visible (CL ++ [A, B] ++ CR) = visible (CL ++ [A ∪ B] ++ CR) := by
      rcases h0 with rfl | rfl <;> simp
    have hd : discriminant x B A = 1 := by rcases h0 with rfl | rfl <;> simp [discriminant]
    rw [pathOf, pathOf, if_pos e.symm, pathOf, if_pos e, pathOf, hd, inv_one, one_smul]
  · rw [not_or] at h0
    have hAB : A ∪ B ≠ ∅ := fun e => h0.1 (Finset.union_eq_empty.1 e).1
    have hne : visible (CL ++ [A, B] ++ CR) ≠ visible (CL ++ [A ∪ B] ++ CR) := fun e => by
      have := congrArg List.length e
      simp [h0.1, h0.2, hAB] at this
    have hpath : IsPath (succStep webSucc)
        ((FoamPiece.cap A.card B.card).bottom.map (WebStep.shift (eraseZeros L).length))
        (visible (CL ++ [A ∪ B] ++ CR)) (visible (CL ++ [A ∪ B] ++ CR))
        (pathOf [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR]) := by
      rw [show List.map (WebStep.shift (eraseZeros L).length)
          (FoamPiece.cap A.card B.card).bottom =
            mergeWord L A.card B.card ++ splitWord L A.card B.card by
        simp [FoamPiece.bottom, WebStep.shift, mergeWord, splitWord, Finset.card_eq_zero, h0.1,
          h0.2]]
      refine isPath_pathOf_append (U := [CL ++ [A ∪ B] ++ CR]) (a := CL ++ [A, B] ++ CR)
        ((isPath_mergeWord L hL A B _ _).2 ⟨h, rfl, rfl⟩)
        ((isPath_splitWord L hL (Finset.card_union_of_disjoint h) _ _).2 ⟨A,
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩, ?_, ?_⟩) <;>
        rw [Finset.union_sdiff_cancel_left h]
    rw [stateOp_pieceCell x (by simp [FoamPiece.labels, eq_comm, Finset.card_eq_zero, h0.1, h0.2])
        hpath,
      show pathsBetween webSucc
          ((FoamPiece.cap A.card B.card).top.map (WebStep.shift (eraseZeros L).length))
          (visible (CL ++ [A ∪ B] ++ CR)) (visible (CL ++ [A ∪ B] ++ CR)) =
        {pathOf [CL ++ [A ∪ B] ++ CR]} by
          ext s
          simp [mem_pathsBetween, FoamPiece.top, IsPath, pathOf],
      Finset.sum_singleton, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    simp only [pathOf, if_neg hne.symm, if_neg hne]
    simp only [foamWeight, List.tail_cons, List.headI_cons, getD_visible hL h0.1 h0.2]

/-- **The zip**: the product of the differences, front minus back. -/
theorem stateOp_zip {A B : Finset (Fin n)} :
    stateOp (foamLoc x) (pieceCell K L (.zip A.card B.card) R)
        (single (pathOf [CL ++ [A, B] ++ CR]) 1) =
      discriminant x B A •
        single (pathOf [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅
  · rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply]
    have e : visible (CL ++ [A, B] ++ CR) = visible (CL ++ [A ∪ B] ++ CR) := by
      rcases h0 with rfl | rfl <;> simp
    have hd : discriminant x B A = 1 := by rcases h0 with rfl | rfl <;> simp [discriminant]
    rw [pathOf, pathOf, if_pos e, pathOf, if_pos e.symm, pathOf, hd, one_smul]
  · rw [not_or] at h0
    rw [stateOp_pieceCell x (by simp [FoamPiece.labels, eq_comm, Finset.card_eq_zero, h0.1, h0.2])
        (c := visible (CL ++ [A, B] ++ CR)) (c' := visible (CL ++ [A, B] ++ CR))
        (by exact ⟨rfl, rfl⟩),
      show List.map (WebStep.shift (eraseZeros L).length) (FoamPiece.zip A.card B.card).top =
        splitWord L A.card B.card ++ mergeWord L A.card B.card by
          simp [FoamPiece.top, WebStep.shift, mergeWord, splitWord, Finset.card_eq_zero, h0.1,
            h0.2]]
    by_cases h : Disjoint A B
    · rw [show pathsBetween webSucc (splitWord L A.card B.card ++ mergeWord L A.card B.card)
          (visible (CL ++ [A, B] ++ CR)) (visible (CL ++ [A, B] ++ CR)) =
          {pathOf [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]} by
        ext s
        rw [mem_pathsBetween, Finset.mem_singleton]
        constructor
        · intro hs
          obtain ⟨c', s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
          obtain ⟨-, rfl, rfl⟩ := (isPath_mergeWord L hL A B _ _).1 h₂
          obtain ⟨D, hD, e, rfl⟩ :=
            (isPath_splitWord L hL (Finset.card_union_of_disjoint h) _ _).1 h₁
          obtain ⟨hDS, hD⟩ := Finset.mem_powersetCard.1 hD
          have h₁' : D ≠ ∅ := fun e => h0.1 (Finset.card_eq_zero.1 (by simp [← hD, e]))
          have h₂' : (A ∪ B) \ D ≠ ∅ := fun e => h0.2 (Finset.card_eq_zero.1 (by
            have := Finset.card_sdiff_of_subset hDS
            rw [e, Finset.card_empty, Finset.card_union_of_disjoint h] at this
            omega))
          simp [h0.1, h0.2, h₁', h₂'] at e
          rw [show D = A from e.1.symm, Finset.union_sdiff_cancel_left h]
          exact (pathOf_append_cons [CL ++ [A, B] ++ CR] _ [CL ++ [A, B] ++ CR]).symm
        · rintro rfl
          refine isPath_pathOf_append (U := [CL ++ [A, B] ++ CR]) (a := CL ++ [A ∪ B] ++ CR)
            ((isPath_splitWord L hL (Finset.card_union_of_disjoint h) _ _).2 ⟨A,
              Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩, ?_, ?_⟩)
            ((isPath_mergeWord L hL A B _ _).2 ⟨h, rfl, rfl⟩) <;>
            simp [Finset.union_sdiff_cancel_left h], Finset.sum_singleton, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      congr 1
      simp only [pathOf]
      simp only [foamWeight, List.headI_cons, getD_visible hL h0.1 h0.2]
    · rw [discriminant_eq_zero x fun e => h e.symm, zero_smul, Finset.sum_eq_zero]
      intro s hs
      obtain ⟨c', s₁, s₂, -, h₂, -⟩ := exists_of_isPath_append ((mem_pathsBetween webSucc).1 hs)
      exact absurd ((isPath_mergeWord L hL A B _ _).1 h₂).1 h

/-- **The unzip**: the two colourings must agree. -/
theorem stateOp_unzip {A B A' B' : Finset (Fin n)} (h : Disjoint A B) (h' : Disjoint A' B')
    (hA : A'.card = A.card) (hu : A' ∪ B' = A ∪ B) :
    stateOp (foamLoc x) (pieceCell K L (.unzip A.card B.card) R)
        (single (pathOf [CL ++ [A', B'] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) 1) =
      if A' = A then single (pathOf [CL ++ [A, B] ++ CR]) (1 : K) else 0 := by
  have hB' : B' = (A ∪ B) \ A' := by rw [← hu, Finset.union_sdiff_cancel_left h']
  by_cases h0 : A = ∅ ∨ B = ∅
  · have hAA : A' = A := by
      rcases h0 with rfl | rfl
      · simpa [Finset.card_eq_zero] using hA
      · exact Finset.eq_of_subset_of_card_le
          (by rw [← Finset.union_empty A, ← hu]; exact Finset.subset_union_left) hA.ge
    subst hAA
    rw [Finset.union_sdiff_cancel_left h] at hB'
    subst hB'
    rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply, if_pos rfl]
    have e : visible (CL ++ [A', B'] ++ CR) = visible (CL ++ [A' ∪ B'] ++ CR) := by
      rcases h0 with rfl | rfl <;> simp
    rw [pathOf, pathOf, if_pos e, pathOf, if_pos e.symm, pathOf]
  · rw [not_or] at h0
    have hne' : A' ≠ ∅ := fun e => h0.1 (Finset.card_eq_zero.1 (by rw [← hA, e, Finset.card_empty]))
    have hcB : B'.card = B.card := by
      have := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint h', Finset.card_union_of_disjoint h] at this
      omega
    have hBne : B' ≠ ∅ := fun e =>
      h0.2 (Finset.card_eq_zero.1 (by rw [← hcB, e, Finset.card_empty]))
    have hpath : IsPath (succStep webSucc)
        ((FoamPiece.unzip A.card B.card).bottom.map (WebStep.shift (eraseZeros L).length))
        (visible (CL ++ [A, B] ++ CR)) (visible (CL ++ [A', B'] ++ CR))
        (pathOf [CL ++ [A', B'] ++ CR, CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR]) := by
      rw [show List.map (WebStep.shift (eraseZeros L).length)
          (FoamPiece.unzip A.card B.card).bottom =
            splitWord L A.card B.card ++ mergeWord L A.card B.card by
        simp [FoamPiece.bottom, WebStep.shift, mergeWord, splitWord, Finset.card_eq_zero, h0.1,
          h0.2]]
      exact isPath_pathOf_append (U := [CL ++ [A', B'] ++ CR]) (a := CL ++ [A ∪ B] ++ CR)
        ((isPath_splitWord L hL (Finset.card_union_of_disjoint h) _ _).2 ⟨A',
          Finset.mem_powersetCard.2 ⟨hu ▸ Finset.subset_union_left, hA⟩, by rw [← hB'],
          by rw [← hB']; rfl⟩) ((isPath_mergeWord L hL A B _ _).2 ⟨h, rfl, rfl⟩)
    rw [stateOp_pieceCell x (by simp [FoamPiece.labels, eq_comm, Finset.card_eq_zero, h0.1, h0.2])
      hpath]
    simp only [FoamPiece.top, List.map_nil]
    by_cases hAA : A' = A
    · subst hAA
      rw [Finset.union_sdiff_cancel_left h] at hB'
      subst hB'
      rw [if_pos rfl, show pathsBetween webSucc [] (visible (CL ++ [A', B'] ++ CR))
          (visible (CL ++ [A', B'] ++ CR)) = {pathOf [CL ++ [A', B'] ++ CR]} by
        ext s
        simp [mem_pathsBetween, IsPath, pathOf], Finset.sum_singleton]
      simp [foamWeight]
    · rw [if_neg hAA, Finset.sum_eq_zero]
      intro s hs
      have e := ((mem_pathsBetween webSucc).1 hs).1
      simp [h0.1, h0.2, hne', hBne] at e
      exact absurd e.1 hAA

/-- The only path of the left tree of two splits between given ends. -/
theorem pathsBetween_splitLeft {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hC : Disjoint (A ∪ B) C) (hA0 : A ≠ ∅) (hB0 : B ≠ ∅) (hC0 : C ≠ ∅) :
    pathsBetween webSucc (splitWord L A.card B.card ++ splitWord L (A.card + B.card) C.card)
        (visible (CL ++ [A ∪ B ∪ C] ++ CR)) (visible (CL ++ [A, B, C] ++ CR)) =
      {pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A ∪ B ∪ C] ++ CR]} := by
  have hABc : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint hC, hABc]
  ext s
  rw [mem_pathsBetween, Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨c', s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
    obtain ⟨D, hD, rfl, rfl⟩ := (isPath_splitWord L hL hcard _ _).1 h₂
    obtain ⟨hDS, hD⟩ := Finset.mem_powersetCard.1 hD
    set E := (A ∪ B ∪ C) \ D with hE
    have h₁' : IsPath (succStep webSucc) (splitWord L A.card B.card)
        (visible (CL ++ [D] ++ E :: CR)) (visible (CL ++ [A, B, C] ++ CR)) s₁ := by
      simpa [List.append_assoc] using h₁
    obtain ⟨F, hF, e, rfl⟩ := (isPath_splitWord L hL hD _ _).1 h₁'
    obtain ⟨hFS, hF⟩ := Finset.mem_powersetCard.1 hF
    have hF0 : F ≠ ∅ := fun e => hA0 (Finset.card_eq_zero.1 (by rw [← hF, e]; rfl))
    have hDF : D \ F ≠ ∅ := fun e => hB0 (Finset.card_eq_zero.1 (by
      have := Finset.card_sdiff_of_subset hFS
      rw [e, Finset.card_empty] at this
      omega))
    have hE0 : E ≠ ∅ := fun e => hC0 (Finset.card_eq_zero.1 (by
      have := Finset.card_sdiff_of_subset hDS
      rw [← hE, e, Finset.card_empty] at this
      omega))
    simp [hA0, hB0, hC0, hF0, hDF, hE0] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hDe : D = A ∪ B := by
      rw [e₁, e₂, Finset.union_sdiff_of_subset hFS]
    subst e₁
    rw [← e₃, hDe]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      Finset.union_sdiff_cancel_left hAB]
    exact (pathOf_append_cons [CL ++ A :: B :: C :: CR] _ [CL ++ (A ∪ B ∪ C) :: CR]).symm
  · rintro rfl
    refine isPath_pathOf_append (U := [CL ++ [A, B, C] ++ CR]) (a := CL ++ [A ∪ B, C] ++ CR) ?_ ?_
    · have h := (isPath_splitWord L hL (CR := C :: CR) hABc
        (visible (CL ++ [A, B] ++ C :: CR))
        (pathOf [CL ++ [A, B] ++ C :: CR, CL ++ [A ∪ B] ++ C :: CR])).2 ⟨A,
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩,
          by rw [Finset.union_sdiff_cancel_left hAB], by rw [Finset.union_sdiff_cancel_left hAB]⟩
      simpa [List.append_assoc] using h
    · exact (isPath_splitWord L hL hcard _ _).2 ⟨A ∪ B,
        Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hABc⟩,
        by rw [Finset.union_sdiff_cancel_left hC], by rw [Finset.union_sdiff_cancel_left hC]⟩

/-- The only path of the right tree of two splits between given ends. -/
theorem pathsBetween_splitRight {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hC : Disjoint (A ∪ B) C) (hA0 : A ≠ ∅) (hB0 : B ≠ ∅) (hC0 : C ≠ ∅) :
    pathsBetween webSucc
        (splitWord (L ++ [A.card]) B.card C.card ++ splitWord L A.card (B.card + C.card))
        (visible (CL ++ [A ∪ B ∪ C] ++ CR)) (visible (CL ++ [A, B, C] ++ CR)) =
      {pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A ∪ B ∪ C] ++ CR]} := by
  have hAC : Disjoint A C := hC.mono_left Finset.subset_union_left
  have hBC : Disjoint B C := hC.mono_left Finset.subset_union_right
  have hA' : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have hBCc : (B ∪ C).card = B.card + C.card := Finset.card_union_of_disjoint hBC
  have hL' : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  have hcard : (A ∪ B ∪ C).card = A.card + (B.card + C.card) := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hA', hBCc]
  ext s
  rw [mem_pathsBetween, Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨c', s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
    obtain ⟨D, hD, rfl, rfl⟩ := (isPath_splitWord L hL hcard _ _).1 h₂
    obtain ⟨hDS, hD⟩ := Finset.mem_powersetCard.1 hD
    have hD0 : D ≠ ∅ := fun e => hA0 (Finset.card_eq_zero.1 (by rw [← hD, e]; rfl))
    set E := (A ∪ B ∪ C) \ D with hE
    have hEc : E.card = B.card + C.card := by
      rw [hE, Finset.card_sdiff_of_subset hDS]
      omega
    have hLD : (CL ++ [D]).map Finset.card = L ++ [A.card] := by simp [hL, hD]
    have h₁' : IsPath (succStep webSucc) (splitWord (L ++ [A.card]) B.card C.card)
        (visible ((CL ++ [D]) ++ [E] ++ CR)) (visible (CL ++ [A, B, C] ++ CR)) s₁ := by
      simpa [List.append_assoc] using h₁
    obtain ⟨F, hF, e, rfl⟩ := (isPath_splitWord _ hLD hEc _ _).1 h₁'
    obtain ⟨hFS, hF⟩ := Finset.mem_powersetCard.1 hF
    have hF0 : F ≠ ∅ := fun e => hB0 (Finset.card_eq_zero.1 (by rw [← hF, e]; rfl))
    have hEF : E \ F ≠ ∅ := fun e => hC0 (Finset.card_eq_zero.1 (by
      have := Finset.card_sdiff_of_subset hFS
      rw [e, Finset.card_empty] at this
      omega))
    simp [hA0, hB0, hC0, hD0, hF0, hEF] at e
    obtain ⟨rfl, rfl, e₃⟩ := e
    have hE' : E = B ∪ C := by
      rw [hE, Finset.union_assoc, Finset.union_sdiff_cancel_left hA']
    rw [hE']
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      Finset.union_sdiff_cancel_left hBC]
    exact (pathOf_append_cons [CL ++ A :: B :: C :: CR] _ [CL ++ (A ∪ B ∪ C) :: CR]).symm
  · rintro rfl
    refine isPath_pathOf_append (U := [CL ++ [A, B, C] ++ CR])
      (a := CL ++ [A, B ∪ C] ++ CR) ?_ ?_
    · have h := (isPath_splitWord _ hL' (CR := CR) hBCc
        (visible ((CL ++ [A]) ++ [B, C] ++ CR))
        (pathOf [(CL ++ [A]) ++ [B, C] ++ CR, (CL ++ [A]) ++ [B ∪ C] ++ CR])).2 ⟨B,
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩,
          by rw [Finset.union_sdiff_cancel_left hBC],
          by rw [Finset.union_sdiff_cancel_left hBC]⟩
      simpa [List.append_assoc] using h
    · exact (isPath_splitWord L hL hcard _ _).2 ⟨A,
        Finset.mem_powersetCard.2
          ⟨Finset.subset_union_left.trans Finset.subset_union_left, rfl⟩,
        by rw [Finset.union_assoc, Finset.union_sdiff_cancel_left hA'],
        by rw [Finset.union_assoc, Finset.union_sdiff_cancel_left hA']⟩

omit hL in
/-- The two trees of splits are one path when an edge is erased. -/
theorem pathOf_trees_eq {A B C : Finset (Fin n)} (h0 : A = ∅ ∨ B = ∅ ∨ C = ∅) :
    pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR, CL ++ [A ∪ B ∪ C] ++ CR] =
      pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR, CL ++ [A ∪ B ∪ C] ++ CR] := by
  rcases h0 with rfl | rfl | rfl
  · by_cases hB : B = ∅ <;> by_cases hC0 : C = ∅ <;> simp [pathOf, hB, hC0]
  · by_cases hA : A = ∅ <;> by_cases hC0 : C = ∅ <;> simp [pathOf, hA, hC0]
  · by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [pathOf, hA, hB]

/-- **The seam crossing of splits** carries the colouring of the left tree to that of the right
one. -/
theorem stateOp_assoc {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (pieceCell K L (.assoc A.card B.card C.card) R)
        (single (pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
          CL ++ [A ∪ B ∪ C] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR,
        CL ++ [A ∪ B ∪ C] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅
  · rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply, pathOf_trees_eq h0]
  · simp only [not_or] at h0
    obtain ⟨hA0, hB0, hC0⟩ := h0
    rw [stateOp_pieceCell x
        (by simp [FoamPiece.labels, eq_comm, Finset.card_eq_zero, hA0, hB0, hC0])
        ((mem_pathsBetween webSucc).1 (show _ ∈ pathsBetween webSucc _
          (visible (CL ++ [A ∪ B ∪ C] ++ CR)) (visible (CL ++ [A, B, C] ++ CR)) by
          rw [show List.map (WebStep.shift (eraseZeros L).length)
              (FoamPiece.assoc A.card B.card C.card).bottom =
                splitWord L A.card B.card ++ splitWord L (A.card + B.card) C.card by
            simp [FoamPiece.bottom, WebStep.shift, splitWord, Finset.card_eq_zero, hA0, hB0, hC0],
            pathsBetween_splitLeft hL hAB hC hA0 hB0 hC0]
          exact Finset.mem_singleton_self _)),
      show List.map (WebStep.shift (eraseZeros L).length)
          (FoamPiece.assoc A.card B.card C.card).top =
            splitWord (L ++ [A.card]) B.card C.card ++ splitWord L A.card (B.card + C.card) by
        simp [FoamPiece.top, WebStep.shift, splitWord, Finset.card_eq_zero, hA0, hB0, hC0,
          eraseZeros],
      pathsBetween_splitRight hL hAB hC hA0 hB0 hC0, Finset.sum_singleton]
    simp [foamWeight]

/-- **The reverse seam crossing of splits.** -/
theorem stateOp_coassoc {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) :
    stateOp (foamLoc x) (pieceCell K L (.coassoc A.card B.card C.card) R)
        (single (pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A, B ∪ C] ++ CR,
          CL ++ [A ∪ B ∪ C] ++ CR]) 1) =
      single (pathOf [CL ++ [A, B, C] ++ CR, CL ++ [A ∪ B, C] ++ CR,
        CL ++ [A ∪ B ∪ C] ++ CR]) (1 : K) := by
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅
  · rw [pieceCell, if_pos (by simpa [FoamPiece.labels, eq_comm, Finset.card_eq_zero] using h0),
      stateOp_one, LinearMap.id_apply, pathOf_trees_eq h0]
  · simp only [not_or] at h0
    obtain ⟨hA0, hB0, hC0⟩ := h0
    rw [stateOp_pieceCell x
        (by simp [FoamPiece.labels, eq_comm, Finset.card_eq_zero, hA0, hB0, hC0])
        ((mem_pathsBetween webSucc).1 (show _ ∈ pathsBetween webSucc _
          (visible (CL ++ [A ∪ B ∪ C] ++ CR)) (visible (CL ++ [A, B, C] ++ CR)) by
          rw [show List.map (WebStep.shift (eraseZeros L).length)
              (FoamPiece.coassoc A.card B.card C.card).bottom =
                splitWord (L ++ [A.card]) B.card C.card ++
                  splitWord L A.card (B.card + C.card) by
            simp [FoamPiece.bottom, WebStep.shift, splitWord, Finset.card_eq_zero, hA0, hB0, hC0,
              eraseZeros],
            pathsBetween_splitRight hL hAB hC hA0 hB0 hC0]
          exact Finset.mem_singleton_self _)),
      show List.map (WebStep.shift (eraseZeros L).length)
          (FoamPiece.coassoc A.card B.card C.card).top =
            splitWord L A.card B.card ++ splitWord L (A.card + B.card) C.card by
        simp [FoamPiece.top, WebStep.shift, splitWord, Finset.card_eq_zero, hA0, hB0, hC0],
      pathsBetween_splitLeft hL hAB hC hA0 hB0 hC0, Finset.sum_singleton]
    simp [foamWeight]

/-- **A dot** is the elementary function of the pigments on its facet. -/
theorem stateOp_dot {S : Finset (Fin n)} {a : ℕ} (hS : S.card = a) (j : Fin a) :
    stateOp (foamLoc x) (pieceCell K L (.dot a j) R) (single (pathOf [CL ++ [S] ++ CR]) 1) =
      elemOn x S ((j : ℕ) + 1) • single (pathOf [CL ++ [S] ++ CR]) (1 : K) := by
  have hS0 : S ≠ ∅ := fun e => by
    subst e
    simp at hS
    subst hS
    exact j.elim0
  rw [stateOp_pieceCell x (by simp [FoamPiece.labels, (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2).ne])
      (c := visible (CL ++ [S] ++ CR)) (c' := visible (CL ++ [S] ++ CR)) (by exact ⟨rfl, rfl⟩),
    show pathsBetween webSucc ((FoamPiece.dot a j).top.map (WebStep.shift (eraseZeros L).length))
        (visible (CL ++ [S] ++ CR)) (visible (CL ++ [S] ++ CR)) =
      {pathOf [CL ++ [S] ++ CR]} by
        ext s
        simp [mem_pathsBetween, FoamPiece.top, IsPath, pathOf],
    Finset.sum_singleton, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  have e : visible (CL ++ [S] ++ CR) = visible CL ++ S :: visible CR := by simp [hS0]
  simp only [foamWeight, pathOf, List.headI_cons, e, length_eraseZeros_eq L hL]
  simp [List.getD_eq_getElem?_getD]

end FoamCat.SymModel
