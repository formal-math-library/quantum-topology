/-
The KLR relations hold in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.SquareSound
import Canon.Lemmas.FoamCategories.SymModel.TripleSquareTwo

/-!
# The KLR relations in the colouring model

* `FoamCat.SymModel.exists_of_isPath_squareI`, `FoamCat.SymModel.exists_of_isPath_squareN`: the
  paths of the two squares.
* `FoamCat.SymModel.stateOp_klrFoamRel`: the relations vanish on the paths.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- A step in front of a path. -/
theorem pathOf_glue (a b : List (Finset (Fin n))) (V : List (List (Finset (Fin n)))) :
    (pathOf [a, b]).dropLast ++ pathOf (b :: V) = pathOf (a :: b :: V) :=
  (pathOf_append_cons [a] b V).symm

/-- Two steps in front of a path. -/
theorem pathOf_glue_two (a b d : List (Finset (Fin n))) (V : List (List (Finset (Fin n)))) :
    (pathOf [a, b, d]).dropLast ++ pathOf (d :: V) = pathOf (a :: b :: d :: V) :=
  (pathOf_append_cons [a, b] d V).symm

variable {L : List ℕ} {CL CR : List (Finset (Fin n))} (hL : CL.map Finset.card = L)
  {S A : Finset (Fin n)} {c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))}
include hL

/-- The paths of a merge followed by a split. -/
theorem exists_of_isPath_squareI {c d : ℕ} (hcd : c + d = S.card + A.card)
    (h : IsPath (succStep webSucc) (splitWord L c d ++ mergeWord L S.card A.card)
      (visible (CL ++ [S, A] ++ CR)) c' s) :
    ∃ C D, Disjoint S A ∧ Disjoint C D ∧ C ∪ D = S ∪ A ∧ C.card = c ∧ D.card = d ∧
      c' = visible (CL ++ [C, D] ++ CR) ∧
      s = pathOf [CL ++ [C, D] ++ CR, CL ++ [S ∪ A] ++ CR, CL ++ [S, A] ++ CR] := by
  obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append h
  obtain ⟨hSA, rfl, rfl⟩ := (isPath_mergeWord L hL S A _ _).1 h₂
  have hc : (S ∪ A).card = c + d := by rw [Finset.card_union_of_disjoint hSA, hcd]
  obtain ⟨C, hC, rfl, rfl⟩ := (isPath_splitWord L hL hc _ _).1 h₁
  obtain ⟨hCS, hCc⟩ := Finset.mem_powersetCard.1 hC
  refine ⟨C, (S ∪ A) \ C, hSA, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCS, hCc, ?_,
    rfl, pathOf_glue _ _ _⟩
  rw [Finset.card_sdiff_of_subset hCS]
  omega

/-- The paths of a split followed by a merge. -/
theorem exists_of_isPath_squareN {a c e : ℕ} (hS : S.card = c + e) (hA : A.card = a)
    (h : IsPath (succStep webSucc) (squareN L a c e) (visible (CL ++ [S, A] ++ CR)) c' s) :
    ∃ C E, Disjoint C E ∧ C ∪ E = S ∧ C.card = c ∧ E.card = e ∧ Disjoint E A ∧
      c' = visible (CL ++ [C, E ∪ A] ++ CR) ∧
      s = pathOf [CL ++ [C, E ∪ A] ++ CR, CL ++ [C, E, A] ++ CR, CL ++ [C ∪ E, A] ++ CR] := by
  obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append h
  have h₂' : IsPath (succStep webSucc) (splitWord L c e) (visible (CL ++ [S] ++ A :: CR)) m s₂ := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂
  obtain ⟨C, hC, rfl, rfl⟩ := (isPath_splitWord L hL hS _ _).1 h₂'
  obtain ⟨hCS, hCc⟩ := Finset.mem_powersetCard.1 hC
  have hEc : (S \ C).card = e := by
    rw [Finset.card_sdiff_of_subset hCS]
    omega
  have hLC : (CL ++ [C]).map Finset.card = L ++ [c] := by simp [hL, hCc]
  have h₁' : IsPath (succStep webSucc) (mergeWord (L ++ [c]) (S \ C).card A.card)
      (visible ((CL ++ [C]) ++ [S \ C, A] ++ CR)) c' s₁ := by
    rw [hEc, hA]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₁
  obtain ⟨hEA, rfl, rfl⟩ := (isPath_mergeWord _ hLC (S \ C) A _ _).1 h₁'
  refine ⟨C, S \ C, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCS, hCc, hEc, hEA, ?_, ?_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
  · simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue,
      Finset.union_sdiff_of_subset hCS]

omit hL in
/-- **The KLR relations hold.** -/
theorem stateOp_klrFoamRel {K : Type*} [Field K] {x : Fin n → K} (hx : Function.Injective x)
    {o : Option (List ℕ)} {u v : List WebStep} {ρ : FoamCell K} (hρ : ρ ∈ klrFoamRel K n o u v)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  rcases hρ.2 with ⟨L, a, q, e, R, -, -, rfl, rfl, -, rfl⟩ |
    ⟨L, a, b, q, d, R, -, hbq, heq, rfl, rfl, -, rfl⟩ |
    ⟨L, a, q, e, R, -, -, rfl, rfl, -, rfl⟩ | ⟨L, e, R, rfl, rfl, -, rfl⟩ |
    ⟨L, e, R, rfl, rfl, -, rfl⟩
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, A, rfl, hS, hA⟩ := exists_of_map_card_pair hM
    rw [squareI, ← hS, ← hA] at hs
    obtain ⟨C, D, hSA, hCD, hu, hC, -, -, rfl⟩ := exists_of_isPath_squareI hL (by omega) hs
    exact stateOp_squareToN_squareToI hL hx hSA hCD hu hS hA hC
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, A, rfl, hS, hA⟩ := exists_of_map_card_pair hM
    rw [← hS, ← hA] at hs
    obtain ⟨C, D, -, -, hu, hC, hD, -, rfl⟩ := exists_of_isPath_squareI hL (by omega) hs
    exact stateOp_overfullSquare hL hbq hu hS hA hC hD
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, A, rfl, hS, hA⟩ := exists_of_map_card_pair hM
    obtain ⟨C, E, hCE, rfl, hC, hE, hEA, -, rfl⟩ := exists_of_isPath_squareN hL hS hA hs
    exact stateOp_squareToI_squareToN hL hx hCE hEA hC hE hA
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨S, A, rfl, hS, hA⟩ := exists_of_map_card_pair hM
    rw [List.append_assoc] at hs
    obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
    obtain ⟨P, E, hPE, rfl, hP, hE, hEA, rfl, rfl⟩ :=
      exists_of_isPath_squareN hL (c := 1) (e := e) (a := 1) (by omega) hA h₂
    obtain ⟨m, s₃, s₄, h₃, h₄, rfl⟩ := exists_of_isPath_append h₁
    have hLP : (CL ++ [P]).map Finset.card = L ++ [1] := by simp [hL, hP]
    have hEAc : (E ∪ A).card = 1 + e := by
      rw [Finset.card_union_of_disjoint hEA, hE, hA, Nat.add_comm]
    have h₄' : IsPath (succStep webSucc) (splitWord (L ++ [1]) 1 e)
        (visible ((CL ++ [P]) ++ [E ∪ A] ++ CR)) m s₄ := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₄
    obtain ⟨Q, hQ, rfl, rfl⟩ := (isPath_splitWord _ hLP hEAc _ _).1 h₄'
    obtain ⟨hQS, hQc⟩ := Finset.mem_powersetCard.1 hQ
    have h₃' : IsPath (succStep webSucc) (mergeWord L P.card Q.card)
        (visible (CL ++ [P, Q] ++ ((E ∪ A) \ Q) :: CR)) c' s₃ := by
      rw [hP, hQc]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₃
    obtain ⟨hPQ, -, rfl⟩ := (isPath_mergeWord L hL P Q _ _).1 h₃'
    have hT := stateOp_tripleA (x := x) (R := R) (CR := CR) hL hx hP hQc hA hE hPQ
      (Finset.disjoint_sdiff (s := Q) (t := E ∪ A)) hPE hEA (Finset.union_sdiff_of_subset hQS)
    simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue,
      pathOf_glue_two] at hT ⊢
    exact hT
  · obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc
    obtain ⟨E, S, rfl, hE, hS⟩ := exists_of_map_card_pair hM
    rw [List.append_assoc] at hs
    obtain ⟨m, s₁, s₂, h₁, h₂, rfl⟩ := exists_of_isPath_append hs
    obtain ⟨m', s₃, s₄, h₃, h₄, rfl⟩ := exists_of_isPath_append h₂
    have hLE : (CL ++ [E]).map Finset.card = L ++ [e] := by simp [hL, hE]
    have h₄' : IsPath (succStep webSucc) (splitWord (L ++ [e]) 1 1)
        (visible ((CL ++ [E]) ++ [S] ++ CR)) m' s₄ := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₄
    obtain ⟨P, hP, rfl, rfl⟩ := (isPath_splitWord _ hLE hS _ _).1 h₄'
    obtain ⟨hPS, hPc⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨Q, hPQ, rfl⟩ : ∃ Q, Disjoint P Q ∧ P ∪ Q = S :=
      ⟨S \ P, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPS⟩
    have hQ : Q.card = 1 := by
      rw [Finset.card_union_of_disjoint hPQ] at hS
      omega
    rw [Finset.union_sdiff_cancel_left hPQ] at *
    have h₃' : IsPath (succStep webSucc) (mergeWord L E.card P.card)
        (visible (CL ++ [E, P] ++ Q :: CR)) m s₃ := by
      rw [hE, hPc]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₃
    obtain ⟨hEP, rfl, rfl⟩ := (isPath_mergeWord L hL E P _ _).1 h₃'
    have hEPc : (E ∪ P).card = 1 + e := by
      rw [Finset.card_union_of_disjoint hEP, hE, hPc, Nat.add_comm]
    have h₁' : IsPath (succStep webSucc) (squareN L 1 1 e) (visible (CL ++ [E ∪ P, Q] ++ CR))
        c' s₁ := by
      simpa only [squareN, List.append_assoc, List.cons_append, List.nil_append] using h₁
    obtain ⟨C, G, hCG, hu, hC, -, hGQ, -, rfl⟩ :=
      exists_of_isPath_squareN hL hEPc hQ h₁'
    have hT := stateOp_tripleB (x := x) (R := R) (CR := CR) hL hx hPc hQ hC hE hPQ hEP hCG hGQ hu
    simp only [List.append_assoc, List.cons_append, List.nil_append, pathOf_glue, hu,
      pathOf_glue_two] at hT ⊢
    exact hT

end FoamCat.SymModel
