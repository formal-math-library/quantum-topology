/-
A strand of label one that travels through zeros.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.TravelWord

/-!
# A thin strand that travels through zeros

The ladder of a travelling strand of label `1` is the merge itself and the ladder back is the
split, so the units and counits of both adjunctions of the merge and the split come from diagrams.

* `FoamCat.travel_one`: nothing is retracted.
* `FoamCat.thinTravel_spec`: the word back and the four foams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {R : List ℕ}

/-- A travelling strand of label `1` needs no retraction. -/
theorem travel_one : ∀ (j : ℕ) (P : List ℕ) (A : ℕ),
    travelLadder P A 1 j = mergeWord P A 1 ∧ travelMerge k R P A 1 j = 1 ∧
      travelSplit k R P A 1 j = 1
  | 0, P, A => by
    simp [travelLadder, travelMerge, travelSplit, ladder, thickMerge, thickSplit, ladderStair,
      eRung_full]
  | j + 1, P, A => by
    obtain ⟨h₁, h₂, h₃⟩ := travel_one j (P ++ [A]) 0
    simp [travelLadder, travelMerge, travelSplit, ladder, thickMerge, thickSplit, ladderStair,
      eRung_full, h₁, h₂, h₃, mergeWord_eq_nil]

/-- The foams of one rung on an upright with label `1` to its right. -/
theorem rungFoams_zero (L : List ℕ) (a : ℕ) (K : List ℕ) :
    cupFEFoam k L a 0 K = pieceCell k L (.zip a 1) (0 :: K) ∧
      capEFFoam k L a 0 K = pieceCell k L (.cap a 1) (0 :: K) ∧
      cupEFFoam k L a 0 K = pieceCell k L (.cup a 1) (0 :: K) ∧
      capFEFoam k L a 0 K = pieceCell k L (.unzip a 1) (0 :: K) := by
  simp [cupFEFoam, capEFFoam, cupEFFoam, capFEFoam, placed, pieceCell, mergeWord_eq_nil,
    splitWord_eq_nil, FoamPiece.labels]

/-- **The word back of a travelling strand of label `1` and its four foams.** -/
theorem thinTravel_spec : ∀ {j : ℕ} {P : List ℕ} {A : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = P ++ A :: (List.replicate j 0 ++ 1 :: R) → A + 1 ≤ n →
    WordBounded n (reverseWord (travelWord m P.length 1 j))
        (wordAct (act (glRoot m)) (travelWord m P.length 1 j) lam) ∧
      rungWord n (reverseWord (travelWord m P.length 1 j))
        (wordAct (act (glRoot m)) (travelWord m P.length 1 j) lam) = splitWord P A 1 ∧
      FromDiagram k n lam [] (reverseWord (travelWord m P.length 1 j) ++ travelWord m P.length 1 j)
        (pieceCell k P (.zip A 1) R) ∧
      FromDiagram k n (wordAct (act (glRoot m)) (travelWord m P.length 1 j) lam)
        (travelWord m P.length 1 j ++ reverseWord (travelWord m P.length 1 j)) []
        (pieceCell k P (.cap A 1) R) ∧
      FromDiagram k n (wordAct (act (glRoot m)) (travelWord m P.length 1 j) lam) []
        (travelWord m P.length 1 j ++ reverseWord (travelWord m P.length 1 j))
        (pieceCell k P (.cup A 1) R) ∧
      FromDiagram k n lam (reverseWord (travelWord m P.length 1 j) ++ travelWord m P.length 1 j) []
        (pieceCell k P (.unzip A 1) R)
  | 0, P, A, lam, h, hd, hA => by
    have hd₁ : labels lam = P ++ A :: (0 + 1) :: R := by simpa using hd
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have hx : travelWord m P.length 1 0 = [(1, ⟨P.length, hlt⟩)] := by
      simp [travelWord, blockAt, hlt]
    obtain ⟨-, hb, hl, -⟩ := travelWord_spec (j := 0) (P := P) (A := A) (b := 1) h hd hA
    have hb' := hb.target
    rw [hx, wordAct_cons, wordAct_nil] at hb' hl ⊢
    obtain ⟨L, a, b, K, hd', hi, -, -, g₁, g₂, g₃, g₄⟩ :=
      exists_adjunctions_rung (k := k) ⟨P.length, hlt⟩ h hb'
    obtain ⟨rfl, e⟩ := List.append_inj (hd'.symm.trans hd₁) hi
    simp only [List.cons.injEq, Nat.add_right_cancel_iff] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have back : act (glRoot m) ((-1 : ℤˣ), (⟨L.length, hlt⟩ : Fin (m - 1)))
        (act (glRoot m) (1, ⟨L.length, hlt⟩) lam) = lam := by simp [act]
    obtain ⟨w, -⟩ := rungWord_of_cut_neg (i := ⟨L.length, hlt⟩) (L := L) (a := a) (b := 0) (R := K)
      rfl (by simpa using hl) hb' (by rw [back]; exact h)
    obtain ⟨f₁, f₂, f₃, f₄⟩ := rungFoams_zero (k := k) L a K
    have hK : ∀ π, pieceCell k L π (0 :: K) = pieceCell k L π K := fun π =>
      pieceCell_congr π rfl (eraseZeros_cons_zero K)
    rw [f₁, hK] at g₁
    rw [f₂, hK] at g₂
    rw [f₃, hK] at g₃
    rw [f₄, hK] at g₄
    refine ⟨⟨hb', by simpa [reverseWord, back] using h⟩, ?_, g₁, g₂, g₃, g₄⟩
    simpa [reverseWord, fRung, mergeWord_eq_nil] using w
  | j + 1, P, A, lam, h, hd, hA => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have hd' : labels lam = P ++ [A] ++ 0 :: (List.replicate j 0 ++ 1 :: R) := by
      rw [hd]; simp [List.replicate_succ]
    obtain ⟨-, hw, hl, hr⟩ := travelWord_spec (j := j) (P := P ++ [A]) (A := 0) (b := 1) h hd'
      (by omega)
    obtain ⟨hb₁, hr₁, k₁, k₂, k₃, k₄⟩ := thinTravel_spec (j := j) (P := P ++ [A]) (A := 0) h hd'
      (by omega)
    rw [List.length_append, List.length_singleton] at hw hl hr hb₁ hr₁ k₁ k₂ k₃ k₄
    rw [(travel_one (k := k) (R := R) j (P ++ [A]) 0).1, mergeWord_eq_nil _ _ _ (.inl rfl)] at hr
    rw [splitWord_eq_nil _ _ _ (.inl rfl)] at hr₁
    simp only [pieceCell_eq_one _ R
      (show 0 ∈ FoamPiece.labels (.zip 0 1) by simp [FoamPiece.labels]),
      pieceCell_eq_one _ R (show 0 ∈ FoamPiece.labels (.cap 0 1) by simp [FoamPiece.labels]),
      pieceCell_eq_one _ R (show 0 ∈ FoamPiece.labels (.cup 0 1) by simp [FoamPiece.labels]),
      pieceCell_eq_one _ R (show 0 ∈ FoamPiece.labels (.unzip 0 1) by simp [FoamPiece.labels])]
      at k₁ k₂ k₃ k₄
    have hx : travelWord m P.length 1 (j + 1) =
        (1, (⟨P.length, hlt⟩ : Fin (m - 1))) :: travelWord m (P.length + 1) 1 j := by
      simp [travelWord, blockAt, hlt]
    rw [hx, wordAct_cons]
    generalize travelWord m (P.length + 1) 1 j = y at hw hl hr hb₁ hr₁ k₁ k₂ k₃ k₄ ⊢
    set mu := wordAct (act (glRoot m)) y lam with hmu
    set i : Fin (m - 1) := ⟨P.length, hlt⟩
    have hd₁ : labels mu = P ++ A :: (0 + 1) :: (List.replicate (j + 1) 0 ++ R) := by
      rw [hl]; simp
    obtain ⟨-, hb', hl', -⟩ := rungWord_replicate_of_cut (i := i) (L := P) rfl (r := 1) (f := 0)
      hw.target hd₁ hA
    simp only [List.replicate_one, wordAct_cons, wordAct_nil, ← hmu] at hb' hl'
    obtain ⟨L, a, b, K, hd₂, hi, -, -, g₁, g₂, g₃, g₄⟩ :=
      exists_adjunctions_rung (k := k) i hw.target hb'
    obtain ⟨rfl, e⟩ := List.append_inj (hd₂.symm.trans hd₁) hi
    simp only [List.cons.injEq, Nat.add_right_cancel_iff] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    set nu := act (glRoot m) (1, i) mu with hnu
    have back : act (glRoot m) ((-1 : ℤˣ), i) nu = mu := by simp [hnu, act]
    obtain ⟨w, -⟩ := rungWord_of_cut_neg (i := i) (L := L) (a := a) (b := 0)
      (R := List.replicate (j + 1) 0 ++ R) rfl (by simpa using hl') hb'
      (by rw [back]; exact hw.target)
    obtain ⟨f₁, f₂, f₃, f₄⟩ := rungFoams_zero (k := k) L a (List.replicate (j + 1) 0 ++ R)
    have hK : ∀ π, pieceCell k L π (0 :: (List.replicate (j + 1) 0 ++ R)) = pieceCell k L π R :=
      fun π => pieceCell_congr π rfl (by simp [eraseZeros])
    rw [f₁, hK] at g₁
    rw [f₂, hK] at g₂
    rw [f₃, hK] at g₃
    rw [f₄, hK] at g₄
    have hm : WordBounded n [((-1 : ℤˣ), i)] nu :=
      ⟨hb', by rw [wordAct_nil, back]; exact hw.target⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [reverseWord_cons, WordBounded, Translation.good_append]
      exact ⟨hm, by rw [wordAct_cons, wordAct_nil, back]; exact hb₁⟩
    · rw [reverseWord_cons, rungWord_append, wordAct_cons, wordAct_nil, back, hr₁, w]
      simp [fRung, mergeWord_eq_nil]
    · have e := g₁.whisk (reverseWord y) y hw
        (by simp only [wordAct_cons, wordAct_nil, ← hmu, ← hnu, back])
      simp [← hmu, hr, hr₁] at e k₁
      simpa [reverseWord_cons] using k₁.mul e
    · have e := FromDiagram.whisk (x := y ++ reverseWord y) (y := []) [(1, i)] [(-1, i)] hm
        (by simp [wordAct_append, wordAct_cons, wordAct_reverseWord, back, hmu])
        (by rw [wordAct_cons, wordAct_nil, back]; exact k₂)
      simp only [map_one] at e
      simpa [reverseWord_cons] using e.mul g₂
    · have e := FromDiagram.whisk (x := []) (y := y ++ reverseWord y) [(1, i)] [(-1, i)] hm
        (by simp [wordAct_append, wordAct_cons, wordAct_reverseWord, back, hmu])
        (by rw [wordAct_cons, wordAct_nil, back]; exact k₃)
      simp only [map_one] at e
      simpa [reverseWord_cons] using g₃.mul e
    · have e := g₄.whisk (reverseWord y) y hw
        (by simp only [wordAct_cons, wordAct_nil, ← hmu, ← hnu, back])
      simp [← hmu, hr, hr₁] at e k₄
      simpa [reverseWord_cons] using e.mul k₄

end FoamCat
