/-
The pieces that come with the adjunctions of a vertex.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Translatable

/-!
# Pieces of adjunctions

* `FoamCat.translatable_zip`, `FoamCat.translatable_cap`: zips and caps, by mates.
* `FoamCat.translatable_cup_one`, `FoamCat.translatable_unzip_one`: cups and unzips with a front
  edge of label `1`.
* `FoamCat.translatable_dot_one`: a dot of a facet of label `1`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {A B : List ℕ} {a b : ℕ}

/-- The lifts of the webs of one vertex. -/
theorem webLift_vertex (h : FitLabels n m (A ++ [a, b] ++ B)) :
    webLift k n m (mergeWord A a b) (A ++ [a, b] ++ B) =
        ⟨mergeTravel m A a b, mergeIncl k A a b B, mergeProj k A a b B⟩ ∧
      webLift k n m (splitWord A a b) (A ++ [a + b] ++ B) =
        ⟨reverseWord (mergeTravel m A a b), (splitLift k n m A a b B).1,
          (splitLift k n m A a b B).2⟩ := by
  have ha := (h.1 a (by simp)).1
  have hb := (h.1 b (by simp)).1
  have hA : eraseZeros A = A :=
    FitLabels.eraseZeros_left (n := n) (m := m) (B := [a, b] ++ B) (by simpa using h)
  constructor <;>
    simp [mergeWord, splitWord, ha.ne', hb.ne', hA, webLift_single, stepLift, List.drop_append,
      List.drop_eq_nil_of_le]

/-- The sequences at a vertex. -/
theorem wordAct_vertex (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    wordAct (webAct n) (mergeWord A a b) (some (A ++ [a, b] ++ B)) = some (A ++ [a + b] ++ B) ∧
      wordAct (webAct n) (splitWord A a b) (some (A ++ [a + b] ++ B)) =
        some (A ++ [a, b] ++ B) := by
  have e := wordAct_mergeWord (n := n) A a b B hab
  have e' := wordAct_splitWord (n := n) A a b B
  rw [h.eraseZeros_eq, (h.merge hab).eraseZeros_eq] at e e'
  exact ⟨e, e'⟩

/-- **A zip.** -/
theorem translatable_zip (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    Translatable k n m (A ++ [a, b] ++ B) [] (splitWord A a b ++ mergeWord A a b)
      (pieceCell k A (.zip a b) B) := by
  obtain ⟨e₁, e₂⟩ := webLift_vertex (k := k) h
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h hab
  obtain ⟨f₁, f₂, -⟩ := webLift_append (k := k) h w₁ w₂
  rw [e₁, e₂] at f₁ f₂
  rw [Translatable, f₁, f₂]
  simpa [webLift] using (isSplitLift_splitLift (k := k) h hab).2.1

/-- **A cap.** -/
theorem translatable_cap (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    Translatable k n m (A ++ [a + b] ++ B) (mergeWord A a b ++ splitWord A a b) []
      (pieceCell k A (.cap a b) B) := by
  obtain ⟨e₁, e₂⟩ := webLift_vertex (k := k) h
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h hab
  obtain ⟨f₁, -, f₃⟩ := webLift_append (k := k) (h.merge hab) w₂ w₁
  rw [e₁, e₂] at f₁ f₃
  rw [Translatable, f₁, f₃]
  simpa [webLift] using (isSplitLift_splitLift (k := k) h hab).2.2.1

/-- A split with a front edge of label `1` is its lift. -/
theorem lift_one (h : FitLabels n m (A ++ [a, 1] ++ B)) (ha : a + 1 ≤ n) :
    mergeIncl k A a 1 B = 1 ∧ mergeProj k A a 1 B = 1 ∧ (splitLift k n m A a 1 B).1 = 1 ∧
      (splitLift k n m A a 1 B).2 = 1 := by
  obtain ⟨-, t₂, t₃⟩ := travel_one (k := k)
    (R := List.replicate (2 * 1 - 1) 0 ++ spreadSlots B) (2 * a - 1) (spreadSlots A) a
  exact ⟨t₃, t₂, (isSplitLift_splitLift (k := k) h ha).2.2.2 rfl⟩

/-- **A cup with a front edge of label `1`.** -/
theorem translatable_cup_one (h : FitLabels n m (A ++ [a, 1] ++ B)) (ha : a + 1 ≤ n) :
    Translatable k n m (A ++ [a + 1] ++ B) [] (mergeWord A a 1 ++ splitWord A a 1)
      (pieceCell k A (.cup a 1) B) := by
  obtain ⟨e₁, e₂⟩ := webLift_vertex (k := k) h
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h ha
  obtain ⟨f₁, f₂, -⟩ := webLift_append (k := k) (h.merge ha) w₂ w₁
  obtain ⟨l₁, -, l₃, -⟩ := lift_one (k := k) h ha
  rw [e₁, e₂] at f₁ f₂
  simp only [l₁, l₃, map_one, mul_one] at f₂
  rw [Translatable, f₁, f₂]
  simpa [webLift] using (fromDiagram_cup_unzip_one (k := k) h ha).1

/-- **An unzip with a front edge of label `1`.** -/
theorem translatable_unzip_one (h : FitLabels n m (A ++ [a, 1] ++ B)) (ha : a + 1 ≤ n) :
    Translatable k n m (A ++ [a, 1] ++ B) (splitWord A a 1 ++ mergeWord A a 1) []
      (pieceCell k A (.unzip a 1) B) := by
  obtain ⟨e₁, e₂⟩ := webLift_vertex (k := k) h
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h ha
  obtain ⟨f₁, -, f₃⟩ := webLift_append (k := k) h w₁ w₂
  obtain ⟨-, l₂, -, l₄⟩ := lift_one (k := k) h ha
  rw [e₁, e₂] at f₁ f₃
  simp only [l₂, l₄, map_one, mul_one] at f₃
  rw [Translatable, f₁, f₃]
  simpa [webLift] using (fromDiagram_cup_unzip_one (k := k) h ha).2

/-- **A dot of a facet of label `1`**: it stands on a rung to the right and back. -/
theorem translatable_dot_one (h : FitLabels n m (A ++ [1] ++ B)) :
    Translatable k n m (A ++ [1] ++ B) [] [] (pieceCell k A (.dot 1 0) B) := by
  set lam := spreadWeight m (A ++ [1] ++ B)
  have hb : IsBounded n lam := h.isBounded
  have hd : labels lam = spreadSlots A ++ (0 + 1) :: 0 :: spreadSlots B := by
    rw [h.labels_eq]
    simp [spreadSlots]
  have hn := (h.1 1 (by simp)).2
  have hlt : (spreadSlots A).length < m - 1 := by
    have e := congrArg List.length hd
    simp [labels] at e
    omega
  set i : Fin (m - 1) := ⟨(spreadSlots A).length, hlt⟩
  set nu := act (glRoot m) (-1, i) lam with hnu
  have hl := labels_rung_of_cut (n := n) (i := i) (L := spreadSlots A) rfl hd (-1) hb
  rw [if_neg (by decide)] at hl
  have hb' : IsBounded n nu := fun t => by
    have e₀ := hb t
    obtain ⟨-, ha, hz, -⟩ := toNat_of_cut (i := i) (L := spreadSlots A) rfl hd
    rw [show nu t = lam t + signedRoot (-1) i t from rfl, signedRoot_apply]
    split_ifs with h₁ h₂
    · rw [show t = leftUpright i from Fin.ext h₁] at e₀ ⊢
      simp only [Units.val_neg, Units.val_one]
      omega
    · rw [show t = rightUpright i from Fin.ext h₂] at e₀ ⊢
      simp only [Units.val_neg, Units.val_one]
      omega
    · simpa using e₀
  have back : act (glRoot m) ((1 : ℤˣ), i) nu = lam := by simp [hnu, act]
  obtain ⟨L, a, b, K, hd', hi, -, -, -, g₂, g₃, -⟩ :=
    exists_adjunctions_rung (k := k) i hb' (back.symm ▸ hb)
  obtain ⟨rfl, e⟩ := List.append_inj (hd'.symm.trans hl) hi
  simp only [List.cons.injEq, Nat.add_sub_cancel, Nat.add_right_cancel_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨f₁, f₂, f₃, f₄⟩ := rungFoams_zero (k := k) (spreadSlots A) 0 (spreadSlots B)
  rw [f₂, back] at g₂
  rw [f₃, back] at g₃
  have d := fromDiagram_topDot (k := k) (i := i) (L := spreadSlots A) (A := 0) (r := 0) (f := 0)
    (R := spreadSlots B) rfl hb' hd' (by omega)
  obtain ⟨w, -⟩ := rungWord_of_cut_neg (i := i) (L := spreadSlots A) (a := 0) (b := 0)
    (R := spreadSlots B) rfl hd hb hb'
  have e := d.whisk [] [((-1 : ℤˣ), i)] (lam := lam) ⟨hb, hb'⟩ rfl
  rw [w] at e
  simp only [topDot, ladder, zero_add, List.replicate_one, whisk_nil, dotFoam, placed, rungWord,
    mergeWord_eq_nil, splitWord_eq_nil, true_or, or_true, fRung, List.append_nil,
    List.nil_append] at e
  have key := (g₃.mul e).mul g₂
  rw [Translatable]
  simp only [webLift, one_mul, mul_one]
  rw [pieceCell_eq_one _ _ (π := .cup 0 1) (by simp [FoamPiece.labels]),
    pieceCell_eq_one _ _ (π := .cap 0 1) (by simp [FoamPiece.labels]), one_mul, mul_one] at key
  rwa [pieceCell_congr _
    (by simp [eraseZeros_append, eraseZeros_spreadSlots, eraseZeros_cons_zero] :
      eraseZeros (spreadSlots A ++ [0]) = eraseZeros A)
    ((eraseZeros_cons_zero _).trans (eraseZeros_spreadSlots B))] at key

end FoamCat
