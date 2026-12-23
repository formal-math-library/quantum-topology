/-
Seam crossings of merges with a last label one are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.AdjunctionPieces
import Canon.Lemmas.FoamCategories.BulletClosed.SeamTravel

/-!
# Thin seam crossings

The seam crossings of merges of `a`, `b`, `1` come from diagrams between the lifts: the strand of
label `1` first comes next to `b`, which costs nothing, and then crosses the seam.

* `FoamCat.travelWord_add`: a travelling word in two stages.
* `FoamCat.fromDiagram_farTravel`: a distant thin strand passes a travelling strand.
* `FoamCat.mergeSeam_congr`: the seam crossings only see the labels that are not `0`.
* `FoamCat.translatable_mergeSeams_one`: the theorem.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- A travelling word in two stages. -/
theorem travelWord_add (b : ℕ) : ∀ S j₁ j₂ : ℕ, travelWord m S b (j₁ + j₂ + 1) =
    travelWord m S b j₁ ++ travelWord m (S + j₁ + 1) b j₂
  | S, 0, j₂ => by simp [travelWord]
  | S, j₁ + 1, j₂ => by
    show travelWord m S b (j₁ + 1 + j₂ + 1) =
      blockAt m S b ++ travelWord m (S + 1) b j₁ ++ _
    rw [travelWord, show j₁ + 1 + j₂ = j₁ + j₂ + 1 by omega, travelWord_add b (S + 1) j₁ j₂,
      List.append_assoc, show S + 1 + j₁ + 1 = S + (j₁ + 1) + 1 by omega]

/-- A distant thin strand passes a travelling strand by the identity foam, both ways. -/
theorem fromDiagram_farTravel {b l : ℕ} {R : List ℕ} : ∀ {j : ℕ} {P : List ℕ} {A : ℕ}
    {lam : Fin m → ℤ}, IsBounded n lam →
    labels lam = P ++ A :: (List.replicate j 0 ++ b :: 0 :: (List.replicate l 0 ++ 1 :: R)) →
    A + b ≤ n → 1 ≤ n →
    FromDiagram k n lam (travelWord m (P.length + j + 2) 1 l ++ travelWord m P.length b j)
        (travelWord m P.length b j ++ travelWord m (P.length + j + 2) 1 l) 1 ∧
      FromDiagram k n lam (travelWord m P.length b j ++ travelWord m (P.length + j + 2) 1 l)
        (travelWord m (P.length + j + 2) 1 l ++ travelWord m P.length b j) 1
  | 0, P, A, lam, h, hd, hA, hn => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have e := fromDiagram_farMove (k := k) (i := ⟨P.length, hlt⟩) (L := P) rfl (K := []) (r := b)
      (f := 0) (j := l) h (by simpa using hd) hA hn
    simpa [travelWord, blockAt, hlt] using e
  | j + 1, P, A, lam, h, hd, hA, hn => by
    have hlt : P.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have hd' : labels lam = P ++ [A] ++
        0 :: (List.replicate j 0 ++ b :: 0 :: (List.replicate l 0 ++ 1 :: R)) := by
      rw [hd]; simp [List.replicate_succ]
    obtain ⟨ihd, ihu⟩ := fromDiagram_farTravel (j := j) (P := P ++ [A]) (A := 0) h hd'
      (by omega) hn
    obtain ⟨-, hw, hl, -⟩ := travelWord_spec (n := n) (j := j) (P := P ++ [A]) (A := 0) (b := b)
      (R := 0 :: (List.replicate l 0 ++ 1 :: R)) h hd' (by omega)
    obtain ⟨fd, fu⟩ := fromDiagram_farMove (k := k) (i := ⟨P.length, hlt⟩) (L := P) rfl
      (K := List.replicate (j + 1) 0) (r := b) (f := 0) (j := l) (A := A) (R := R) hw.target
      (by rw [hl]; simp) hA hn
    simp only [List.length_append, List.length_singleton, List.length_replicate,
      show P.length + 2 + (j + 1) = P.length + (j + 1) + 2 by omega,
      show P.length + 1 + j + 2 = P.length + (j + 1) + 2 by omega] at ihd ihu fd fu hw
    rw [travelWord, blockAt, dif_pos hlt]
    set B := List.replicate b ((1 : ℤˣ), (⟨P.length, hlt⟩ : Fin (m - 1)))
    set t := travelWord m (P.length + 1) b j
    set T := travelWord m (P.length + (j + 1) + 2) 1 l
    have u₁ := ihd.whisk B [] h (wordAct_append_comm _ _ _)
    have u₂ := ihu.whisk B [] h (wordAct_append_comm _ _ _)
    have w₁ := fd.whisk [] t hw (wordAct_append_comm _ _ _)
    have w₂ := fu.whisk [] t hw (wordAct_append_comm _ _ _)
    simp only [List.append_nil, List.nil_append, List.append_assoc, map_one] at u₁ u₂ w₁ w₂ ⊢
    exact ⟨by simpa using w₁.mul u₁, by simpa using u₂.mul w₂⟩

/-- The seam crossings of merges only see the labels that are not `0`. -/
theorem mergeSeam_congr {L L' R R' : List ℕ} (a b c : ℕ) (hL : eraseZeros L = eraseZeros L')
    (hR : eraseZeros R = eraseZeros R') :
    mergeCoassoc k L a b c R = mergeCoassoc k L' a b c R' ∧
      mergeAssoc k L a b c R = mergeAssoc k L' a b c R' := by
  have hLa : ∀ x, eraseZeros (L ++ [x]) = eraseZeros (L' ++ [x]) := fun x => by
    rw [eraseZeros_append, hL, ← eraseZeros_append]
  have hRa : ∀ x, eraseZeros (x :: R) = eraseZeros (x :: R') := fun x => by
    rw [← List.singleton_append, eraseZeros_append, hR, ← eraseZeros_append]; rfl
  have e : ∀ π, pieceCell k L π R = pieceCell k L' π R' := fun π => pieceCell_congr π hL hR
  have e₁ : ∀ x π, pieceCell k (L ++ [x]) π R = pieceCell k (L' ++ [x]) π R' := fun x π =>
    pieceCell_congr π (hLa x) hR
  have e₂ : ∀ x π, pieceCell k L π (x :: R) = pieceCell k L' π (x :: R') := fun x π =>
    pieceCell_congr π hL (hRa x)
  have w : ∀ x y, mergeWord L x y = mergeWord L' x y ∧ splitWord L x y = splitWord L' x y ∧
      ∀ z, mergeWord (L ++ [z]) x y = mergeWord (L' ++ [z]) x y ∧
        splitWord (L ++ [z]) x y = splitWord (L' ++ [z]) x y := fun x y => by
    simp [mergeWord, splitWord, hL, hLa]
  simp only [mergeCoassoc, mergeAssoc, placed, mergeLeft, mergeRight, e, e₁, e₂,
    fun x y => (w x y).1, fun x y => (w x y).2.1, fun x y z => ((w x y).2.2 z).1,
    fun x y z => ((w x y).2.2 z).2, and_self]

variable {A B : List ℕ} {a b : ℕ}

/-- **The seam crossings of merges of `a`, `b`, `1`** are translatable, both ways. -/
theorem translatable_mergeSeams_one (h : FitLabels n m (A ++ [a, b, 1] ++ B))
    (hab : a + b + 1 ≤ n) :
    Translatable k n m (A ++ [a, b, 1] ++ B) (mergeLeft A a b 1) (mergeRight A a b 1)
        (mergeCoassoc k A a b 1 B) ∧
      Translatable k n m (A ++ [a, b, 1] ++ B) (mergeRight A a b 1) (mergeLeft A a b 1)
        (mergeAssoc k A a b 1 B) := by
  have ha := (h.1 a (by simp)).1
  have hb := (h.1 b (by simp)).1
  have hL : FitLabels n m (A ++ [a, b] ++ 1 :: B) := by simpa using h
  have hR : FitLabels n m (A ++ [a] ++ [b, 1] ++ B) := by simpa using h
  have hL' : FitLabels n m (A ++ [a + b, 1] ++ B) := by simpa using hL.merge (by omega)
  have hR' : FitLabels n m (A ++ [a, b + 1] ++ B) := by simpa using hR.merge (by omega)
  -- the lifts
  obtain ⟨e₁, -⟩ := webLift_vertex (k := k) hL
  obtain ⟨e₂, -⟩ := webLift_vertex (k := k) hR
  obtain ⟨e₃, -⟩ := webLift_vertex (k := k) hL'
  obtain ⟨e₄, -⟩ := webLift_vertex (k := k) hR'
  obtain ⟨w₁, -⟩ := wordAct_vertex hL (by omega)
  obtain ⟨w₂, -⟩ := wordAct_vertex hR (by omega)
  obtain ⟨w₃, -⟩ := wordAct_vertex hL' (by omega)
  obtain ⟨w₄, -⟩ := wordAct_vertex hR' (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at w₁ w₂ w₃ w₄ e₁ e₂ e₃ e₄
  obtain ⟨f₁, f₂, f₃⟩ := webLift_append (k := k) h (r := A ++ [a + b, 1] ++ B)
    (by simpa using w₁) (by simpa using w₃)
  obtain ⟨g₁, g₂, g₃⟩ := webLift_append (k := k) h (r := A ++ [a, b + 1] ++ B)
    (by simpa using w₂) (by simpa using w₄)
  obtain ⟨l₁, l₂, -⟩ := lift_one (k := k) hL' (by omega)
  obtain ⟨r₁, r₂, -⟩ := lift_one (k := k) hR (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, e₁, e₂, e₃, e₄, l₁, l₂, r₁,
    r₂, map_one, one_mul, mul_one] at f₁ f₂ f₃ g₁ g₂ g₃
  obtain ⟨-, -, -, rw₁⟩ := hL'.merge_travel (A := A) (a := a + b) (b := 1) (by omega)
  rw [(travel_one (k := k) (R := []) _ _ _).1, (spreadSlots_congr (k := k) A B (a + b) 1).1]
    at rw₁
  simp only [List.append_assoc, List.cons_append, List.nil_append] at rw₁
  rw [rw₁] at f₂ f₃
  -- the slots
  set S := spreadSlots A with hS
  have hs : labels (spreadWeight m (A ++ [a, b, 1] ++ B)) = S ++ a :: (List.replicate (2 * a - 1) 0
      ++ b :: 0 :: (List.replicate (2 * b - 2) 0 ++ 1 :: 0 :: spreadSlots B)) := by
    rw [h.labels_eq]
    simp [spreadSlots, S, show 2 * b - 1 = 2 * b - 2 + 1 by omega, List.replicate_succ]
  set T := travelWord m (S.length + (2 * a - 1) + 2) 1 (2 * b - 2) with hT
  set lam := spreadWeight m (A ++ [a, b, 1] ++ B) with hlam
  have hlamb : IsBounded n lam := h.isBounded
  clear_value lam
  have hlen : (spreadSlots (A ++ [a])).length = S.length + (2 * a - 1) + 1 := by
    rw [spreadSlots_append]
    simp [spreadSlots, S]
    omega
  have xl : mergeTravel m A (a + b) 1 = travelWord m S.length 1 (2 * a - 1 + 1) ++ T := by
    rw [mergeTravel, show 2 * (a + b) - 1 = 2 * a - 1 + 1 + (2 * b - 2) + 1 by omega,
      travelWord_add, hT, hS, show (spreadSlots A).length + (2 * a - 1 + 1) + 1 =
        (spreadSlots A).length + (2 * a - 1) + 2 by omega]
  have xr : mergeTravel m (A ++ [a]) b 1 = blockAt m (S.length + (2 * a - 1) + 1) 1 ++ T := by
    rw [mergeTravel, hlen, show 2 * b - 1 = 2 * b - 2 + 1 by omega, travelWord, hT]
  rw [xl] at f₁
  rw [xr] at g₁
  obtain ⟨md, mu⟩ := fromDiagram_farTravel (k := k) (b := b) (l := 2 * b - 2)
    (R := 0 :: spreadSlots B) hlamb hs (by omega) (by omega)
  obtain ⟨-, wT, lT, rT⟩ := travelWord_spec (n := n) (j := 2 * b - 2)
    (P := S ++ a :: (List.replicate (2 * a - 1) 0 ++ [b])) (A := 0) (b := 1)
    (R := 0 :: spreadSlots B) hlamb (by rw [hs]; simp) (by omega)
  rw [(travel_one (k := k) (R := []) _ _ _).1, mergeWord_eq_nil _ _ _ (Or.inl rfl)] at rT
  rw [show (S ++ a :: (List.replicate (2 * a - 1) 0 ++ [b])).length =
    S.length + (2 * a - 1) + 2 by simp; omega, ← hT] at wT lT rT
  have hd : labels (wordAct (act (glRoot m)) T lam) =
      S ++ a :: (List.replicate (2 * a - 1) 0 ++
        b :: 1 :: (List.replicate (2 * b - 1) 0 ++ 0 :: spreadSlots B)) := by
    rw [lT, show 2 * b - 2 + 1 = 2 * b - 1 by omega]
    simp
  obtain ⟨cd, cu⟩ := fromDiagram_seamTravel (k := k) wT.target hd hb hab
  obtain ⟨-, -, hlr, -, -⟩ := seamTravel_weights wT.target hd hab
  have t₁ := md.whisk (travelWord m S.length 1 (2 * a - 1 + 1)) [] hlamb
    (wordAct_append_comm _ _ _)
  have t₁' := mu.whisk (travelWord m S.length 1 (2 * a - 1 + 1)) [] hlamb
    (wordAct_append_comm _ _ _)
  have t₂ := cd.whisk [] T wT hlr
  have t₂' := cu.whisk [] T wT hlr.symm
  simp only [List.append_nil, List.nil_append, List.append_assoc, map_one, rungWord, rT, whisk_nil]
    at t₁ t₁' t₂ t₂'
  have key := t₁.mul t₂
  have key' := t₂'.mul t₁'
  rw [one_mul] at key
  rw [mul_one] at key'
  -- the retractions at the slots
  have hB : eraseZeros (List.replicate (2 * b - 1) 0 ++ 0 :: spreadSlots B) = eraseZeros B := by
    rw [eraseZeros_append, eraseZeros_cons_zero, eraseZeros_spreadSlots]
    simp [eraseZeros]
  have hB₁ : eraseZeros (1 :: (List.replicate (2 * b - 1) 0 ++ 0 :: spreadSlots B)) =
      eraseZeros (List.replicate (2 * b - 1) 0 ++ spreadSlots (1 :: B)) := by
    simp [spreadSlots_cons, eraseZeros, List.filter_append]
  have hB₂ : eraseZeros (List.replicate (2 * b - 1) 0 ++ 0 :: spreadSlots B) =
      eraseZeros (List.replicate (2 * (b + 1) - 1) 0 ++ spreadSlots B) := by
    simp [eraseZeros, List.filter_append]
  obtain ⟨c₁, c₂⟩ := mergeSeam_congr (k := k) a b 1 (eraseZeros_spreadSlots A) hB
  have hw := (spreadSlots_congr (k := k) A B (a + b) 1).1
  have hw' : mergeWord (S ++ [a]) b 1 = mergeWord (A ++ [a]) b 1 := by
    simp [mergeWord, S, eraseZeros_append, eraseZeros_spreadSlots]
  rw [← hS] at hw c₁ c₂
  simp only [hw, hw', c₁, c₂, (travelMerge_congr (k := k) hB₁ _ _ _ _).1,
    (travelMerge_congr (k := k) hB₁ _ _ _ _).2, (travelMerge_congr (k := k) hB₂ _ _ _ _).1,
    (travelMerge_congr (k := k) hB₂ _ _ _ _).2] at key key'
  rw [Translatable, Translatable, mergeLeft, mergeRight, ← hlam]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at f₁ f₂ f₃ g₁ g₂ g₃ key key' ⊢
  rw [f₁, f₂, f₃, g₁, g₂, g₃]
  simp only [mergeTravel, mergeIncl, mergeProj, ← hS] at key key' ⊢
  exact ⟨key, key'⟩

end FoamCat
