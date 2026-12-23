/-
Exchanges of two thin merges are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.AdjunctionPieces
import Canon.Lemmas.FoamCategories.BulletClosed.ThinCrossings

/-!
# Exchanges of thin merges

Two strands of label `1` that travel far from each other pass each other: of their crossings only
that of the two last rungs is not the identity, and it is the exchange of the merges.

* `FoamCat.swap_congr`: exchanges only see the labels that are not `0`.
* `FoamCat.fromDiagram_farTravels`: the travelling strands.
* `FoamCat.translatable_swap_thin`: the exchanges of two thin merges are translatable.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- Exchanges only see the labels that are not `0`. -/
theorem swap_congr {L L' M M' R R' : List ℕ} (u v : Vertex) (hL : eraseZeros L = eraseZeros L')
    (hM : eraseZeros M = eraseZeros M') (hR : eraseZeros R = eraseZeros R') :
    swapDown k L u M v R = swapDown k L' u M' v R' ∧
      swapUp k L u M v R = swapUp k L' u M' v R' := by
  simp only [swapDown, swapUp, hM, pieceCell_congr _ hL hR, and_self]

/-- The crossing of the last rungs of two distant strands is the exchange of their merges. -/
theorem fromDiagram_farRungs {P M R : List ℕ} {A C : ℕ} {lam : Fin m → ℤ} (h : IsBounded n lam)
    (hd : labels lam = P ++ A :: 1 :: (M ++ C :: 1 :: R)) (hA : A + 1 ≤ n) (hC : C + 1 ≤ n) :
    FromDiagram k n lam (blockAt m P.length 1 ++ blockAt m (P.length + 2 + M.length) 1)
        (blockAt m (P.length + 2 + M.length) 1 ++ blockAt m P.length 1)
        (swapDown k P (.merge A 1) M (.merge C 1) R) ∧
      FromDiagram k n lam (blockAt m (P.length + 2 + M.length) 1 ++ blockAt m P.length 1)
        (blockAt m P.length 1 ++ blockAt m (P.length + 2 + M.length) 1)
        (swapUp k P (.merge A 1) M (.merge C 1) R) := by
  have hlt : P.length + 2 + M.length < m - 1 := by
    have e := congrArg List.length hd
    simp [labels] at e
    omega
  set i : Fin (m - 1) := ⟨P.length, by omega⟩
  set q : Fin (m - 1) := ⟨P.length + 2 + M.length, hlt⟩
  have hd' : labels lam = P ++ A :: (0 + 1) :: (M ++ C :: (0 + 1) :: R) := by simpa using hd
  obtain ⟨-, bu, lu, -⟩ := rungWord_replicate_of_cut (i := i) (L := P) rfl (r := 1) (f := 0)
    (A := A) (R := M ++ C :: 1 :: R) h (by simpa using hd) hA
  obtain ⟨-, bv, lv, -⟩ := rungWord_replicate_of_cut (i := q) (L := P ++ A :: 1 :: M)
    (by simp [q]; omega) (r := 1) (f := 0) (A := C) (R := R) h (by rw [hd]; simp) hC
  simp only [List.replicate_one, wordAct_cons, wordAct_nil] at bu bv lu lv
  have ciq : WordBounded n [((1 : ℤˣ), i), (1, q)] lam :=
    ⟨⟨h, bv⟩, (rungWord_replicate_of_cut (i := i) (L := P) rfl (r := 1) (f := 0) (A := A)
      (R := M ++ (C + 1) :: 0 :: R) bv (by rw [lv]; simp) hA).2.1⟩
  have cqi : WordBounded n [((1 : ℤˣ), q), (1, i)] lam :=
    ⟨⟨h, bu⟩, (rungWord_replicate_of_cut (i := q) (L := P ++ (A + 1) :: 0 :: M)
      (by simp [q]; omega) (r := 1) (f := 0) (A := C) (R := R) bu (by rw [lu]; simp) hC).2.1⟩
  have e₁ : crossFarFoam k P A 0 C 0 R M = swapDown k P (.merge A 1) M (.merge C 1) R := by
    simp [crossFarFoam, placed, swapDown, pieceCell, FoamPiece.labels, Vertex.labels,
      splitWord_eq_nil, eraseZeros_cons_zero]
  have e₂ : crossFarInvFoam k P A 0 C 0 R M = swapUp k P (.merge A 1) M (.merge C 1) R := by
    simp [crossFarInvFoam, placed, swapUp, pieceCell, FoamPiece.labels, Vertex.labels,
      splitWord_eq_nil, eraseZeros_cons_zero]
  have d₁ := fromDiagram_cross (k := k) ciq cqi
  have d₂ := fromDiagram_cross (k := k) cqi ciq
  rw [crossFoam_far_of_cut k (i := i) rfl (by simp [q]; omega) hd', e₁] at d₁
  rw [crossFoam_farInv_of_cut k (i := i) rfl (by simp [q]; omega) hd', e₂] at d₂
  rw [blockAt, blockAt, dif_pos (show P.length < m - 1 by omega), dif_pos hlt]
  exact ⟨d₁, d₂⟩

/-- The last rung of a thin strand passes a strand further to the right. -/
theorem fromDiagram_farTravels_zero {P R : List ℕ} {A : ℕ} : ∀ {l : ℕ} {M : List ℕ} {C : ℕ}
    {lam : Fin m → ℤ}, IsBounded n lam →
    labels lam = P ++ A :: 1 :: (M ++ C :: (List.replicate l 0 ++ 1 :: R)) → A + 1 ≤ n →
    C + 1 ≤ n →
    FromDiagram k n lam (blockAt m P.length 1 ++ travelWord m (P.length + 2 + M.length) 1 l)
        (travelWord m (P.length + 2 + M.length) 1 l ++ blockAt m P.length 1)
        (swapDown k P (.merge A 1) M (.merge C 1) R) ∧
      FromDiagram k n lam (travelWord m (P.length + 2 + M.length) 1 l ++ blockAt m P.length 1)
        (blockAt m P.length 1 ++ travelWord m (P.length + 2 + M.length) 1 l)
        (swapUp k P (.merge A 1) M (.merge C 1) R)
  | 0, M, C, lam, h, hd, hA, hC => fromDiagram_farRungs h (by simpa using hd) hA hC
  | l + 1, M, C, lam, h, hd, hA, hC => by
    obtain ⟨ihd, ihu⟩ := fromDiagram_farTravels_zero (P := P) (R := R) (l := l)
      (M := M ++ [C]) (C := 0) h (by rw [hd]; simp [List.replicate_succ]) hA (by omega)
    obtain ⟨z₁, z₂⟩ := swap_eq_one (k := k) P (.merge A 1) (M ++ [C]) (.merge 0 1) R
      (by simp [Vertex.labels])
    rw [z₁] at ihd
    rw [z₂] at ihu
    obtain ⟨-, wt, lt, rt⟩ := travelWord_spec (n := n) (j := l)
      (P := P ++ A :: 1 :: (M ++ [C])) (A := 0) (b := 1) (R := R) h
      (by rw [hd]; simp [List.replicate_succ]) (by omega)
    rw [(travel_one (k := k) (R := R) _ _ _).1, mergeWord_eq_nil _ _ _ (Or.inl rfl)] at rt
    obtain ⟨fd, fu⟩ := fromDiagram_farRungs (k := k) (P := P) (M := M)
      (R := List.replicate (l + 1) 0 ++ R) wt.target (by rw [lt]; simp) hA hC
    obtain ⟨c₁, c₂⟩ := swap_congr (k := k) (L := P) (L' := P) (M := M) (M' := M)
      (R := List.replicate (l + 1) 0 ++ R) (R' := R) (.merge A 1) (.merge C 1) rfl rfl
      (by simp [eraseZeros])
    rw [c₁] at fd
    rw [c₂] at fu
    rw [show (P ++ A :: 1 :: (M ++ [C])).length = P.length + 2 + M.length + 1 by simp; omega]
      at wt rt fd fu
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at ihd ihu
    rw [travelWord]
    set q := blockAt m (P.length + 2 + M.length) 1
    set i := blockAt m P.length 1
    set t := travelWord m (P.length + 2 + M.length + 1) 1 l
    have u₁ := fd.whisk [] t wt (wordAct_append_comm _ _ _)
    have u₂ := fu.whisk [] t wt (wordAct_append_comm _ _ _)
    have w₁ := ihd.whisk q [] h (wordAct_append_comm _ _ _)
    have w₂ := ihu.whisk q [] h (wordAct_append_comm _ _ _)
    simp only [List.nil_append, List.append_nil, List.append_assoc, rungWord, rt, whisk_nil,
      map_one] at u₁ u₂ w₁ w₂ ⊢
    exact ⟨by simpa using u₁.mul w₁, by simpa using w₂.mul u₂⟩

/-- **Two distant thin strands pass each other** by the exchange of their merges. -/
theorem fromDiagram_farTravels {R : List ℕ} {l C : ℕ} : ∀ {j : ℕ} {P M : List ℕ} {A : ℕ}
    {lam : Fin m → ℤ}, IsBounded n lam →
    labels lam = P ++ A :: (List.replicate j 0 ++ 1 :: (M ++ C :: (List.replicate l 0 ++ 1 :: R))) →
    A + 1 ≤ n → C + 1 ≤ n →
    FromDiagram k n lam
        (travelWord m P.length 1 j ++ travelWord m (P.length + j + 2 + M.length) 1 l)
        (travelWord m (P.length + j + 2 + M.length) 1 l ++ travelWord m P.length 1 j)
        (swapDown k P (.merge A 1) M (.merge C 1) R) ∧
      FromDiagram k n lam
        (travelWord m (P.length + j + 2 + M.length) 1 l ++ travelWord m P.length 1 j)
        (travelWord m P.length 1 j ++ travelWord m (P.length + j + 2 + M.length) 1 l)
        (swapUp k P (.merge A 1) M (.merge C 1) R)
  | 0, P, M, A, lam, h, hd, hA, hC => by
    simpa [travelWord] using fromDiagram_farTravels_zero (k := k) h (by simpa using hd) hA hC
  | j + 1, P, M, A, lam, h, hd, hA, hC => by
    have hd' : labels lam = P ++ [A] ++ 0 :: (List.replicate j 0 ++
        1 :: (M ++ C :: (List.replicate l 0 ++ 1 :: R))) := by
      rw [hd]; simp [List.replicate_succ]
    obtain ⟨ihd, ihu⟩ := fromDiagram_farTravels (j := j) (P := P ++ [A]) (A := 0) h hd' (by omega)
      hC
    obtain ⟨z₁, z₂⟩ := swap_eq_one (k := k) (P ++ [A]) (.merge 0 1) M (.merge C 1) R
      (by simp [Vertex.labels])
    rw [z₁] at ihd
    rw [z₂] at ihu
    obtain ⟨-, wt, lt, rt⟩ := travelWord_spec (n := n) (j := j) (P := P ++ [A]) (A := 0) (b := 1)
      (R := M ++ C :: (List.replicate l 0 ++ 1 :: R)) h hd' (by omega)
    rw [(travel_one (k := k) (R := R) _ _ _).1, mergeWord_eq_nil _ _ _ (Or.inl rfl)] at rt
    obtain ⟨fd, fu⟩ := fromDiagram_farTravels_zero (k := k) (P := P) (l := l) (R := R)
      (M := List.replicate (j + 1) 0 ++ M) (C := C) wt.target (by rw [lt]; simp) hA hC
    obtain ⟨c₁, c₂⟩ := swap_congr (k := k) (L := P) (L' := P)
      (M := List.replicate (j + 1) 0 ++ M) (M' := M) (R := R) (R' := R) (.merge A 1) (.merge C 1)
      rfl (by simp [eraseZeros]) rfl
    rw [c₁] at fd
    rw [c₂] at fu
    simp only [List.length_append, List.length_singleton, List.length_replicate,
      show P.length + 2 + (j + 1 + M.length) = P.length + (j + 1) + 2 + M.length by omega,
      show P.length + 1 + j + 2 + M.length = P.length + (j + 1) + 2 + M.length by omega]
      at ihd ihu wt rt fd fu
    rw [travelWord]
    set i := blockAt m P.length 1
    set q := travelWord m (P.length + (j + 1) + 2 + M.length) 1 l
    set t := travelWord m (P.length + 1) 1 j
    have u₁ := ihd.whisk i [] h (wordAct_append_comm _ _ _)
    have u₂ := ihu.whisk i [] h (wordAct_append_comm _ _ _)
    have w₁ := fd.whisk [] t wt (wordAct_append_comm _ _ _)
    have w₂ := fu.whisk [] t wt (wordAct_append_comm _ _ _)
    simp only [List.nil_append, List.append_nil, List.append_assoc, rungWord, rt, whisk_nil,
      map_one] at u₁ u₂ w₁ w₂ ⊢
    exact ⟨by simpa using u₁.mul w₁, by simpa using w₂.mul u₂⟩

/-- **The exchanges of two thin merges** are translatable. -/
theorem translatable_swap_thin {A B C : List ℕ} {a c : ℕ}
    (h : FitLabels n m (A ++ [a, 1] ++ C ++ [c, 1] ++ B)) (ha : a + 1 ≤ n) (hc : c + 1 ≤ n) :
    Translatable k n m (A ++ [a, 1] ++ C ++ [c, 1] ++ B)
        (mergeWord A a 1 ++ mergeWord (A ++ [a, 1] ++ C) c 1)
        (mergeWord (A ++ [a + 1] ++ C) c 1 ++ mergeWord A a 1)
        (swapDown k A (.merge a 1) C (.merge c 1) B) ∧
      Translatable k n m (A ++ [a, 1] ++ C ++ [c, 1] ++ B)
        (mergeWord (A ++ [a + 1] ++ C) c 1 ++ mergeWord A a 1)
        (mergeWord A a 1 ++ mergeWord (A ++ [a, 1] ++ C) c 1)
        (swapUp k A (.merge a 1) C (.merge c 1) B) := by
  have hu : FitLabels n m (A ++ [a, 1] ++ (C ++ [c, 1] ++ B)) := by simpa using h
  have hu' : FitLabels n m (A ++ [a, 1] ++ (C ++ [c + 1] ++ B)) := by simpa using h.merge hc
  have hv' : FitLabels n m (A ++ [a + 1] ++ C ++ [c, 1] ++ B) := by simpa using hu.merge ha
  obtain ⟨e₁, -⟩ := webLift_vertex (k := k) hu
  obtain ⟨e₂, -⟩ := webLift_vertex (k := k) h
  obtain ⟨e₃, -⟩ := webLift_vertex (k := k) hu'
  obtain ⟨e₄, -⟩ := webLift_vertex (k := k) hv'
  obtain ⟨w₁, -⟩ := wordAct_vertex hu ha
  obtain ⟨w₂, -⟩ := wordAct_vertex h hc
  obtain ⟨w₃, -⟩ := wordAct_vertex hu' ha
  obtain ⟨w₄, -⟩ := wordAct_vertex hv' hc
  obtain ⟨p₁, q₁, -⟩ := lift_one (k := k) hu ha
  obtain ⟨p₂, q₂, -⟩ := lift_one (k := k) h hc
  obtain ⟨p₃, q₃, -⟩ := lift_one (k := k) hu' ha
  obtain ⟨p₄, q₄, -⟩ := lift_one (k := k) hv' hc
  simp only [List.append_assoc, List.cons_append, List.nil_append]
    at e₁ e₂ e₃ e₄ w₁ w₂ w₃ w₄ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
  obtain ⟨f₁, f₂, f₃⟩ := webLift_append (k := k) h (by simpa using w₂) (by simpa using w₃)
  obtain ⟨g₁, g₂, g₃⟩ := webLift_append (k := k) h (by simpa using w₁) (by simpa using w₄)
  simp only [List.append_assoc, List.cons_append, List.nil_append, e₁, e₂, e₃, e₄, p₁, q₁, p₂, q₂,
    p₃, q₃, p₄, q₄, map_one, mul_one] at f₁ f₂ f₃ g₁ g₂ g₃
  set S := spreadSlots A with hS
  have l₁ : (spreadSlots (A ++ [a, 1] ++ C)).length =
      S.length + (2 * a - 1) + 2 + ((0 : ℕ) :: spreadSlots C).length := by
    have := (h.1 a (by simp)).1
    rw [spreadSlots_append, spreadSlots_append, List.length_append, List.length_append, ← hS]
    simp [spreadSlots_cons, show spreadSlots [] = [] from rfl]
    omega
  have l₂ : (spreadSlots (A ++ [a + 1] ++ C)).length =
      S.length + (2 * a - 1) + 2 + ((0 : ℕ) :: spreadSlots C).length := by
    have := (h.1 a (by simp)).1
    rw [spreadSlots_append, spreadSlots_append, List.length_append, List.length_append, ← hS]
    simp [spreadSlots_cons, show spreadSlots [] = [] from rfl]
    omega
  have hs : labels (spreadWeight m (A ++ [a, 1] ++ C ++ [c, 1] ++ B)) = S ++ a ::
      (List.replicate (2 * a - 1) 0 ++ 1 :: ((0 :: spreadSlots C) ++
        c :: (List.replicate (2 * c - 1) 0 ++ 1 :: 0 :: spreadSlots B))) := by
    rw [h.labels_eq]
    simp [spreadSlots, S]
  obtain ⟨kd, ku⟩ := fromDiagram_farTravels (k := k) h.isBounded hs ha hc
  obtain ⟨c₁, c₂⟩ := swap_congr (k := k) (L := S) (L' := A) (M := 0 :: spreadSlots C) (M' := C)
    (R := 0 :: spreadSlots B) (R' := B) (.merge a 1) (.merge c 1) (eraseZeros_spreadSlots A)
    (by rw [eraseZeros_cons_zero, eraseZeros_spreadSlots])
    (by rw [eraseZeros_cons_zero, eraseZeros_spreadSlots])
  rw [c₁] at kd
  rw [c₂] at ku
  simp only [List.append_assoc, List.cons_append, List.nil_append] at l₁ l₂ kd ku ⊢
  rw [Translatable, Translatable, f₁, f₂, f₃, g₁, g₂, g₃]
  simp only [mergeTravel, l₁, l₂, ← hS, one_mul, mul_one]
  exact ⟨kd, ku⟩

end FoamCat
