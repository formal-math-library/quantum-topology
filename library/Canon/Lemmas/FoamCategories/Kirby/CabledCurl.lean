import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves

/-!
# Cabled curls

A bundle with a curl to its right is the bundle with the curl to its left.  Both curls of two
bundles side by side are the two crossings of the bundles around the curls of each, by the third
move and naturality; so the claim follows by induction from the one for a single strand.

## Main results

* `FoamCat.IsotopyMove.curlRight_curlLeft`: **cabled curls pass to the other side.**
* `FoamCat.isotopyMove_cabledWord_tangleStep`: **framed isotopy of cabled diagrams.**
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable (o : Bool)

/-- A bundle with a curl to its right. -/
def curlRight (n : ℕ) : List PlanarPiece :=
  (nestedCups n).map (PlanarPiece.move n) ++
    (grid o n n ++ (nestedCaps n).map (PlanarPiece.move n))

/-- A bundle with a curl to its left. -/
def curlLeft (n : ℕ) : List PlanarPiece :=
  nestedCups n ++ ((grid o n n).map (PlanarPiece.move n) ++ nestedCaps n)

/-- Nested cups in two parts, the outer ones first. -/
theorem nestedCups_add : ∀ A B : ℕ,
    nestedCups (A + B) = nestedCups A ++ (nestedCups B).map (PlanarPiece.move A)
  | 0, B => by simp [nestedCups]
  | A + 1, B => by
    rw [Nat.add_right_comm, nestedCups, nestedCups_add A B, nestedCups]
    simp [List.map_map, Function.comp_def, Nat.add_comm 1]

/-- Nested caps in two parts, the inner ones first. -/
theorem nestedCaps_add : ∀ A B : ℕ,
    nestedCaps (A + B) = (nestedCaps B).map (PlanarPiece.move A) ++ nestedCaps A
  | 0, B => by simp [nestedCaps]
  | A + 1, B => by
    rw [Nat.add_right_comm, nestedCaps, nestedCaps_add A B, nestedCaps]
    simp [List.map_map, Function.comp_def, Nat.add_comm 1]

/-- A word moved and padded still fits. -/
theorem fits_placed {N N' c m m' y : ℕ} {w : List PlanarPiece}
    (h : Fits m w ∧ wordAfter m w = m') (hN : N = c + m + y) (hN' : N' = c + m' + y) :
    Fits N (w.map (PlanarPiece.move c)) ∧ wordAfter N (w.map (PlanarPiece.move c)) = N' := by
  obtain ⟨h, rfl⟩ := h
  subst hN hN'
  exact ⟨(h.move c).pad y, by rw [(h.move c).wordAfter_pad, h.wordAfter_move]⟩

/-- A padded word still fits. -/
theorem fits_padded {N N' m m' y : ℕ} {w : List PlanarPiece}
    (h : Fits m w ∧ wordAfter m w = m') (hN : N = m + y) (hN' : N' = m' + y) :
    Fits N w ∧ wordAfter N w = N' := by
  obtain ⟨h, rfl⟩ := h
  subst hN hN'
  exact ⟨h.pad y, h.wordAfter_pad y⟩

/-- One fitting word after another. -/
theorem fits_comp {a b c : ℕ} {u v : List PlanarPiece} (hu : Fits a u ∧ wordAfter a u = b)
    (hv : Fits b v ∧ wordAfter b v = c) : Fits a (u ++ v) ∧ wordAfter a (u ++ v) = c := by
  obtain ⟨hu, rfl⟩ := hu
  exact ⟨fits_append.2 ⟨hu, hv.1⟩, (wordAfter_append _ _ _).trans hv.2⟩

/-- A cabled curl fits. -/
theorem fits_curlRight (n : ℕ) : Fits n (curlRight o n) ∧ wordAfter n (curlRight o n) = n :=
  fits_comp (fits_placed (fits_nestedCups n) (y := 0) rfl rfl)
    (fits_comp (fits_padded (y := n) (N' := n + 2 * n + 0) (fits_grid o n n) (by omega) (by omega))
    (fits_placed (fits_nestedCaps n) (y := 0) rfl rfl))

/-- A cabled curl fits. -/
theorem fits_curlLeft (n : ℕ) : Fits n (curlLeft o n) ∧ wordAfter n (curlLeft o n) = n :=
  fits_comp (fits_padded (fits_nestedCups n) (y := n) (N' := 2 * n + n) (by omega) (by omega))
    (fits_comp (fits_placed (fits_grid o n n) (N' := 2 * n + n) (c := n) (y := 0) (by omega)
      (by omega))
    (fits_padded (y := n) (fits_nestedCaps n) (by omega) (by omega)))

namespace IsotopyMove

/-- A move applied between other words. -/
theorem between {n N m c y : ℕ} {u w w' : List PlanarPiece} (v : List PlanarPiece)
    (hu : Fits n u ∧ wordAfter n u = N) (h : IsotopyMove m w w') (hN : N = c + m + y) :
    IsotopyMove n (u ++ (w.map (PlanarPiece.move c) ++ v))
      (u ++ (w'.map (PlanarPiece.move c) ++ v)) := by
  subst hN
  exact context v hu.1 hu.2 ((h.move c).pad y)

/-- Two words on strands apart pass each other. -/
theorem far {N c x y m m₁ m' : ℕ} {w v : List PlanarPiece} (hw : Fits m w ∧ wordAfter m w = m₁)
    (hv : Fits m' v) (hN : N = c + (m + x) + m' + y) :
    IsotopyMove N (w.map (PlanarPiece.move c) ++ v.map (PlanarPiece.move (c + (m₁ + x))))
      (v.map (PlanarPiece.move (c + (m + x))) ++ w.map (PlanarPiece.move c)) := by
  obtain ⟨hw, rfl⟩ := hw
  subst hN
  have h := ((of_wordMove (WordMove.interchange (hw.pad x) hv)).move c).pad y
  rw [hw.wordAfter_pad] at h
  simpa [List.map_map, Function.comp_def, Nat.add_assoc] using h

/-- A word on one bundle passes a bundle that crosses it. -/
theorem grid_word_left {P Q : ℕ} {θ : List PlanarPiece} (hθ : Fits P θ ∧ wordAfter P θ = P) :
    IsotopyMove (P + Q) (grid o P Q ++ θ.map (PlanarPiece.move Q)) (θ ++ grid o P Q) := by
  obtain ⟨g, g'⟩ := fits_grid o P Q
  obtain ⟨f, f'⟩ := hθ
  have back : IsotopyMove (Q + P) [] (grid (!o) Q P ++ grid o P Q) := by
    have h := (grid_grid (!o) P Q).symm
    rwa [Bool.not_not] at h
  have hfits : Fits (P + Q) (grid o P Q ++ θ.map (PlanarPiece.move Q)) ∧
      wordAfter (P + Q) (grid o P Q ++ θ.map (PlanarPiece.move Q)) = Q + P :=
    fits_comp ⟨g, g'⟩ (fits_placed ⟨f, f'⟩ (y := 0) (Nat.add_comm P Q) rfl)
  have h₁ := append_left hfits.1 (hfits.2 ▸ back)
  have h₂ : IsotopyMove (P + Q)
      (grid o P Q ++ (θ.map (PlanarPiece.move Q) ++ (grid (!o) Q P ++ grid o P Q)))
      (grid o P Q ++ (grid (!o) Q P ++ (θ ++ grid o P Q))) := by
    refine append_left g ?_
    rw [g', Nat.add_comm P Q]
    have := (grid_word (!o) f Q).symm
    rw [f'] at this
    simpa using this.append (grid o P Q)
  have h₃ := (grid_grid o Q P).append (θ ++ grid o P Q)
  simp only [List.append_assoc, List.append_nil] at h₁ h₃
  exact h₁.trans (h₂.trans h₃)

/-- **The right curl of two bundles**, the left one outside. -/
theorem curlRight_add (A B : ℕ) :
    IsotopyMove (A + B) (curlRight o (A + B))
      (grid o A B ++ ((curlRight o A).map (PlanarPiece.move B) ++
        (grid o B A ++ (curlRight o B).map (PlanarPiece.move A)))) := by
  have gAB := fits_grid o A B
  have gBA := fits_grid o B A
  have fcA := fits_nestedCups A
  have fcB := fits_nestedCups B
  have fkA := fits_nestedCaps A
  have fkB := fits_nestedCaps B
  have pA : Fits (A + B) ((nestedCups A).map (PlanarPiece.move (A + B))) ∧
      wordAfter (A + B) ((nestedCups A).map (PlanarPiece.move (A + B))) = A + B + 2 * A :=
    fits_placed fcA (y := 0) rfl rfl
  -- the cap of the inner bundle first
  have s₁ := between (n := A + B) (c := 0) (y := 0)
    ((nestedCaps A).map (PlanarPiece.move (A + B)))
    (fits_comp pA (fits_comp (fits_placed fcB (c := A + B + A) (y := A)
        (N' := A + B + 2 * A + 2 * B) (by omega) (by omega))
      (fits_placed (fits_grid o B (A + B)) (c := A) (y := B + A)
        (N' := A + B + 2 * A + 2 * B) (by omega) (by omega))))
    (far (N := A + B + 2 * A + 2 * B) (c := 0) (x := 0) (y := A) (fits_grid o A (A + B)) fkB.1
      (by omega)) (by omega)
  -- the crossing of the inner bundle in two parts
  have s₂ := between (n := A + B) (c := A) (y := B + A)
    ((nestedCaps B).map (PlanarPiece.move (A + (A + B))) ++ (grid o A (A + B) ++
      (nestedCaps A).map (PlanarPiece.move (A + B))))
    (fits_comp pA (fits_placed fcB (c := A + B + A) (y := A) (N' := A + B + 2 * A + 2 * B)
      (by omega) (by omega)))
    (grid_add_right o A B B) (by omega)
  -- the inner cup after the crossing of the inner bundle with the outer one
  have s₃ := between (n := A + B) (c := 0) (y := 0)
    ((grid o B B).map (PlanarPiece.move (A + A)) ++
      ((nestedCaps B).map (PlanarPiece.move (A + (A + B))) ++ (grid o A (A + B) ++
        (nestedCaps A).map (PlanarPiece.move (A + B)))))
    pA (far (N := A + B + 2 * A) (c := A) (x := 0) (y := A) gBA fcB.1 (by omega)).symm (by omega)
  -- the inner curl passes the outer bundle and its cap
  have pAB : Fits (A + B) ((nestedCups A).map (PlanarPiece.move (A + B)) ++
      (grid o B A).map (PlanarPiece.move A)) ∧
      wordAfter (A + B) ((nestedCups A).map (PlanarPiece.move (A + B)) ++
        (grid o B A).map (PlanarPiece.move A)) = A + B + 2 * A :=
    fits_comp pA (fits_placed gBA (c := A) (y := A) (by omega) (by omega))
  have hθ := fits_curlRight o B
  have s₄ := between (n := A + B) (c := 0) (y := A)
    ((nestedCaps A).map (PlanarPiece.move (A + B))) pAB
    (by
      have := (grid_word o (hθ.1.move A) A).symm
      rw [hθ.1.wordAfter_move, hθ.2] at this
      exact this) (by omega)
  have s₅ := between (n := A + B) (c := 0) (y := 0) []
    (fits_comp pAB (fits_placed (fits_grid o A (A + B)) (c := 0) (y := A)
      (N' := A + B + 2 * A) (by omega) (by omega)))
    (far (N := A + B + 2 * A) (c := A) (x := 0) (y := 0) hθ fkA.1 (by omega)) (by omega)
  -- the third move
  have s₆ := between (n := A + B) (c := 0) (y := A)
    ((nestedCaps A).map (PlanarPiece.move (A + B)) ++ (curlRight o B).map (PlanarPiece.move A))
    pA
    ((append_left (n := A + (A + B)) (u := (grid o B A).map (PlanarPiece.move A))
      (fits_placed gBA (c := A) (y := 0) (N' := A + (A + B)) (by omega) (by omega)).1
      (by
        rw [(fits_placed gBA (c := A) (y := 0) (N := A + (A + B)) (N' := A + (A + B)) (by omega)
          (by omega)).2]
        exact grid_add_right o A B A)).trans (by
          rw [show A + (A + B) = A + B + A by omega]
          exact (grid_r3 o o A B A).symm)) (by omega)
  have s₇ := between (n := A + B) (N := A + B) (c := 0) (y := 0)
    ((grid o A A).map (PlanarPiece.move B) ++ (grid o B A ++
      ((nestedCaps A).map (PlanarPiece.move (A + B)) ++ (curlRight o B).map (PlanarPiece.move A))))
    (u := []) ⟨trivial, rfl⟩
    (far (N := A + B) (c := 0) (x := 0) (y := 0) gAB fcA.1 (by omega)).symm (by omega)
  have s₈ := between (n := A + B) (c := 0) (y := 0) ((curlRight o B).map (PlanarPiece.move A))
    (fits_comp gAB (fits_comp pA (fits_placed (fits_grid o A A) (c := B) (y := A)
      (N' := A + B + 2 * A) (by omega) (by omega))))
    (far (N := A + B + 2 * A) (c := 0) (x := 0) (y := 0) gBA fkA.1 (by omega)) (by omega)
  simp only [curlRight, nestedCups_add, nestedCaps_add, grid_add, List.map_append, List.map_map,
    Function.comp_def, move_move, map_move_zero, Nat.zero_add, Nat.add_zero, List.append_assoc,
    List.nil_append, List.append_nil, Nat.add_comm B A, Nat.add_assoc] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ ⊢
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₇.trans s₈))))))

/-- **The left curl of two bundles**, the right one outside. -/
theorem curlLeft_add (A B : ℕ) :
    IsotopyMove (A + B) (curlLeft o (A + B))
      (grid o A B ++ (curlLeft o B ++ (grid o B A ++ curlLeft o A))) := by
  have gAB := fits_grid o A B
  have gBA := fits_grid o B A
  have fcA := fits_nestedCups A
  have fcB := fits_nestedCups B
  have fkA := fits_nestedCaps A
  have fkB := fits_nestedCaps B
  have pB : Fits (A + B) (nestedCups B) ∧ wordAfter (A + B) (nestedCups B) = B + (B + (A + B)) :=
    fits_padded fcB (y := A + B) (by omega) (by omega)
  have pBA : Fits (A + B) (nestedCups B ++ (nestedCups A).map (PlanarPiece.move B)) ∧
      wordAfter (A + B) (nestedCups B ++ (nestedCups A).map (PlanarPiece.move B)) =
        3 * A + 3 * B :=
    fits_comp pB (fits_placed fcA (c := B) (y := B + (A + B)) (by omega) (by omega))
  have p₁ : Fits (A + B) (nestedCups B ++ (nestedCups A).map (PlanarPiece.move B) ++
      (grid o B A).map (PlanarPiece.move (B + (A + A)))) ∧
      wordAfter (A + B) (nestedCups B ++ (nestedCups A).map (PlanarPiece.move B) ++
        (grid o B A).map (PlanarPiece.move (B + (A + A)))) = 3 * A + 3 * B :=
    fits_comp pBA (fits_placed gBA (c := B + (A + A)) (y := B) (by omega) (by omega))
  -- both crossings in two parts
  have s₀ := between (n := A + B) (c := A + B + A) (y := 0)
    ((grid o A (A + B)).map (PlanarPiece.move (A + B)) ++
      ((nestedCaps A).map (PlanarPiece.move B) ++ nestedCaps B))
    pBA (grid_add_right o A B B) (by omega)
  have s₀' := between (n := A + B) (c := A + B) (y := B)
    ((nestedCaps A).map (PlanarPiece.move B) ++ nestedCaps B)
    (fits_comp p₁ (fits_placed (fits_grid o B B) (c := B + (A + (A + A))) (y := 0)
      (N' := 3 * A + 3 * B) (by omega) (by omega)))
    (grid_add_right o A B A) (by omega)
  -- the cap of the inner bundle and the crossing of the outer one
  have s₁ := between (n := A + B) (c := 0) (y := 0) (nestedCaps B)
    (fits_comp p₁ (fits_comp (fits_placed (fits_grid o B B) (c := B + (A + (A + A))) (y := 0)
      (N' := 3 * A + 3 * B) (by omega) (by omega))
      (fits_placed (fits_grid o A A) (c := A + B) (y := 2 * B) (N' := 3 * A + 3 * B) (by omega)
        (by omega))))
    (far (N := 3 * A + 3 * B) (c := B) (x := 0) (y := B) fkA gAB.1 (by omega)).symm (by omega)
  have s₂ := between (n := A + B) (c := 0) (y := 0)
    ((nestedCaps A).map (PlanarPiece.move B) ++ ((grid o A B).map (PlanarPiece.move B) ++
      nestedCaps B))
    p₁ (far (N := 3 * A + 3 * B) (c := A + B) (x := 0) (y := 0) (fits_grid o A A)
      (fits_grid o B B).1 (by omega)).symm (by omega)
  have s₃ := between (n := A + B) (c := 0) (y := 0)
    ((grid o A B).map (PlanarPiece.move B) ++ nestedCaps B)
    (fits_comp p₁ (fits_placed (fits_grid o A A) (c := A + B) (y := 2 * B) (N' := 3 * A + 3 * B)
      (by omega) (by omega)))
    (far (N := 3 * A + 3 * B) (c := B) (x := A) (y := 0) fkA (fits_grid o B B).1 (by omega)).symm
      (by omega)
  have s₄ := between (n := A + B) (c := 0) (y := 0)
    ((grid o A A).map (PlanarPiece.move (A + B)) ++ ((nestedCaps A).map (PlanarPiece.move B) ++
      ((grid o B B).map (PlanarPiece.move (A + B)) ++
        ((grid o A B).map (PlanarPiece.move B) ++ nestedCaps B))))
    pB (far (N := B + (B + (A + B))) (c := B) (x := 0) (y := B) fcA gBA.1 (by omega)) (by omega)
  -- the inner curl leaves
  have hθ := fits_curlLeft o A
  have pG : Fits (A + B) (nestedCups B ++ (grid o B A).map (PlanarPiece.move B)) ∧
      wordAfter (A + B) (nestedCups B ++ (grid o B A).map (PlanarPiece.move B)) =
        B + (B + (A + B)) :=
    fits_comp pB (fits_placed gBA (c := B) (y := B) (by omega) (by omega))
  have s₅ := between (n := A + B) (c := 0) (y := 0)
    ((grid o A B).map (PlanarPiece.move B) ++ nestedCaps B) pG
    (far (N := B + (B + (A + B))) (c := B) (x := 0) (y := 0) hθ (fits_grid o B B).1 (by omega))
    (by omega)
  have s₆ := between (n := A + B) (c := B) (y := B) (nestedCaps B)
    (fits_comp pG (fits_placed (fits_grid o B B) (c := A + B) (y := 0)
      (N' := B + (B + (A + B))) (by omega) (by omega)))
    (grid_word_left o (Q := B) hθ).symm (by omega)
  have s₇ := between (n := A + B) (c := 0) (y := 0) []
    (fits_comp (fits_comp pG (fits_placed (fits_grid o B B) (c := A + B) (y := 0)
      (N' := B + (B + (A + B))) (by omega) (by omega)))
      (fits_placed gAB (c := B) (y := B) (N' := B + (B + (A + B))) (by omega) (by omega)))
    (far (N := B + (B + (A + B))) (c := 0) (x := 0) (y := B) fkB hθ.1 (by omega)).symm (by omega)
  -- the third move
  have s₈ := between (n := A + B) (c := B) (y := 0) (nestedCaps B ++ curlLeft o A) pB
    (grid_r3 o o B A B) (by omega)
  have s₉ := between (n := A + B) (N := A + B) (c := 0) (y := 0)
    ((grid o B B).map (PlanarPiece.move B) ++ ((grid o B A).map (PlanarPiece.move (B + B)) ++
      (nestedCaps B ++ curlLeft o A)))
    (u := []) ⟨trivial, rfl⟩
    (far (N := A + B) (c := 0) (x := 0) (y := 0) fcB gAB.1 (by omega)) (by omega)
  have s₁₀ := between (n := A + B) (c := 0) (y := 0) (curlLeft o A)
    (fits_comp gAB (fits_comp pB (fits_placed (fits_grid o B B) (c := B) (y := A)
      (N' := B + (B + (A + B))) (by omega) (by omega))))
    (far (N := B + (B + (A + B))) (c := 0) (x := 0) (y := 0) fkB gBA.1 (by omega)).symm (by omega)
  have eB : curlLeft o (A + B) = nestedCups B ++ (nestedCups A).map (PlanarPiece.move B) ++
      ((grid o (A + B) (A + B)).map (PlanarPiece.move (A + B)) ++
        ((nestedCaps A).map (PlanarPiece.move B) ++ nestedCaps B)) := by
    rw [← nestedCups_add, ← nestedCaps_add, Nat.add_comm B A]
    rfl
  rw [eB]
  simp only [curlLeft, grid_add, List.map_append, List.map_map,
    Function.comp_def, move_move, map_move_zero, Nat.zero_add, Nat.add_zero, List.append_assoc,
    List.nil_append, List.append_nil, Nat.two_mul, Nat.add_comm B A, Nat.add_left_comm B A,
    Nat.add_assoc] at s₀ s₀' s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ ⊢
  exact s₀.trans (s₀'.trans (s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans
    (s₇.trans (s₈.trans (s₉.trans s₁₀))))))))))

/-- **Cabled curls pass to the other side.** -/
theorem curlRight_curlLeft : ∀ n : ℕ, IsotopyMove n (curlRight o n) (curlLeft o n)
  | 0 => refl 0 _
  | A + 1 => by
    have g₁ := fits_grid o A 1
    have hA := fits_curlRight o A
    have hL := fits_curlLeft o A
    have single : IsotopyMove 1 (curlRight o 1) (curlLeft o 1) := curl o Nat.one_pos
    have h₁ := between (n := A + 1) (c := 1) (y := 0)
      (grid o 1 A ++ (curlRight o 1).map (PlanarPiece.move A)) g₁ (curlRight_curlLeft A)
      (by omega)
    have h₂ := between (n := A + 1) (c := A) (y := 0) []
      (fits_comp g₁ (fits_comp (fits_placed hL (c := 1) (y := 0) (N' := A + 1) (by omega)
        (by omega)) (by
          simpa [Nat.add_comm A 1] using fits_grid o 1 A)))
      single (by omega)
    have h₃ := between (n := A + 1) (c := 0) (y := 0) []
      (fits_comp g₁ (fits_placed hL (c := 1) (y := 0) (N' := 1 + A) (by omega) (by omega)))
      (grid_word_left o (Q := A) (fits_curlLeft o 1)) (by omega)
    have h₄ := between (n := A + 1) (c := 0) (y := 0) (grid o 1 A) g₁
      (far (N := A + 1) (c := 0) (x := 0) (y := 0) (fits_curlLeft o 1) hL.1 (by omega)).symm
      (by omega)
    have h₅ := between (n := A + 1) (c := 0) (y := 0) []
      (fits_comp g₁ (fits_placed (fits_curlLeft o 1) (c := 0) (y := A) (N' := 1 + A) (by omega)
        (by omega)))
      (by
        have h := (grid_word o hL.1 1).symm
        rw [hL.2] at h
        exact h) (by omega)
    simp only [List.map_append, List.map_map, Function.comp_def, move_move, map_move_zero,
      Nat.zero_add, Nat.add_zero, List.append_assoc, List.append_nil] at h₁ h₂ h₃ h₄ h₅
    exact (curlRight_add o A 1).trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans
      (h₅.trans (curlLeft_add o A 1).symm)))))

end IsotopyMove

variable {r : ℕ} (w : Option (Fin r) → ℕ)

/-- **Framed isotopy of cabled diagrams**: one step gives words related by isotopy moves. -/
theorem isotopyMove_cabledWord_tangleStep {ls ls' : List (TangleLayer r)}
    (h : TangleStep ls ls') {a b : List (TangleStrand r)}
    (hls : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b) :
    IsotopyMove (cabledWidth w a) (cabledWord w ls) (cabledWord w ls') := by
  rcases h with h | ⟨B, C, M, M', p, q, ⟨x, o', rfl, rfl⟩, rfl, rfl⟩
  · exact isotopyMove_cabledWord_step w h hls
  rw [List.append_assoc] at hls
  obtain ⟨s, hB, hrest⟩ := exists_isPath_split hls
  obtain ⟨rfl, -⟩ := hrest
  obtain ⟨f, f'⟩ := fits_cabledWord w hB
  simp only [cabledWord_append, cabledWord_whisker, List.append_assoc]
  refine IsotopyMove.context _ f f' ?_
  have := ((IsotopyMove.curlRight_curlLeft o' (w x.1)).move (cabledWidth w p)).pad (cabledWidth w q)
  simpa [cabledWord, cabledPiece, curlRight, curlLeft, Layer.whisker, Layer.dom, Piece.cup,
    Piece.cap, Piece.cross, Piece.dom, TangleStrand.reverse, Nat.add_assoc] using this

end FoamCat
