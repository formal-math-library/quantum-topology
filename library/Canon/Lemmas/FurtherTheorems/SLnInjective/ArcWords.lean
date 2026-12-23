/-
Arcs in sorted words.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlaceScalars

/-!
# Arcs in sorted words

In a word that consists of letters of one sign and then letters of the other sign the last letters
are joined with the first ones by arcs.

## Main definitions

* `FurtherTheorems.SLnInjective.zWord`: the sorted words.
* `FurtherTheorems.SLnInjective.joinAt`, `FurtherTheorems.SLnInjective.joinsAt`: the arcs from the last
  letter, and from the last two letters to neighbours.

## Main results

* `FurtherTheorems.SLnInjective.joinAt_comp_joinAt_of_le`,
  `FurtherTheorems.SLnInjective.joinsAt_comp_joinsAt_of_le`: arcs change their order.
* `FurtherTheorems.SLnInjective.exists_joinAt_eq`: the end of an arc moves between letters with
  crossings that act as units.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-- The word with `n` letters `z` and then `m` letters `!z`. -/
def zWord (z : Bool) (n m : ℕ) : List Bool := List.replicate n z ++ List.replicate m (!z)

/-- Letters are taken out of a sorted word. -/
theorem zWord_eq (z : Bool) {n m i d j m' e : ℕ} (hn : i + d + j = n) (hm : m' + e = m) :
    zWord z n m = List.replicate i z ++ List.replicate d z ++ zWord z j m' ++
      List.replicate e (!z) := by
  subst hn hm
  simp [zWord, List.replicate_add, -List.replicate_append_replicate]

/-- A sorted word in two parts. -/
theorem zWord_eq' (z : Bool) {n m i j : ℕ} (hn : i + j = n) :
    zWord z n m = List.replicate i z ++ zWord z j m := by
  subst hn
  simp [zWord, List.replicate_add, -List.replicate_append_replicate]

/-- The arc from the last letter of a sorted word to the letter at the place `i`. -/
def joinAt (z : Bool) {n m : ℕ} (i : ℕ) (hi : i ≤ n) :
    FT.of (zWord z (n + 1) (m + 1)) ⟶ FT.of (zWord z n m) :=
  arc (capOf z) (List.replicate i z) (zWord z (n - i) m)
    (zWord_eq z (d := 1) (e := 1) (by omega) rfl) (zWord_eq' z (by omega))

/-- The arcs from the last two letters of a sorted word to the letters at the places `i` and
`i + 1`. -/
def joinsAt (z : Bool) {n m : ℕ} (i : ℕ) (hi : i ≤ n) :
    FT.of (zWord z (n + 2) (m + 2)) ⟶ FT.of (zWord z n m) :=
  arc (twoCaps z) (List.replicate i z) (zWord z (n - i) m)
    (zWord_eq z (d := 2) (e := 2) (by omega) rfl) (zWord_eq' z (by omega))

/-- Two arcs to neighbouring letters. -/
theorem joinAt_comp_joinAt (z : Bool) {n m : ℕ} (i : ℕ) (hi : i ≤ n) :
    joinAt z (n := n + 1) (m := m + 1) i (by omega) ≫ joinAt z i hi = joinsAt z i hi := by
  have hK : (twoCaps z : FT.of ([z] ++ [z] ++ ([!z] ++ [!z])) ⟶ FT.of []) =
      put (capOf z) [z] [!z] rfl rfl ≫ capOf z := rfl
  have h : zWord z (n + 1 - i) (m + 1) = [z] ++ zWord z (n - i) m ++ [!z] :=
    zWord_eq z (i := 0) (d := 1) (e := 1) (by omega) rfl
  exact arc_comp_arc (d := [z]) (e := [!z]) (capOf z) (d' := [z]) (e' := [!z]) (capOf z) hK h

/-- The last letters of a sorted word. -/
theorem zWord_add (z : Bool) (n m e : ℕ) :
    zWord z n (m + e) = zWord z n m ++ List.replicate e (!z) ++ [] := by
  simp [zWord, List.replicate_add, -List.replicate_append_replicate]

/-- Equal letters in three parts. -/
theorem replicate_eq (x : Bool) {n i d j : ℕ} (h : i + d + j = n) :
    List.replicate n x = List.replicate i x ++ List.replicate d x ++ List.replicate j x := by
  subst h
  simp

/-- The arc to a letter and the arc to a letter to its left change their order. -/
theorem joinAt_comp_joinAt_of_le (z : Bool) {n m : ℕ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    joinAt z (n := n + 1) (m := m + 1) (i + 1) (by omega) ≫ joinAt z (n := n) j (by omega) =
      put (back [!z] [!z]) (zWord z (n + 2) m) [] (zWord_add z (n + 2) m 2)
        (zWord_add z (n + 2) m 2) ≫ joinAt z j (by omega) ≫ joinAt z i hi := by
  refine arc_arc (d := [z]) (e := [!z]) (capOf z) (d' := [z]) (e' := [!z]) (capOf z)
    (c := List.replicate (i - j) z) (b₄ := zWord z (n - i) m) ?_ ?_ ?_ ?_ ?_ ?_
  · exact replicate_eq z (d := 1) (by omega)
  · exact zWord_eq z (i := 0) (d := 0) (e := 1) (by omega) rfl
  · exact zWord_eq' z (by omega)
  · exact zWord_eq z (d := 1) (e := 1) (by omega) rfl
  · exact (replicate_eq z (i := 0) (by omega))
  · rw [zWord_eq' z (i := i + 2) (j := n - i) (by omega), replicate_eq z (i := j + 1 + (i - j))
      (d := 1) (j := 0) (by omega), replicate_eq z (n := j + 1 + (i - j)) (d := 1) rfl]
    simp

/-- Two arcs to neighbouring letters and two such arcs to their left change their order. -/
theorem joinsAt_comp_joinsAt_of_le (z : Bool) {n m : ℕ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    joinsAt z (n := n + 2) (m := m + 2) (i + 2) (by omega) ≫ joinsAt z (n := n) j (by omega) =
      put (back [!z, !z] [!z, !z]) (zWord z (n + 4) m) [] (zWord_add z (n + 4) m 4)
        (zWord_add z (n + 4) m 4) ≫ joinsAt z j (by omega) ≫ joinsAt z i hi := by
  refine arc_arc (d := [z, z]) (e := [!z, !z]) (twoCaps z) (d' := [z, z]) (e' := [!z, !z])
    (twoCaps z) (c := List.replicate (i - j) z) (b₄ := zWord z (n - i) m) ?_ ?_ ?_ ?_ ?_ ?_
  · exact replicate_eq z (d := 2) (by omega)
  · exact zWord_eq z (i := 0) (d := 0) (e := 2) (by omega) rfl
  · exact zWord_eq' z (by omega)
  · exact zWord_eq z (d := 2) (e := 2) (by omega) rfl
  · exact (replicate_eq z (i := 0) (by omega))
  · rw [zWord_eq' z (i := i + 4) (j := n - i) (by omega), replicate_eq z (i := j + 2 + (i - j))
      (d := 2) (j := 0) (by omega), replicate_eq z (n := j + 2 + (i - j)) (d := 2) rfl]
    simp

variable {n m : ℕ} {z : Bool}

/-- The end of the last strand moves between letters with crossings that act as units. -/
theorem exists_joinAt_eq {l : (FT.of (zWord z (n + 1) (m + 1)) ⟶ FT.of []) → Q} {p : Rˣ}
    {i i' : ℕ} (hi : i ≤ i') (hi' : i' ≤ n)
    (h : ∀ j, i ≤ j → j < i' → IsEigen l (front [z] [z]) j (p : R)) :
    ∃ u : Rˣ, ∀ f, l (joinAt z i (by omega) ≫ f) = (u : R) • l (joinAt z i' hi' ≫ f) := by
  induction i', hi using Nat.le_induction with
  | base => exact ⟨1, fun f => by simp⟩
  | succ j hj ih =>
    obtain ⟨u, hu⟩ := ih (by omega) fun j' h₁ h₂ => h j' h₁ (by omega)
    refine ⟨u * p, fun f => (hu f).trans ?_⟩
    rw [Units.val_mul, mul_smul]
    refine congrArg ((u : R) • ·) ?_
    refine (h j hj (by omega)).arc_move (capOf z) _ _ _ _ ?_ ?_ (by simp) f
    · exact List.replicate_succ'
    · exact zWord_eq' z (i := 1) (by omega)

/-- A letter `z` of a sorted word is one of the first letters. -/
theorem eq_zWord_of_eq {b₁ b₂ : List Bool} (h : zWord z n (m + 1) = b₁ ++ [z] ++ b₂ ++ [!z]) :
    b₁.length < n ∧ b₁ = List.replicate b₁.length z ∧ b₂ = zWord z (n - 1 - b₁.length) m := by
  have hn : b₁.length < n := by
    by_contra hn
    have h₁ : z ∈ (zWord z n (m + 1)).drop n := by
      rw [h, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega)]
      simp
    rw [zWord, List.drop_left' (by simp)] at h₁
    exact absurd (List.eq_of_mem_replicate h₁) (by simp)
  have h₁ : zWord z n (m + 1) = List.replicate b₁.length z ++ ([z] ++
      zWord z (n - 1 - b₁.length) m ++ [!z]) :=
    (zWord_eq z (i := b₁.length) (d := 1) (j := n - 1 - b₁.length) (e := 1) (by omega) rfl).trans
      (by simp)
  have h₂ : b₁ ++ ([z] ++ b₂ ++ [!z]) = List.replicate b₁.length z ++ ([z] ++
      zWord z (n - 1 - b₁.length) m ++ [!z]) := by
    rw [← h₁, h]
    simp
  obtain ⟨h₃, h₄⟩ := List.append_inj h₂ (by simp)
  refine ⟨hn, h₃, ?_⟩
  simpa using h₄

end FurtherTheorems.SLnInjective
