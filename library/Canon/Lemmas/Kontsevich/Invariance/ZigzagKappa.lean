/-
The class of a word of chords on a closed curve in which an edge is replaced by a zigzag.
-/
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.Kontsevich.Invariance.Kappa
import Canon.Lemmas.Kontsevich.Invariance.ZigzagWord

/-!
# The closing map on a word with a zigzag

When an edge of a closed curve is replaced by a zigzag of three edges, a word of chords that
consists of chords above the zigzag, chords among the three edges of the zigzag and chords below
it closes to the connected sum of the closed zigzag with its chords and the word of the outer
chords on the curve without the zigzag.

* `Kontsevich.Invariance.reducedSpace_of_wordDiagram`: the class of the diagram of a word from
  its Gauss word.
* `Kontsevich.Invariance.kappa_zigzag`, `Kontsevich.Invariance.kappa_zigzag_mul`: the class of a
  word with a zigzag is the product of the class of the closed zigzag and the class of the outer
  word.
* `Kontsevich.Invariance.wordSign_smul_of_wordDiagram_zigzag`: the same for the signed classes
  of the diagrams of the three words.
-/

open ChordDiagram StrandChord

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

variable {R : Type*} [CommRing R]

/-- The class of the diagram of a word is the class of its Gauss word, which is a Gauss code. -/
theorem reducedSpace_of_wordDiagram (up : Fin c → Bool) (w : Fin m → Fin c × Fin c)
    (hw : ∀ j, (w j).1 ≠ (w j).2) {L : List ℕ} (hL : (circleWord up w).map Fin.val = L) :
    IsCode (fun _ : Fin 1 => L) ∧ ReducedSpace.of R (wordDiagram up w) =
      Space.toReduced R 1 (Space.ofWords R (fun _ : Fin 1 => L)) := by
  have hfun : endpointWords
      (fun j b => ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1))) =
      fun _ : Fin 1 => L := by
    funext i
    rw [Subsingleton.elim i 0, endpointWords_footCoord up w hw, hL]
  have hcode : IsCode (fun _ : Fin 1 => L) := by
    rw [← hfun]
    exact isCode_endpointWords _
  refine ⟨hcode, ?_⟩
  rw [Space.ofWords_of_isCode R hcode, Space.toReduced_of]
  congr 1
  exact Subtype.ext (congrArg codes hfun)

/-- The sign of the word of a list of chords is the product of the signs of its chords. -/
theorem wordSign_get (up : Fin c → Bool) (l : List (Fin c × Fin c)) :
    wordSign up l.get = (l.map fun q => ((bif up q.1 then 1 else -1) *
      (bif up q.2 then 1 else -1) : ℤ)).prod := by
  unfold wordSign
  exact Fin.prod_univ_fun_getElem l fun q : Fin c × Fin c =>
    ((bif up q.1 then 1 else -1) * (bif up q.2 then 1 else -1) : ℤ)

/-- On the three edges of the zigzag the directions are those of the closed zigzag. -/
theorem zigUp_of_inZig (up : Fin c → Bool) (e₀ : Fin c) {k : Fin (c + 2)} (hk : InZig e₀ k) :
    zigUp up e₀ k = ![up e₀, !up e₀, up e₀] (zigPlace e₀ k) := by
  obtain ⟨h1, h2⟩ := hk
  unfold zigUp zigPlace
  by_cases ha : (k : ℕ) = e₀ + 1
  · rw [if_pos ha, if_neg (by omega), if_pos ha]
    rfl
  · rw [if_neg ha]
    have hcol : zigCollapse e₀ k = e₀ := by
      unfold zigCollapse
      by_cases hb : (k : ℕ) ≤ e₀
      · rw [dif_pos hb]
        exact Fin.ext (by show (k : ℕ) = e₀; omega)
      · rw [dif_neg hb, dif_pos h2]
    rw [hcol]
    by_cases hb : (k : ℕ) ≤ e₀
    · rw [if_pos hb]
      rfl
    · rw [if_neg hb, if_neg ha]
      rfl

/-- Off the middle edge of the zigzag the directions are those of the curve without it. -/
theorem zigUp_of_ne (up : Fin c → Bool) (e₀ : Fin c) {k : Fin (c + 2)}
    (hk : (k : ℕ) ≠ e₀ + 1) : zigUp up e₀ k = up (zigCollapse e₀ k) := by
  unfold zigUp
  rw [if_neg hk]

/-- The three edges of the zigzag have different places. -/
theorem eq_of_zigPlace_eq (e₀ : Fin c) {k k' : Fin (c + 2)} (hk : InZig e₀ k)
    (hk' : InZig e₀ k') (h : zigPlace e₀ k = zigPlace e₀ k') : k = k' := by
  obtain ⟨h1, h2⟩ := hk
  obtain ⟨h1', h2'⟩ := hk'
  unfold zigPlace at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- Two different edges with the same image on the curve without the zigzag lie in the zigzag. -/
theorem inZig_of_zigCollapse_eq (e₀ : Fin c) {k k' : Fin (c + 2)} (hne : k ≠ k')
    (h : zigCollapse e₀ k = zigCollapse e₀ k') : InZig e₀ k ∧ InZig e₀ k' := by
  have hne' : (k : ℕ) ≠ k' := fun h' => hne (Fin.ext h')
  have hk := k.2
  have hk' := k'.2
  have he := e₀.2
  unfold zigCollapse at h
  unfold InZig
  split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega

/-- The sign of a chord for given directions of the edges. -/
theorem chordSign_congr {c' : ℕ} (up : Fin c → Bool) (up' : Fin c' → Bool)
    (f : Fin c → Fin c') (q : Fin c × Fin c) (h1 : up q.1 = up' (f q.1))
    (h2 : up q.2 = up' (f q.2)) :
    ((bif up q.1 then 1 else -1) * (bif up q.2 then 1 else -1) : ℤ) =
      (bif up' (Prod.map f f q).1 then 1 else -1) *
        (bif up' (Prod.map f f q).2 then 1 else -1) := by
  rw [h1, h2]
  rfl

/-- The chords of a word with a zigzag join different edges. -/
theorem ne_of_mem_zigzag_word (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∀ q ∈ u ++ z ++ v, q.1 ≠ q.2 := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · exact (hu q hq).1
    · exact (hz q hq).1
  · exact (hv q hq).1

/-- The chords of the zigzag, read on the closed zigzag, join different edges. -/
theorem ne_of_mem_map_zigPlace (e₀ : Fin c) (z : List (Fin (c + 2) × Fin (c + 2)))
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2) :
    ∀ q ∈ z.map (Prod.map (zigPlace e₀) (zigPlace e₀)), q.1 ≠ q.2 := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨h1, h2, h3⟩ := hz q' hq'
  exact fun h => h1 (eq_of_zigPlace_eq e₀ h2 h3 h)

/-- An outer chord of a word with a zigzag does not join two edges of the zigzag. -/
theorem not_inZig_of_mem_outer (up : Fin c → Bool) (e₀ : Fin c)
    (u v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∀ q ∈ u ++ v, ¬ (InZig e₀ q.1 ∧ InZig e₀ q.2) := by
  intro q hq ⟨h2, h3⟩
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨h1, h⟩ := hu q hq
    exact h1 (Fin.ext ((h q.1 (Or.inl rfl) h2).trans (h q.2 (Or.inr rfl) h3).symm))
  · obtain ⟨h1, h⟩ := hv q hq
    exact h1 (Fin.ext ((h q.1 (Or.inl rfl) h2).trans (h q.2 (Or.inr rfl) h3).symm))

/-- The outer chords of a word with a zigzag, read on the curve without the zigzag, join
different edges. -/
theorem ne_of_mem_map_zigCollapse (up : Fin c → Bool) (e₀ : Fin c)
    (u v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∀ q ∈ (u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)), q.1 ≠ q.2 := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have h1 : q'.1 ≠ q'.2 := by
    rcases List.mem_append.1 hq' with h | h
    · exact (hu q' h).1
    · exact (hv q' h).1
  exact fun h => not_inZig_of_mem_outer up e₀ u v hu hv q' hq' (inZig_of_zigCollapse_eq e₀ h1 h)

/-- A word on the curve with a zigzag that consists of chords above the zigzag, which
meet the zigzag only in its upper end edge, then chords among the three edges of the zigzag,
then chords below the zigzag, which meet it only in its lower end edge: its class is the
connected sum of the class of the closed zigzag and the class of the word of the outer chords
on the curve without the zigzag. -/
theorem kappa_zigzag (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    kappa R (zigUp up e₀) (chordProd R (u ++ z ++ v)) =
      ReducedSpace.connectedSum 0
        (kappa R ![up e₀, !up e₀, up e₀]
          (chordProd R (z.map (Prod.map (zigPlace e₀) (zigPlace e₀)))))
        (kappa R up
          (chordProd R ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))))) := by
  -- the chords of the three words have distinct ends
  have hW := ne_of_mem_zigzag_word up e₀ u z v hu hz hv
  have hZ := ne_of_mem_map_zigPlace e₀ z hz
  have hO := ne_of_mem_map_zigCollapse up e₀ u v hu hv
  rw [kappa_chordProd (zigUp up e₀) _ hW, kappa_chordProd _ _ hZ, kappa_chordProd up _ hO]
  -- the signs
  have hmid : ∀ q ∈ u ++ v, ∀ k, (k = q.1 ∨ k = q.2) → (k : ℕ) ≠ e₀ + 1 := by
    intro q hq k hk hk1
    have hin : InZig e₀ k := ⟨by omega, by omega⟩
    rcases List.mem_append.1 hq with hq | hq
    · have := (hu q hq).2 k hk hin
      split_ifs at this <;> omega
    · have := (hv q hq).2 k hk hin
      split_ifs at this <;> omega
  have hsign : wordSign (zigUp up e₀) (u ++ z ++ v).get =
      wordSign ![up e₀, !up e₀, up e₀] (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get *
        wordSign up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get := by
    have h1 : ∀ q ∈ z, ((bif zigUp up e₀ q.1 then 1 else -1) *
        (bif zigUp up e₀ q.2 then 1 else -1) : ℤ) =
        (bif ![up e₀, !up e₀, up e₀] (Prod.map (zigPlace e₀) (zigPlace e₀) q).1 then 1 else -1) *
          (bif ![up e₀, !up e₀, up e₀] (Prod.map (zigPlace e₀) (zigPlace e₀) q).2
            then 1 else -1) := fun q hq =>
      chordSign_congr _ _ _ q (zigUp_of_inZig up e₀ (hz q hq).2.1)
        (zigUp_of_inZig up e₀ (hz q hq).2.2)
    have h2 : ∀ q ∈ u ++ v, ((bif zigUp up e₀ q.1 then 1 else -1) *
        (bif zigUp up e₀ q.2 then 1 else -1) : ℤ) =
        (bif up (Prod.map (zigCollapse e₀) (zigCollapse e₀) q).1 then 1 else -1) *
          (bif up (Prod.map (zigCollapse e₀) (zigCollapse e₀) q).2 then 1 else -1) :=
      fun q hq => chordSign_congr _ _ _ q (zigUp_of_ne up e₀ (hmid q hq q.1 (Or.inl rfl)))
        (zigUp_of_ne up e₀ (hmid q hq q.2 (Or.inr rfl)))
    rw [wordSign_get, wordSign_get, wordSign_get, List.map_map, List.map_map,
      List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_append, List.prod_append,
      List.map_congr_left h1,
      List.map_congr_left fun q hq => h2 q (List.mem_append_left v hq),
      List.map_congr_left fun q hq => h2 q (List.mem_append_right u hq)]
    simp only [Function.comp_def]
    ring
  -- the classes
  obtain ⟨A, B, hAB1, hAB2⟩ := circleWord_zigzag up e₀ u z v hu hz hv
  obtain ⟨cW, eW⟩ := reducedSpace_of_wordDiagram (R := R) (zigUp up e₀) (u ++ z ++ v).get
    (fun j => hW _ (List.get_mem _ j)) hAB1
  obtain ⟨cZ, eZ⟩ := reducedSpace_of_wordDiagram (R := R) ![up e₀, !up e₀, up e₀]
    (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get (fun j => hZ _ (List.get_mem _ j)) rfl
  obtain ⟨cO, eO⟩ := reducedSpace_of_wordDiagram (R := R) up
    ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
    (fun j => hO _ (List.get_mem _ j)) rfl
  have hbil : ∀ (s₁ s₂ : ℤ) (x y : ReducedSpace R 1),
      ReducedSpace.connectedSum 0 (s₁ • x) (s₂ • y) =
        (s₁ * s₂) • ReducedSpace.connectedSum 0 x y := by
    intro s₁ s₂ x y
    rw [map_zsmul (ReducedSpace.connectedSum 0) s₁ x, LinearMap.smul_apply, map_zsmul,
      smul_smul]
  rw [hsign, eW, eZ, eO, hbil, ← Space.toReduced_connectedSum]
  refine congrArg _ (congrArg _ ?_)
  -- the Gauss word of the closed zigzag, its chords renamed
  have hadd : ∀ a b : ℕ, u.length + a = u.length + b → a = b := fun a b h =>
    Nat.add_left_cancel h
  have e1 := Space.ofWords_map R (fun _ : Fin 1 =>
    (circleWord ![up e₀, !up e₀, up e₀]
      (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map Fin.val)
    (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  have cZ' := cZ.map (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  simp only [List.map_map] at e1 cZ'
  -- the Gauss word of the outer chords, its chords renamed, read from the second part
  have hshift : ∀ a b : ℕ, (if a < u.length then a else a + z.length) =
      (if b < u.length then b else b + z.length) → a = b := by
    intro a b h
    split_ifs at h <;> omega
  have e2 := Space.ofWords_map R (fun _ : Fin 1 =>
    (circleWord up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get).map Fin.val)
    (fun a => if a < u.length then a else a + z.length) (fun a _ b _ h => hshift a b h)
  have cO' := cO.map (fun a => if a < u.length then a else a + z.length)
    (fun a _ b _ h => hshift a b h)
  simp only [List.map_map] at e2 cO'
  have hAB2' : (circleWord up ((u ++ v).map (Prod.map (zigCollapse e₀)
      (zigCollapse e₀))).get).map
      ((fun a => if a < u.length then a else a + z.length) ∘ Fin.val) = A ++ B := hAB2
  rw [hAB2'] at e2 cO'
  have cBA : IsCode (fun _ : Fin 1 => B ++ A) :=
    cO'.of_isRotated fun _ => List.isRotated_append
  have e3 : Space.ofWords R (fun _ : Fin 1 => A ++ B) =
      Space.ofWords R (fun _ : Fin 1 => B ++ A) :=
    Space.ofWords_of_isRotated R fun _ => List.isRotated_append
  rw [← e1, ← e2, e3, Space.ofWords_of_isCode R cZ', Space.ofWords_of_isCode R cBA,
    Space.connectedSum_of_mk]
  -- rotate the word of the whole curve and rename its letters
  set Zw : List ℕ := (circleWord ![up e₀, !up e₀, up e₀]
    (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
    with hZw
  have hrot : Space.ofWords R (fun _ : Fin 1 => A ++ Zw ++ B) =
      Space.ofWords R (fun _ : Fin 1 => Zw ++ B ++ A) :=
    Space.ofWords_of_isRotated R fun _ => by
      rw [List.append_assoc A Zw B]
      exact List.isRotated_append
  have hname : ∀ a b : ℕ,
      (if u.length ≤ a ∧ a < u.length + z.length then 2 * a + 1 else 2 * a) =
        (if u.length ≤ b ∧ b < u.length + z.length then 2 * b + 1 else 2 * b) → a = b := by
    intro a b h
    split_ifs at h <;> omega
  have hmap := Space.ofWords_map R (fun _ : Fin 1 => Zw ++ B ++ A)
    (fun a => if u.length ≤ a ∧ a < u.length + z.length then 2 * a + 1 else 2 * a)
    (fun a _ b _ h => hname a b h)
  rw [hrot, ← hmap]
  refine congrArg _ (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  unfold sumWords spliceWords
  rw [prependAt_self, List.append_assoc, List.map_append]
  congr 1
  · refine List.map_congr_left fun a ha => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    have hj : (j : ℕ) < z.length := lt_of_lt_of_eq j.2 (List.length_map _)
    exact if_pos ⟨Nat.le_add_right _ _, by omega⟩
  · refine List.map_congr_left fun a ha => ?_
    have ha' : a ∈ A ++ B := by
      rw [List.mem_append] at ha ⊢
      exact ha.symm
    rw [← hAB2] at ha'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha'
    refine if_neg ?_
    split_ifs <;> omega

/-- A word on the curve with a zigzag that consists of chords above the zigzag, chords among
the three edges of the zigzag and chords below the zigzag: its class is the product, in the
algebra of unframed chord diagrams on a circle, of the class of the closed zigzag and the class
of the word of the outer chords on the curve without the zigzag. -/
theorem kappa_zigzag_mul (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    kappa R (zigUp up e₀) (chordProd R (u ++ z ++ v)) =
      kappa R ![up e₀, !up e₀, up e₀]
          (chordProd R (z.map (Prod.map (zigPlace e₀) (zigPlace e₀)))) *
        kappa R up
          (chordProd R ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))) := by
  rw [ReducedSpace.mul_eq_connectedSum]
  exact kappa_zigzag up e₀ u z v hu hz hv

/-- The diagram of a word on the curve with a zigzag that consists of chords above the zigzag,
chords among the three edges of the zigzag and chords below the zigzag: with its sign, its class
is the product of the signed class of the diagram of the chords of the zigzag on the closed
zigzag and the signed class of the diagram of the outer chords on the curve without the
zigzag. -/
theorem wordSign_smul_of_wordDiagram_zigzag (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    wordSign (zigUp up e₀) (u ++ z ++ v).get •
        ReducedSpace.of R (wordDiagram (zigUp up e₀) (u ++ z ++ v).get) =
      (wordSign ![up e₀, !up e₀, up e₀] (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get •
          ReducedSpace.of R (wordDiagram ![up e₀, !up e₀, up e₀]
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get)) *
        (wordSign up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get •
          ReducedSpace.of R (wordDiagram up
            ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)) := by
  rw [← kappa_chordProd (zigUp up e₀) _ (ne_of_mem_zigzag_word up e₀ u z v hu hz hv),
    ← kappa_chordProd _ _ (ne_of_mem_map_zigPlace e₀ z hz),
    ← kappa_chordProd up _ (ne_of_mem_map_zigCollapse up e₀ u v hu hv)]
  exact kappa_zigzag_mul up e₀ u z v hu hz hv

end Invariance

end Kontsevich
