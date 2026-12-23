/-
The Gauss word and the class of a word of chords on the sum of two closed curves.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagRegroup
import Canon.Lemmas.Kontsevich.Sum.Defs

/-!
# Words of chords on a sum

On the sum of an upper curve with `p + 2` edges and a lower curve with `q + 2` edges
(`Picture.IsSum`), a word of chords that consists of chords of the upper curve followed by chords
of the lower curve has a Gauss word in which the feet of the lower chords form one block: the
Gauss word of the lower word.  The other feet form the Gauss word of the upper word.  So the
signed class of the word is the product of the signed classes of the two words.

* `Kontsevich.Invariance.sumUpper`, `Kontsevich.Invariance.sumLower`: the edges of the sum that
  carry the edges of the two curves.
* `Kontsevich.Invariance.circleWord_sum`: the block of the lower word in the Gauss word.
* `Kontsevich.Invariance.wordClass_sum`: the signed class of the word is a product.
-/

open ChordDiagram StrandChord

namespace Kontsevich

namespace Invariance

variable {p q : ℕ}

/-- The edge of the sum that carries the edge `i` of the upper curve. -/
def sumUpper (p q : ℕ) (i : Fin (p + 2)) : Fin (p + q + 2) :=
  ⟨upperEdge p q i, by unfold upperEdge; split_ifs <;> omega⟩

/-- The edge of the sum that carries the edge `j` of the lower curve. -/
def sumLower (p q : ℕ) (j : Fin (q + 2)) : Fin (p + q + 2) := ⟨p + j, by omega⟩

/-- The number of the edge of the sum that carries an edge of the upper curve. -/
theorem val_sumUpper (i : Fin (p + 2)) :
    (sumUpper p q i : ℕ) = if (i : ℕ) ≤ p then (i : ℕ) else i + q :=
  rfl

/-- The number of the edge of the sum that carries an edge of the lower curve. -/
theorem val_sumLower (j : Fin (q + 2)) : (sumLower p q j : ℕ) = p + j :=
  rfl

/-- The edges of the upper curve go to the edges of the sum in their order. -/
theorem sumUpper_strictMono : StrictMono (sumUpper p q) := by
  intro i j hij
  have h : (i : ℕ) < j := hij
  show (sumUpper p q i : ℕ) < sumUpper p q j
  simp only [val_sumUpper]
  split_ifs <;> omega

/-- The edges of the lower curve go to the edges of the sum in their order. -/
theorem sumLower_strictMono : StrictMono (sumLower p q) := by
  intro i j hij
  have h : (i : ℕ) < j := hij
  show (sumLower p q i : ℕ) < sumLower p q j
  simp only [val_sumLower]
  omega

/-- The feet on the image of an edge of the image of a list of chords under an injective map of
the edges. -/
theorem feet_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β)
    (hg : Function.Injective g) (e : α) (l : List (α × α)) (off : ℕ) :
    feet (g e) (l.map (Prod.map g g)) off = feet e l off :=
  feet_map g e (g e) l off fun _ _ => by rw [hg.eq_iff, hg.eq_iff]

/-- The image of a list of chords under a map of the edges has no foot on an edge that is not
an image. -/
theorem feet_map_eq_nil {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β) (e' : β)
    (h : ∀ x, g x ≠ e') (l : List (α × α)) (off : ℕ) :
    feet e' (l.map (Prod.map g g)) off = [] := by
  refine feet_eq_nil e' _ off fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  rintro (h' | h')
  · exact h _ h'
  · exact h _ h'

/-- The Gauss word of a word on the sum of two curves that consists of chords of the upper
curve followed by chords of the lower curve: the feet of the lower chords form one block, which
is the Gauss word of the lower word, and the other feet form the Gauss word of the upper word. -/
theorem circleWord_sum (up : Fin (p + q + 2) → Bool) (upU : Fin (p + 2) → Bool)
    (upL : Fin (q + 2) → Bool) (hU : ∀ i, up (sumUpper p q i) = upU i)
    (hL : ∀ j, up (sumLower p q j) = upL j) (hd : upU ⟨p, by omega⟩ = false)
    (ha : upU ⟨p + 1, by omega⟩ = true)
    (u : List (Fin (p + 2) × Fin (p + 2))) (v : List (Fin (q + 2) × Fin (q + 2))) :
    ∃ A B : List ℕ,
      (circleWord up (u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
          v.map (Prod.map (sumLower p q) (sumLower p q))).get).map Fin.val =
        A ++ (circleWord upL v.get).map (fun j => u.length + j.val) ++ B ∧
      (circleWord upU u.get).map Fin.val = A ++ B := by
  -- the feet on the edges of the three curves
  let PU : Fin (p + 2) → List ℕ := fun i => dirList (upU i) (feet i u 0)
  let PL : Fin (q + 2) → List ℕ := fun j => dirList (upL j) (feet j v u.length)
  let Q : Fin (p + q + 2) → List ℕ := fun e =>
    dirList (up e) (feet e (u.map (Prod.map (sumUpper p q) (sumUpper p q))) 0 ++
      feet e (v.map (Prod.map (sumLower p q) (sumLower p q))) u.length)
  have hQ : (circleWord up (u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
      v.map (Prod.map (sumLower p q) (sumLower p q))).get).map Fin.val =
      (List.finRange (p + q + 2)).flatMap Q := by
    refine (circleWord_map up _ id).trans ?_
    congr 1
    funext e
    rw [List.map_id, feet_append, zero_add, List.length_map]
  have hPU : (circleWord upU u.get).map Fin.val = (List.finRange (p + 2)).flatMap PU := by
    refine (circleWord_map upU u id).trans ?_
    congr 1
    funext e
    rw [List.map_id]
  have hPL : (circleWord upL v.get).map (fun j => u.length + j.val) =
      (List.finRange (q + 2)).flatMap PL := by
    rw [circleWord_map upL v (fun j => u.length + j)]
    congr 1
    funext j
    have h1 := feet_add j v 0 u.length
    rw [zero_add] at h1
    rw [dirList_map]
    show dirList (upL j) _ = dirList (upL j) (feet j v u.length)
    rw [h1]
    congr 1
    exact List.map_congr_left fun a _ => Nat.add_comm _ _
  -- the directions of the edges of the cup and of the cap
  have hupd : up ⟨p, by omega⟩ = false := by
    rw [← hd, ← hU ⟨p, by omega⟩]
    congr 1
    exact Fin.ext (by simp [val_sumUpper])
  have hupa : up ⟨p + q + 1, by omega⟩ = true := by
    rw [← ha, ← hU ⟨p + 1, by omega⟩]
    congr 1
    exact Fin.ext (by simp [val_sumUpper]; omega)
  have hL0 : upL 0 = false := by
    rw [← hupd, ← hL 0]
    congr 1
  have hLa : upL ⟨q + 1, by omega⟩ = true := by
    rw [← hupa, ← hL ⟨q + 1, by omega⟩]
    congr 1
  -- the feet on an edge of the sum
  have hFU : ∀ (i : Fin (p + 2)) (off : ℕ),
      feet (sumUpper p q i) (u.map (Prod.map (sumUpper p q) (sumUpper p q))) off =
        feet i u off := fun i off =>
    feet_map_of_injective _ sumUpper_strictMono.injective i u off
  have hFL : ∀ (j : Fin (q + 2)) (off : ℕ),
      feet (sumLower p q j) (v.map (Prod.map (sumLower p q) (sumLower p q))) off =
        feet j v off := fun j off =>
    feet_map_of_injective _ sumLower_strictMono.injective j v off
  have hFU0 : ∀ (e : Fin (p + q + 2)) (off : ℕ), p < (e : ℕ) → (e : ℕ) < p + q + 1 →
      feet e (u.map (Prod.map (sumUpper p q) (sumUpper p q))) off = [] := by
    intro e off h1 h2
    refine feet_map_eq_nil _ e (fun x hx => ?_) u off
    have h3 : (sumUpper p q x : ℕ) = e := congrArg Fin.val hx
    have hx2 := x.2
    rw [val_sumUpper] at h3
    split_ifs at h3 <;> omega
  have hFL0 : ∀ (e : Fin (p + q + 2)) (off : ℕ), (e : ℕ) < p →
      feet e (v.map (Prod.map (sumLower p q) (sumLower p q))) off = [] := by
    intro e off h1
    refine feet_map_eq_nil _ e (fun x hx => ?_) v off
    have h3 : (sumLower p q x : ℕ) = e := congrArg Fin.val hx
    rw [val_sumLower] at h3
    omega
  -- the four kinds of edges of the sum
  have hQa : ∀ (n : ℕ) (h1 : n < p), Q ⟨n, by omega⟩ = PU ⟨n, by omega⟩ := by
    intro n h1
    have he : (⟨n, by omega⟩ : Fin (p + q + 2)) = sumUpper p q ⟨n, by omega⟩ :=
      Fin.ext (by simp [val_sumUpper]; omega)
    simp only [Q, PU]
    rw [hFL0 _ _ h1, List.append_nil, he, hFU, hU]
  have hQb : Q ⟨p, by omega⟩ = PU ⟨p, by omega⟩ ++ PL 0 := by
    have he : (⟨p, by omega⟩ : Fin (p + q + 2)) = sumUpper p q ⟨p, by omega⟩ :=
      Fin.ext (by simp [val_sumUpper])
    have he' : (⟨p, by omega⟩ : Fin (p + q + 2)) = sumLower p q 0 :=
      Fin.ext (by simp [val_sumLower])
    simp only [Q, PU, PL]
    rw [hupd, hd, hL0]
    conv_lhs => rw [he, hFU, ← he, he', hFL]
    rfl
  have hQc : ∀ (n : ℕ) (h1 : n < q), Q ⟨p + 1 + n, by omega⟩ = PL ⟨n + 1, by omega⟩ := by
    intro n h1
    have he : (⟨p + 1 + n, by omega⟩ : Fin (p + q + 2)) = sumLower p q ⟨n + 1, by omega⟩ :=
      Fin.ext (by simp [val_sumLower]; omega)
    simp only [Q, PL]
    rw [hFU0 _ _ (by simp; omega) (by simp; omega), List.nil_append, he, hFL, hL]
  have hQd : Q ⟨p + q + 1, by omega⟩ = PL ⟨q + 1, by omega⟩ ++ PU ⟨p + 1, by omega⟩ := by
    have he : (⟨p + q + 1, by omega⟩ : Fin (p + q + 2)) = sumUpper p q ⟨p + 1, by omega⟩ :=
      Fin.ext (by simp [val_sumUpper]; omega)
    have he' : (⟨p + q + 1, by omega⟩ : Fin (p + q + 2)) = sumLower p q ⟨q + 1, by omega⟩ :=
      Fin.ext (by simp [val_sumLower]; omega)
    simp only [Q, PU, PL]
    rw [hupa, ha, hLa]
    conv_lhs => rw [he, hFU, ← he, he', hFL]
    simp [dirList]
  -- the edges by their numbers
  let GQ : ℕ → List ℕ := fun n => if h : n < p + q + 2 then Q ⟨n, h⟩ else []
  let GU : ℕ → List ℕ := fun n => if h : n < p + 2 then PU ⟨n, h⟩ else []
  let GW : ℕ → List ℕ := fun n => if h : n < q + 2 then PL ⟨n, h⟩ else []
  have hRQ : List.range (p + q + 2) =
      List.range p ++ [p] ++ (List.range q).map (fun i => p + 1 + i) ++ [p + q + 1] := by
    have h : p + q + 2 = p + 1 + q + 1 := by omega
    rw [h, List.range_succ, range_split_one]
    congr 2
    omega
  have hRU : List.range (p + 2) = List.range p ++ [p] ++ [p + 1] := by
    rw [List.range_succ, List.range_succ]
  have hRL : List.range (q + 2) = [0] ++ (List.range q).map (fun i => i + 1) ++ [q + 1] := by
    rw [List.range_succ, List.range_succ_eq_map]
    rfl
  have hbefore : (List.range p).flatMap GQ = (List.range p).flatMap GU := by
    refine flatMap_congr_mem _ _ _ fun n hn => ?_
    have hn' : n < p := List.mem_range.1 hn
    simp only [GQ, GU, dif_pos (show n < p + q + 2 by omega), dif_pos (show n < p + 2 by omega)]
    exact hQa n hn'
  have hmid : ((List.range q).map (fun i => p + 1 + i)).flatMap GQ =
      ((List.range q).map (fun i => i + 1)).flatMap GW := by
    rw [List.flatMap_map, List.flatMap_map]
    refine flatMap_congr_mem _ _ _ fun n hn => ?_
    have hn' : n < q := List.mem_range.1 hn
    simp only [GQ, GW, dif_pos (show p + 1 + n < p + q + 2 by omega),
      dif_pos (show n + 1 < q + 2 by omega)]
    exact hQc n hn'
  refine ⟨(List.range p).flatMap GU ++ PU ⟨p, by omega⟩, PU ⟨p + 1, by omega⟩, ?_, ?_⟩
  · rw [hQ, hPL, finRange_flatMap, finRange_flatMap, hRQ, hRL]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hbefore, hmid]
    simp only [GW, dif_pos (show p < p + q + 2 by omega),
      dif_pos (show p + q + 1 < p + q + 2 by omega), dif_pos (show 0 < q + 2 by omega),
      dif_pos (show q + 1 < q + 2 by omega)]
    rw [hQb, hQd]
    simp only [List.append_assoc]
    rfl
  · rw [hPU, finRange_flatMap, hRU]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [GU, dif_pos (show p < p + 2 by omega), dif_pos (show p + 1 < p + 2 by omega)]

variable {R : Type*} [CommRing R]

/-- The signed class of a word on the sum of two curves that consists of chords of the upper
curve followed by chords of the lower curve is the product of the signed classes of the two
words. -/
theorem wordClass_sum (up : Fin (p + q + 2) → Bool) (upU : Fin (p + 2) → Bool)
    (upL : Fin (q + 2) → Bool) (hU : ∀ i, up (sumUpper p q i) = upU i)
    (hL : ∀ j, up (sumLower p q j) = upL j) (hd : upU ⟨p, by omega⟩ = false)
    (ha : upU ⟨p + 1, by omega⟩ = true)
    (u : List (Fin (p + 2) × Fin (p + 2))) (v : List (Fin (q + 2) × Fin (q + 2)))
    (hu : ∀ x ∈ u, x.1 ≠ x.2) (hv : ∀ x ∈ v, x.1 ≠ x.2) :
    wordClass R up (u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
        v.map (Prod.map (sumLower p q) (sumLower p q))) =
      wordClass R upU u * wordClass R upL v := by
  -- the chords of the word on the sum have distinct ends
  have hW : ∀ x ∈ u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
      v.map (Prod.map (sumLower p q) (sumLower p q)), x.1 ≠ x.2 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact fun h => hu y hy (sumUpper_strictMono.injective h)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact fun h => hv y hy (sumLower_strictMono.injective h)
  -- the signs
  have hsign : wordSign up (u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
      v.map (Prod.map (sumLower p q) (sumLower p q))).get =
      wordSign upL v.get * wordSign upU u.get := by
    have h1 : ∀ x ∈ u, ((bif upU x.1 then 1 else -1) * (bif upU x.2 then 1 else -1) : ℤ) =
        (bif up (Prod.map (sumUpper p q) (sumUpper p q) x).1 then 1 else -1) *
          (bif up (Prod.map (sumUpper p q) (sumUpper p q) x).2 then 1 else -1) := fun x _ =>
      chordSign_congr _ _ _ x (hU x.1).symm (hU x.2).symm
    have h2 : ∀ x ∈ v, ((bif upL x.1 then 1 else -1) * (bif upL x.2 then 1 else -1) : ℤ) =
        (bif up (Prod.map (sumLower p q) (sumLower p q) x).1 then 1 else -1) *
          (bif up (Prod.map (sumLower p q) (sumLower p q) x).2 then 1 else -1) := fun x _ =>
      chordSign_congr _ _ _ x (hL x.1).symm (hL x.2).symm
    rw [wordSign_get, wordSign_get, wordSign_get, List.map_append, List.prod_append,
      List.map_map, List.map_map, List.map_congr_left h1, List.map_congr_left h2, mul_comm]
    rfl
  -- the classes
  obtain ⟨A, B, hAB1, hAB2⟩ := circleWord_sum up upU upL hU hL hd ha u v
  obtain ⟨cW, eW⟩ := reducedSpace_of_wordDiagram (R := R) up
    (u.map (Prod.map (sumUpper p q) (sumUpper p q)) ++
      v.map (Prod.map (sumLower p q) (sumLower p q))).get
    (fun j => hW _ (List.get_mem _ j)) hAB1
  obtain ⟨cZ, eZ⟩ := reducedSpace_of_wordDiagram (R := R) upL v.get
    (fun j => hv _ (List.get_mem _ j)) rfl
  obtain ⟨cO, eO⟩ := reducedSpace_of_wordDiagram (R := R) upU u.get
    (fun j => hu _ (List.get_mem _ j)) hAB2
  have hbil : ∀ (s₁ s₂ : ℤ) (x y : ReducedSpace R 1),
      ReducedSpace.connectedSum 0 (s₁ • x) (s₂ • y) =
        (s₁ * s₂) • ReducedSpace.connectedSum 0 x y := by
    intro s₁ s₂ x y
    rw [map_zsmul (ReducedSpace.connectedSum 0) s₁ x, LinearMap.smul_apply, map_zsmul,
      smul_smul]
  unfold wordClass
  rw [mul_comm, ReducedSpace.mul_eq_connectedSum, Int.cast_smul_eq_zsmul,
    Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hsign, eW, eZ, eO, hbil,
    ← Space.toReduced_connectedSum]
  refine congrArg _ (congrArg _ ?_)
  -- the Gauss word of the lower word, its chords renamed
  have hadd : ∀ a b : ℕ, u.length + a = u.length + b → a = b := fun a b h =>
    Nat.add_left_cancel h
  have e1 := Space.ofWords_map R (fun _ : Fin 1 => (circleWord upL v.get).map Fin.val)
    (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  have cZ' := cZ.map (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  simp only [List.map_map] at e1 cZ'
  -- the Gauss word of the upper word, read from its second part
  have cBA : IsCode (fun _ : Fin 1 => B ++ A) :=
    cO.of_isRotated fun _ => List.isRotated_append
  have e3 : Space.ofWords R (fun _ : Fin 1 => A ++ B) =
      Space.ofWords R (fun _ : Fin 1 => B ++ A) :=
    Space.ofWords_of_isRotated R fun _ => List.isRotated_append
  rw [← e1, e3, Space.ofWords_of_isCode R cZ', Space.ofWords_of_isCode R cBA,
    Space.connectedSum_of_mk]
  -- rotate the word of the sum and rename its letters
  set Zw : List ℕ := (circleWord upL v.get).map (fun j => u.length + j.val) with hZw
  have hrot : Space.ofWords R (fun _ : Fin 1 => A ++ Zw ++ B) =
      Space.ofWords R (fun _ : Fin 1 => Zw ++ B ++ A) :=
    Space.ofWords_of_isRotated R fun _ => by
      rw [List.append_assoc A Zw B]
      exact List.isRotated_append
  have hname : ∀ a b : ℕ,
      (if u.length ≤ a then 2 * a + 1 else 2 * a) =
        (if u.length ≤ b then 2 * b + 1 else 2 * b) → a = b := by
    intro a b h
    split_ifs at h <;> omega
  have hmap := Space.ofWords_map R (fun _ : Fin 1 => Zw ++ B ++ A)
    (fun a => if u.length ≤ a then 2 * a + 1 else 2 * a) (fun a _ b _ h => hname a b h)
  rw [hrot, ← hmap]
  refine congrArg _ (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  unfold sumWords spliceWords
  rw [prependAt_self, List.append_assoc, List.map_append]
  congr 1
  · refine List.map_congr_left fun a ha => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact if_pos (Nat.le_add_right _ _)
  · refine List.map_congr_left fun a ha => ?_
    have ha' : a ∈ A ++ B := by
      rw [List.mem_append] at ha ⊢
      exact ha.symm
    rw [← hAB2] at ha'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha'
    exact if_neg (not_le.2 j.2)

end Invariance

end Kontsevich
