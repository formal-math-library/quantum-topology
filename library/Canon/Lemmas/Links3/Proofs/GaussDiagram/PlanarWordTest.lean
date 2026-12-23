import Canon.Lemmas.Links3.Proofs.GaussDiagram.RealizableWord

/-!
# The test for planar Gauss words

The tabulation of the small knots has a fast test for planar signed Gauss words with at most sixteen
crossings, and it builds such words from a pairing of the positions. The test is the official notion
of a realizable Gauss diagram, and the words are official based Gauss diagrams.

## Main results

* `Published3.Links.SignedWord.planarWord_iff_isRealizable`: the test.
* `Published3.Links.SignedWord.eq_based_shadowWord_iff`: the words of pairings.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open VolumeConjecture.Expansion.SignedWord.KernelChecker

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord}

/-- The set of the visits of a valid word, as bits. -/
theorem bitsOf_word (h : W.Valid) : bitsOf W.word = 2 ^ (2 * W.size) - 1 :=
  Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 <| by
    rw [testBit_bitsOf, Nat.testBit_two_pow_sub_one, decide_eq_true_iff, h.mem_word_iff]

/-- The packed signs of a word. -/
theorem entry_signs (c : ℕ) :
    Nat.beq (entry (packed (W.signs.map bit)) c) 1 = W.signs.getD c false := by
  rw [entry_packed _ _ fun a ha => ?_, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  · rcases W.signs[c]? with _ | _ | _ <;> rfl
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact (bit_lt b).trans (by norm_num)

/-- A valid word passes the test for planarity exactly when it has no crossings, or at most sixteen
and its shadow passes the test for shadows. -/
theorem planarWord_iff (h : W.Valid) : planarWord W = true ↔
    W.size = 0 ∨ W.size ≤ 16 ∧ planarShadow W.pairing W.senses = true := by
  have hm : W.word.length = 2 * W.size := h.length_word
  have hp : W.pairing.length = 2 * W.size := (length_pairing W).trans hm
  have hP (hn : W.size ≤ 16) : image (fun x => entry (positions W.word 0)
      (cond (Nat.beq (Nat.mod x 2) 0) (Nat.add x 1) (Nat.sub x 1))) W.word = W.pairing := by
    rw [image_eq, pairing]
    refine List.map_congr_left fun x hx => ?_
    have hx := h.mem_word_iff.1 hx
    have e : cond (Nat.beq (Nat.mod x 2) 0) (Nat.add x 1) (Nat.sub x 1) =
        if x % 2 = 0 then x + 1 else x - 1 := by
      rw [KernelChecker.beq_eq_decide, Bool.cond_decide]
      rfl
    rw [e, entry_positions _ _ _ h.nodup (by omega), if_pos (h.mem_word_iff.2 ?_), Nat.zero_add]
    split_ifs <;> omega
  have hA : image (fun x => bit (sameBool
      (Nat.beq (entry (packed (image bit W.signs)) (Nat.div x 2)) 1)
        (Nat.beq (Nat.mod x 2) 1))) W.word =
      image (fun k => bit (sameBool (Nat.blt k (natAt W.pairing k))
        (boolAt W.senses (chordAt W.pairing k)))) (below (2 * W.size)) := by
    simp only [image_eq, below_eq]
    refine List.ext_getElem (by simpa using hm) fun k hk _ => ?_
    rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map, List.getElem_range, entry_signs, sameBool_eq,
      sameBool_eq, chordAt_eq, natAt_eq, boolAt_eq, blt_eq_decide, (agree_eq h hk).2,
      KernelChecker.beq_eq_decide, List.getD_eq_getElem _ _ hk]
    rfl
  have e1 : Nat.beq W.word.length (Nat.mul 2 W.signs.length) = true :=
    (KernelChecker.beq_eq_decide ..).trans (decide_eq_true hm)
  have e2 : Nat.beq (bitsOf W.word) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W.signs.length)) 1) =
      true :=
    (KernelChecker.beq_eq_decide ..).trans (decide_eq_true ((bitsOf_word h).trans
      (congrArg (· - 1) (Nat.one_shiftLeft _).symm)))
  have e3 : Nat.beq W.signs.length 0 = decide (W.size = 0) := KernelChecker.beq_eq_decide ..
  have e4 : Nat.ble (Nat.mul 2 W.signs.length) 32 = decide (W.size ≤ 16) :=
    (ble_eq_decide ..).trans (decide_eq_decide.2 (show 2 * W.size ≤ 32 ↔ W.size ≤ 16 by omega))
  simp only [planarWord, planarShadow, forceNat_eq, count_eq, hp]
  rw [e1, e2, e3, e4, hA, cond_true, cond_true, Bool.cond_true_left, Bool.or_eq_true,
    decide_eq_true_iff, Bool.cond_false_right, Bool.and_eq_true, decide_eq_true_iff]
  refine or_congr_right (and_congr_right fun hn => ?_)
  rw [hP hn]
  rfl

/-- **The test for planar words.**  A word passes the test exactly when it is valid, has at most
sixteen crossings and its based Gauss diagram is realizable. -/
theorem planarWord_iff_isRealizable :
    planarWord W = true ↔ ∃ h : W.Valid, W.size ≤ 16 ∧ (based h).IsRealizable := by
  constructor
  · intro hp
    have hW := isPlanarWord_of_planarWord hp
    refine ⟨hW.1, ?_, (isPlanarWord_iff_isRealizable hW.1).1 hW⟩
    obtain h | h := (planarWord_iff hW.1).1 hp
    exacts [h.trans_le (Nat.zero_le _), h.1]
  · rintro ⟨h, hn, hr⟩
    refine (planarWord_iff h).2 (((isPlanarWord_iff_isRealizable h).2 hr).2.imp_right fun hs => ?_)
    exact ⟨hn, (planarShadow_iff_isPlanarShadow h.isPairing hn).2 hs⟩

/-! ### Words of shadows -/

/-- Two based Gauss diagrams are equal if their points have the same partners, heads and signs. -/
theorem basedGaussDiagram_ext {D D' : BasedGaussDiagram} (h : D.arrows = D'.arrows)
    (h' : ∀ (i : Fin (2 * D.arrows)) (j : Fin (2 * D'.arrows)), (i : ℕ) = j →
      (D.partner i : ℕ) = D'.partner j ∧ D.isHead i = D'.isHead j ∧ D.sign i = D'.sign j) :
    D = D' := by
  obtain ⟨n, _, _, _, _, _, _⟩ := D
  obtain ⟨n', _, _, _, _, _, _⟩ := D'
  obtain rfl : n = n' := h
  exact BasedGaussDiagram.ext rfl (heq_of_eq (funext fun i => Fin.ext (h' i i rfl).1))
    (heq_of_eq (funext fun i => (h' i i rfl).2.1)) (heq_of_eq (funext fun i => (h' i i rfl).2.2))

/-- The entry of a valid word at a point of its based Gauss diagram. -/
theorem getD_visitAt (h : W.Valid) (i : Fin (2 * W.size)) :
    W.word.getD i 0 = visitCode (visitAt h i) := by
  have e := h.getD_position (visitAt h i)
  rwa [position_visitAt] at e

/-- The pairing of the positions of a valid word is that of the points of its based diagram. -/
theorem partner_based (h : W.Valid) (i : Fin (2 * W.size)) :
    ((based h).partner i : ℕ) = W.pairing.getD i 0 := by
  have hi (j : Fin (2 * W.size)) : (j : ℕ) < W.word.length := h.length_word.symm ▸ j.isLt
  refine (h.pairing_eq (hi ((visitAt h).symm (GaussDiagramB.endFlip _ (visitAt h i)))) (hi i)
    ?_).symm
  rw [getD_visitAt h, getD_visitAt h i, Equiv.apply_symm_apply, GaussDiagramB.endFlip_apply]
  obtain ⟨a, _ | _⟩ := visitAt h i <;> simp [visitCode, mate]

variable {n : ℕ} {p : List ℕ} {t o : List Bool}

/-- **Words of shadows.**  The word of a pairing `p` of the positions is the based Gauss diagram
with this pairing of its points.  The list `o` tells at each crossing whether the first visit is the
tail of the arrow, and the sign is positive where the lists `t` and `o` agree. -/
theorem eq_based_shadowWord_iff (hp : IsPairing n p) (ht : t.length = n) (ho : o.length = n)
    (h : (shadowWord p t o).Valid) (D : BasedGaussDiagram) :
    D = based h ↔ D.arrows = n ∧ ∀ i : Fin (2 * D.arrows), (D.partner i : ℕ) = p.getD i 0 ∧
      D.isHead i = (decide ((i : ℕ) < p.getD i 0) != o.getD (chordIndex p i) false) ∧
      D.sign i = if t.getD (chordIndex p i) false = o.getD (chordIndex p i) false then 1
        else -1 := by
  revert h
  rw [shadowWord_eq]
  intro h
  have hs : (ofShadow p t o).size = n := IsPairing.size_ofShadow ht ho
  have key (i : Fin (2 * (ofShadow p t o).size)) : ((based h).partner i : ℕ) = p.getD i 0 ∧
      (based h).isHead i = (decide ((i : ℕ) < p.getD i 0) != o.getD (chordIndex p i) false) ∧
      (based h).sign i = if t.getD (chordIndex p i) false = o.getD (chordIndex p i) false then 1
        else -1 := by
    have hi : (i : ℕ) < 2 * n := i.isLt.trans_eq (congrArg (2 * ·) hs)
    have hv := hp.word_ofShadow (t := t) (o := o) hi
    rw [getD_visitAt h i, visitCode_div_two, visitCode_mod_two] at hv
    have hc : ((visitAt h i).1 : ℕ) < n := (visitAt h i).1.isLt.trans_eq hs
    refine ⟨(partner_based h i).trans (by rw [hp.pairing_ofShadow ht ho]), ?_, ?_⟩
    · exact congrArg (!·) (Bool.eq_iff_iff.2 ((by simp : _ ↔ _).trans hv.2))
    · change (if (ofShadow p t o).signs[(visitAt h i).1] then 1 else -1) = _
      rw [← hv.1, List.getD_eq_getElem _ _ (ht ▸ hc), List.getD_eq_getElem _ _ (ho ▸ hc)]
      exact if_congr (by simp [ofShadow]) rfl rfl
  constructor
  · rintro rfl
    exact ⟨hs, key⟩
  · rintro ⟨ha, hD⟩
    refine basedGaussDiagram_ext (ha.trans hs.symm) fun i j hij => ?_
    obtain ⟨h1, h2, h3⟩ := hD i
    obtain ⟨h1', h2', h3'⟩ := key j
    rw [h1, h2, h3, hij]
    exact ⟨h1'.symm, h2'.symm, h3'.symm⟩

end Published3.Links.SignedWord
