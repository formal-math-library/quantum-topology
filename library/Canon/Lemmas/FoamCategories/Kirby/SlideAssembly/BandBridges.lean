/-
A turnback carried across a band, as planar words.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FingerPairs

/-!
# A turnback across a band

A turnback that leaves one bundle next to `m` inner caps and cups of a band, with `o` outer ones,
enters the other bundle through a bridge: nested turnbacks around the outer band and one cap or
cup at its middle.  The bridges of one outer cap less are saddles away, also the last, which is
the finger of the band.  At the start of the way a bridge straightens to the band around two
straight strands, the one of all outer caps to the band with the turnback of the first bundle
beside it, and at the end it is one saddle away from the band of one more, and is no band of the
same caps.  There are four cases, as the turnback is a cup or a cap, to the left or to the right.

## Main results

* `FoamCat.capsWordCups_bandWord`: a band cut into inner and outer caps and cups.
* `FoamCat.isApartPair_bridgeCap`, `FoamCat.isApartPair_bridgeCup`: bridges one outer cap apart.
* `FoamCat.wordMove_bridgeCap_left`, `FoamCat.wordMove_bridgeCap_right`,
  `FoamCat.wordMove_bridgeCup_left`, `FoamCat.wordMove_bridgeCup_right`: they straighten.
* `FoamCat.wordMove_turnedBand_left`, `FoamCat.wordMove_turnedBand_right`: the band with the
  turnback beside it.
* `FoamCat.isApartPair_bridgeCap_left_band`, `FoamCat.isApartPair_bridgeCap_right_band`,
  `FoamCat.isApartPair_bridgeCup_left_band`, `FoamCat.isApartPair_bridgeCup_right_band`: at the
  end of the way they are a saddle from the band of one more.
* `FoamCat.IsBandDiagram.ne_of_turn`: a turnback is no band.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n b c d e o m p : ℕ} {w : List PlanarPiece}

/-- A band is the outer band between the inner caps and cups. -/
theorem capsWordCups_bandWord (c o m : ℕ) :
    capsWordCups (c + o) (c + o) m (bandWord c o) = bandWord c (o + m) := by
  induction m with
  | zero => simp [capsWordCups, nestedCaps, nestedCups]
  | succ m ih =>
    rw [← Nat.add_assoc o m 1, bandWord_succ c (o + m), ← ih]
    simp [capsWordCups, nestedCaps_succ, nestedCups_succ, List.append_assoc, Nat.add_assoc]

/-! ### Pieces into nested turnbacks -/

/-- A cup below a word in nested turnbacks goes inside, from the left. -/
theorem wordMove_cup_capsWordCups_left (h : c + 2 * m ≤ n) :
    WordMove n (.cup c :: capsWordCups (c + 2) e m w) (capsWordCups c e m (.cup c :: w)) := by
  simpa [capsWordCups, ins, outs, List.append_assoc] using
    (wordMove_caps_pass_left (c := c) (n := n) (m := m) (.cup c) rfl
      (by simpa [ins] using h)).append
      (w ++ (nestedCups m).map (PlanarPiece.move e))

/-- A cup below a word in nested turnbacks goes inside, from the right. -/
theorem wordMove_cup_capsWordCups_right (h : c + 2 * m ≤ n) :
    WordMove n (.cup (c + 2 * m) :: capsWordCups c e m w) (capsWordCups c e m (.cup c :: w)) := by
  simpa [capsWordCups, List.append_assoc] using
    (wordMove_caps_pass_right (c := c) (n := n) (m := m) (.cup 0)
      (by simpa [place, ins] using h)).symm.append (w ++ (nestedCups m).map (PlanarPiece.move e))

/-- A cap above a word in nested turnbacks goes inside, from the left. -/
theorem wordMove_capsWordCups_cap_left (hw : IsPlanarWord n b w) (hd : d ≤ n) (hc : c + 2 ≤ b) :
    WordMove (n + 2 * m) (capsWordCups d (c + 2) m w ++ [.cap c])
      (capsWordCups d c m (w ++ [.cap c])) := by
  have hm := (wordMove_cups_pass_left (c := c) (n := b) (m := m) (.cap c) rfl
    (by simpa [ins] using hc)).symm
  have := WordMove.append_left (n := n + 2 * m)
    (u := (nestedCaps m).map (PlanarPiece.move d) ++ w)
    (fits_append.2 ⟨fits_map_move_nestedCaps (by omega), by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact hw.fits⟩)
    (by
      rw [wordAfter_append, wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel, hw.after]
      exact hm)
  simpa [capsWordCups, ins, outs] using this

/-- A cap above a word in nested turnbacks goes inside, from the right. -/
theorem wordMove_capsWordCups_cap_right (hw : IsPlanarWord n b w) (hd : d ≤ n) (hc : c + 2 ≤ b) :
    WordMove (n + 2 * m) (capsWordCups d c m w ++ [.cap (c + 2 * m)])
      (capsWordCups d c m (w ++ [.cap c])) := by
  have hm := wordMove_cups_pass_right (c := c) (n := b) (m := m) (.cap 0)
    (by simpa [place, ins] using hc)
  have := WordMove.append_left (n := n + 2 * m)
    (u := (nestedCaps m).map (PlanarPiece.move d) ++ w)
    (fits_append.2 ⟨fits_map_move_nestedCaps (by omega), by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact hw.fits⟩)
    (by
      rw [wordAfter_append, wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel, hw.after]
      exact hm)
  simpa [capsWordCups] using this

/-! ### Bridges -/

/-- A zigzag in front of a word. -/
theorem wordMove_zigzag_cons {i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) (hj : j ≤ n)
    (w : List PlanarPiece) : WordMove n (.cup j :: .cap i :: w) w :=
  (WordMove.zigzag hij hi hj).append w

/-- A zigzag behind a word. -/
theorem wordMove_zigzag_snoc {i j : ℕ} (hw : IsPlanarWord n b w) (hij : j + 1 = i ∨ i + 1 = j)
    (hi : i ≤ b) (hj : j ≤ b) : WordMove n (w ++ [.cup j, .cap i]) w := by
  simpa using WordMove.append_left hw.fits
    (show WordMove (wordAfter n w) [.cup j, .cap i] [] by
      rw [hw.after]; exact WordMove.zigzag hij hi hj)

variable (k) in
/-- **Bridges of a cap** with one outer cap and cup more are a saddle apart. -/
theorem isApartPair_bridgeCap [Nontrivial k] (h : c + 2 * (o + 1) ≤ n) (hd : d ≤ n + 2)
    (he : e ≤ n) (hp : p ≤ n) :
    IsApartPair k (n + 2 + 2 * m) (n + 2 * m) (capsWordCups d e m (.cap p :: bandWord (c + 1) o))
      (capsWordCups d e m (.cap p :: bandWord c (o + 1))) (-1) :=
  ((isApartPair_bandWord k h).consCap hp).nest hd he

variable (k) in
/-- **Bridges of a cup** with one outer cap and cup more are a saddle apart. -/
theorem isApartPair_bridgeCup [Nontrivial k] (h : c + 2 * (o + 1) ≤ n) (hd : d ≤ n)
    (he : e ≤ n + 2) (hp : p ≤ n) :
    IsApartPair k (n + 2 * m) (n + 2 + 2 * m) (capsWordCups d e m (bandWord (c + 1) o ++ [.cup p]))
      (capsWordCups d e m (bandWord c (o + 1) ++ [.cup p])) (-1) :=
  ((isApartPair_bandWord k h).snocCup hp).nest hd he

/-- The outer band with a cup beside its middle. -/
theorem isPlanarWord_bandWord_cup (h : c + 2 * o ≤ n) (hp : p ≤ n) :
    IsPlanarWord n (n + 2) (bandWord c o ++ [.cup p]) :=
  (isPlanarWord_bandWord h).append
    ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩

/-- **A bridge of a cap straightens**, the turnback to its left. -/
theorem wordMove_bridgeCap_left {q : ℕ} (hq : c + o = q + 1) (h : c + 2 * o ≤ n) :
    WordMove (n + 2 * m) (.cup q :: capsWordCups (q + 2) q m (.cap (q + 1) :: bandWord c o))
      (capsWordCups q q m (bandWord c o)) :=
  (wordMove_cup_capsWordCups_left (by omega)).trans
    (WordMove.capsWordCups_congr (wordMove_zigzag_cons (Or.inl rfl) (by omega) (by omega) _)
      (by omega))

/-- **A bridge of a cap straightens**, the turnback to its right. -/
theorem wordMove_bridgeCap_right (hn : c + o + 1 ≤ n) :
    WordMove (n + 2 * m)
      (.cup (c + o + 1 + 2 * m) ::
        capsWordCups (c + o + 1) (c + o + 1) m (.cap (c + o) :: bandWord c o))
      (capsWordCups (c + o + 1) (c + o + 1) m (bandWord c o)) :=
  (wordMove_cup_capsWordCups_right (by omega)).trans
    (WordMove.capsWordCups_congr (wordMove_zigzag_cons (Or.inr rfl) (by omega) (by omega) _)
      (by omega))

/-- **A bridge of a cup straightens**, the turnback to its left. -/
theorem wordMove_bridgeCup_left {q : ℕ} (hq : c + o = q + 1) (h : c + 2 * o ≤ n) :
    WordMove (n + 2 * m)
      (capsWordCups q (q + 2) m (bandWord c o ++ [.cup (q + 1)]) ++ [.cap q])
      (capsWordCups q q m (bandWord c o)) :=
  (wordMove_capsWordCups_cap_left (isPlanarWord_bandWord_cup h (by omega)) (by omega)
    (by omega)).trans
    (WordMove.capsWordCups_congr (by
      simpa using wordMove_zigzag_snoc (isPlanarWord_bandWord h) (j := q + 1) (i := q)
        (Or.inr rfl) (by omega) (by omega)) (by omega))

/-- **A bridge of a cup straightens**, the turnback to its right. -/
theorem wordMove_bridgeCup_right (h : c + 2 * o ≤ n) (hn : c + o + 1 ≤ n) :
    WordMove (n + 2 * m)
      (capsWordCups (c + o + 1) (c + o + 1) m (bandWord c o ++ [.cup (c + o)]) ++
        [.cap (c + o + 1 + 2 * m)])
      (capsWordCups (c + o + 1) (c + o + 1) m (bandWord c o)) :=
  (wordMove_capsWordCups_cap_right (isPlanarWord_bandWord_cup h (by omega)) (by omega)
    (by omega)).trans
    (WordMove.capsWordCups_congr (by
      simpa using wordMove_zigzag_snoc (isPlanarWord_bandWord h) (j := c + o) (i := c + o + 1)
        (Or.inl rfl) (by omega) (by omega)) (by omega))

/-- **The band with a turnback to its left**: the band of the rest, between the turnback. -/
theorem wordMove_turnedBand_left (h : c + 2 * o ≤ n) :
    WordMove (n + 2 + 2 * m) (.cap (c + o) :: bandWord c (o + m) ++ [.cup (c + o)])
      (capsWordCups (c + o + 2) (c + o + 2) m (bandWord c (o + 1))) := by
  have pb := isPlanarWord_bandWord h
  rw [← capsWordCups_bandWord c o m, List.cons_append]
  have hf : PlanarPiece.place (.cap (c + o)) + ins (.cap (c + o)) ≤ n + 2 + 2 * m := by
    simp [place, ins]; omega
  have h₁ := wordMove_capsWordCups_cup_left (m := m) (c := c + o) (d := c + o) pb
    (by omega) (by omega)
  have h₂ := WordMove.cons (n := n + 2 + 2 * m) (.cap (c + o)) hf
    (w := capsWordCups (c + o) (c + o) m (bandWord c o) ++ [.cup (c + o)])
    (by simpa [PlanarPiece.after, show n + 2 + 2 * m - 2 = n + 2 * m by omega] using h₁)
  refine h₂.trans ((wordMove_cap_capsWordCups_left (by omega)).trans (.of_eq ?_))
  simp [bandWord_succ, Nat.add_assoc]

/-- **The band with a turnback to its right.** -/
theorem wordMove_turnedBand_right (h : c + 2 * o ≤ n) :
    WordMove (n + 2 + 2 * m)
      (.cap (c + o + 2 * m) :: bandWord c (o + m) ++ [.cup (c + o + 2 * m)])
      (capsWordCups (c + o) (c + o) m (bandWord c (o + 1))) := by
  have pb := isPlanarWord_bandWord h
  rw [← capsWordCups_bandWord c o m, List.cons_append]
  have hf : PlanarPiece.place (.cap (c + o + 2 * m)) + ins (.cap (c + o + 2 * m)) ≤
      n + 2 + 2 * m := by
    simp [place, ins]; omega
  have h₁ := wordMove_capsWordCups_cup_right (m := m) (c := c + o) (d := c + o) pb
    (by omega) (by omega)
  have h₂ := WordMove.cons (n := n + 2 + 2 * m) (.cap (c + o + 2 * m)) hf
    (w := capsWordCups (c + o) (c + o) m (bandWord c o) ++ [.cup (c + o + 2 * m)])
    (by simpa [PlanarPiece.after, show n + 2 + 2 * m - 2 = n + 2 * m by omega] using h₁)
  refine h₂.trans ((wordMove_cap_capsWordCups_right (by omega)).trans (.of_eq ?_))
  simp [bandWord_succ]

/-! ### The ends of the way -/

variable [Nontrivial k]

/-- A turnback at the middle of a band is the turnback beside it. -/
theorem isApartPair_capShift {i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) (hj : j ≤ n)
    (hw : IsPlanarWord n b w) (hc : IsCapsCups n w) :
    IsApartPair k (n + 2) b (.cap i :: w) (.cap j :: w) (-1) := by
  have ok : ∀ {a : ℕ}, a ≤ n → IsPlanarWord (n + 2) b (.cap a :: w) ∧
      IsCapsCups (n + 2) (.cap a :: w) := fun {a} ha => by
    refine ⟨IsPlanarWord.append (m := n) (v := [.cap a]) ⟨⟨by simp [place, ins]; omega, trivial⟩,
      rfl, by simp [wordAfter, PlanarPiece.after]⟩ hw, IsCapsCups.prepend (u := [.cap a])
        (movesToCaps_of_forall (by simp) ⟨by simp [place, ins]; omega, trivial⟩) ?_⟩
    simpa [wordAfter, PlanarPiece.after] using hc
  refine IsApartPair.ofSaddleBelow (j := j) hj (ok hi).1 (ok hi).2 ?_ (ok hj).2
  exact (WordMove.cons (n := n + 2) (.cap j) (by simp [place, ins]; omega)
    (by simpa [PlanarPiece.after] using wordMove_zigzag_cons (n := n) hij hi hj w)).symm

/-- A turnback at the middle of a band above is the turnback beside it. -/
theorem isApartPair_cupShift {i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ b) (hj : j ≤ b)
    (hw : IsPlanarWord n b w) (hc : IsCapsCups n w) :
    IsApartPair k n (b + 2) (w ++ [.cup i]) (w ++ [.cup j]) (-1) := by
  have ok : ∀ {a : ℕ}, a ≤ b → IsPlanarWord n (b + 2) (w ++ [.cup a]) ∧
      IsCapsCups n (w ++ [.cup a]) := fun {a} ha =>
    ⟨hw.append ⟨⟨by simpa [place, ins] using ha, trivial⟩, rfl,
      by simp [wordAfter, PlanarPiece.after]⟩, hc.append (hw.after.symm ▸
        movesToCups_of_forall (by simp) ⟨by simpa [place, ins] using ha, trivial⟩)⟩
  refine IsApartPair.ofSaddleAbove (j := j) hj (ok hi).1 (ok hi).2 ?_ (ok hj).2
  simpa [List.append_assoc] using
    ((wordMove_zigzag_snoc hw (i := j) (j := i) hij.symm hj hi).append [.cup j]).symm

/-- The band of one more, cut at its middle. -/
theorem bandWord_succ_add (c o m : ℕ) :
    capsWordCups (c + o + 1) (c + o + 1) m (.cap (c + o) :: (bandWord c o ++ [.cup (c + o)])) =
      bandWord c (o + 1 + m) := by
  rw [← capsWordCups_bandWord c (o + 1) m, bandWord_succ, Nat.add_assoc c o 1]

/-- The band with a cup beside its middle is caps and cups. -/
theorem isCapsCups_bandWord_cup (h : c + 2 * o ≤ n) (hp : p ≤ n) :
    IsCapsCups n (bandWord c o ++ [.cup p]) :=
  (isCapsCups_bandWord h).append ((isPlanarWord_bandWord h).after.symm ▸
    movesToCups_of_forall (by simp) ⟨by simpa [place, ins] using hp, trivial⟩)

/-- The band with a cap beside its middle is caps and cups. -/
theorem isCapsCups_cap_bandWord (h : c + 2 * o ≤ n) (hp : p ≤ n) :
    IsPlanarWord (n + 2) n (.cap p :: bandWord c o) ∧
      IsCapsCups (n + 2) (.cap p :: bandWord c o) := by
  refine ⟨IsPlanarWord.append (v := [.cap p]) ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl,
    by simp [wordAfter, PlanarPiece.after]⟩ (isPlanarWord_bandWord h),
    IsCapsCups.prepend (u := [.cap p]) (movesToCaps_of_forall (by simp)
      ⟨by simp [place, ins]; omega, trivial⟩) ?_⟩
  simp only [wordAfter, PlanarPiece.after, Nat.add_sub_cancel]
  exact isCapsCups_bandWord h

variable (k) in
/-- **A bridge of a cup to the left at the end** and the band of one more. -/
theorem isApartPair_bridgeCup_left_band {q : ℕ} (hq : c + o = q + 1) (h : c + 2 * o ≤ n) :
    IsApartPair k (n + 2 + 2 * m) (n + 2 + 2 * m)
      (.cap q :: capsWordCups q (q + 2) m (bandWord c o ++ [.cup (q + 1)]))
      (bandWord c (o + 1 + m)) (-1) := by
  have hp := (isApartPair_capShift (k := k) (i := q) (j := c + o) (Or.inr hq.symm) (by omega)
    (by omega) (isPlanarWord_bandWord_cup (p := c + o) h (by omega))
    (isCapsCups_bandWord_cup h (by omega))).nest (d := q + 2) (e := q + 2) (m := m) (by omega)
    (by omega)
  have e₂ := bandWord_succ_add c o m
  rw [hq] at hp e₂
  rw [← e₂]
  exact hp.ofWordMove (wordMove_cap_capsWordCups_left (by omega)) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, (isPlanarWord_bandWord h).crossings,
      PlanarPiece.crossings])
    hp.planar₁.crossings

variable (k) in
/-- **A bridge of a cup to the right at the end** and the band of one more. -/
theorem isApartPair_bridgeCup_right_band (h : c + 2 * o ≤ n) (hn : c + o + 1 ≤ n) :
    IsApartPair k (n + 2 + 2 * m) (n + 2 + 2 * m)
      (.cap (c + o + 1 + 2 * m) ::
        capsWordCups (c + o + 1) (c + o + 1) m (bandWord c o ++ [.cup (c + o)]))
      (bandWord c (o + 1 + m)) (-1) := by
  have hp := (isApartPair_capShift (k := k) (i := c + o + 1) (j := c + o) (Or.inl rfl) hn
    (by omega) (isPlanarWord_bandWord_cup (p := c + o) h (by omega))
    (isCapsCups_bandWord_cup h (by omega))).nest (d := c + o + 1) (e := c + o + 1) (m := m)
    (by omega) (by omega)
  rw [← bandWord_succ_add c o m]
  exact hp.ofWordMove (wordMove_cap_capsWordCups_right (by omega)) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, (isPlanarWord_bandWord h).crossings,
      PlanarPiece.crossings])
    hp.planar₁.crossings

variable (k) in
/-- **A bridge of a cap to the left at the end** and the band of one more. -/
theorem isApartPair_bridgeCap_left_band {q : ℕ} (hq : c + o = q + 1) (h : c + 2 * o ≤ n) :
    IsApartPair k (n + 2 + 2 * m) (n + 2 + 2 * m)
      (capsWordCups (q + 2) q m (.cap (q + 1) :: bandWord c o) ++ [.cup q])
      (bandWord c (o + 1 + m)) (-1) := by
  obtain ⟨pw, cw⟩ := isCapsCups_cap_bandWord (p := c + o) h (by omega)
  have hp := (isApartPair_cupShift (k := k) (i := q) (j := c + o) (Or.inr hq.symm) (by omega)
    (by omega) pw cw).nest (d := q + 2) (e := q + 2) (m := m) (by omega) (by omega)
  have e₂ := bandWord_succ_add c o m
  rw [hq] at hp e₂ pw
  rw [← e₂]
  exact hp.ofWordMove (wordMove_capsWordCups_cup_left pw (by omega) (by omega)) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, (isPlanarWord_bandWord h).crossings,
      PlanarPiece.crossings])
    hp.planar₁.crossings

variable (k) in
/-- **A bridge of a cap to the right at the end** and the band of one more. -/
theorem isApartPair_bridgeCap_right_band (h : c + 2 * o ≤ n) (hn : c + o + 1 ≤ n) :
    IsApartPair k (n + 2 + 2 * m) (n + 2 + 2 * m)
      (capsWordCups (c + o + 1) (c + o + 1) m (.cap (c + o) :: bandWord c o) ++
        [.cup (c + o + 1 + 2 * m)])
      (bandWord c (o + 1 + m)) (-1) := by
  obtain ⟨pw, cw⟩ := isCapsCups_cap_bandWord (p := c + o) h (by omega)
  have hp := (isApartPair_cupShift (k := k) (i := c + o + 1) (j := c + o) (Or.inl rfl) hn
    (by omega) pw cw).nest (d := c + o + 1) (e := c + o + 1) (m := m) (by omega) (by omega)
  rw [← bandWord_succ_add c o m]
  exact hp.ofWordMove (wordMove_capsWordCups_cup_right pw (by omega) (by omega)) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, (isPlanarWord_bandWord h).crossings,
      PlanarPiece.crossings])
    hp.planar₁.crossings

omit [Nontrivial k] in
/-- **A turnback is no band**, unless it is the innermost of the band. -/
theorem IsBandDiagram.ne_of_turn {D D' : Diagram n n} {c' m' x : ℕ} (hD' : IsBandDiagram c' m' D')
    (hx : x + 1 < n)
    (h : D.1 (Sum.inl ⟨x, by omega⟩) = Sum.inl ⟨x + 1, hx⟩ ∨
      D.1 (Sum.inr ⟨x, by omega⟩) = Sum.inr ⟨x + 1, hx⟩)
    (hmid : x + 1 ≠ c' + m') (hn : c' + 2 * m' ≤ n) : D ≠ D' := by
  rintro rfl
  by_cases hb : c' ≤ x ∧ x < c' + 2 * m'
  · obtain ⟨y, hy, hy'⟩ : ∃ y : Fin n, c' ≤ (y : ℕ) ∧ x + y + 1 = 2 * (c' + m') :=
      ⟨⟨2 * (c' + m') - 1 - x, by omega⟩, by simp only; omega, by simp only; omega⟩
    rcases h with h | h
    · rw [hD'.bottom ⟨x, by omega⟩ y hb.1 hy hy', Sum.inl.injEq, Fin.ext_iff] at h
      simp only at h
      omega
    · rw [hD'.top ⟨x, by omega⟩ y hb.1 hy hy', Sum.inr.injEq, Fin.ext_iff] at h
      simp only at h
      omega
  · have e := hD'.straight ⟨x, by omega⟩ (by simp only; omega)
    rcases h with h | h
    · exact Sum.inr_ne_inl (e.symm.trans h)
    · have := congrArg D.1 e
      rw [D.2.1, h] at this
      exact Sum.inl_ne_inr this

end FoamCat

end
