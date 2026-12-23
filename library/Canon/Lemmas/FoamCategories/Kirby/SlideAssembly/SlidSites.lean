/-
The words of a turnback of the slid component, at a site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidWords
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelSquares

/-!
# A turnback of the slid component at a site

At a site with `w + 2` parallels beside those of the component the bridges and the bands with a
turnback in them are words on the two bundles and on the strands of the level.  At the start of the
way of the component a bridge has the smoothing of the band with the turnback in it, at the end it
is a saddle away from the band of one more and differs from that of the same caps.

## Main results

* `FoamCat.TangleMarking.IsBandSite.isApartPair_siteBridge`,
  `FoamCat.TangleMarking.IsBandSite.isApartPair_ring_siteBridge`,
  `FoamCat.TangleMarking.IsBandSite.isApartPair_siteContinued`: the pairs at the site.
* `FoamCat.TangleMarking.IsBandSite.exists_smoothings_slidTurn`,
  `FoamCat.TangleMarking.IsBandSite.exists_smoothing_start`,
  `FoamCat.TangleMarking.IsBandSite.exists_smoothings_end`,
  `FoamCat.TangleMarking.IsBandSite.exists_smoothings_continued`: the smoothings.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n o S : ℕ} {β β₁ x y : List PlanarPiece} {δ : ℤ}

/-- Moves among further straight strands. -/
theorem wordMove_amongStraight (hm : WordMove n x y) (h : o + n ≤ S) :
    WordMove S (x.map (move o)) (y.map (move o)) := by
  obtain ⟨d, rfl⟩ : ∃ d, S = o + (n + d) := ⟨S - (o + n), by omega⟩
  exact (hm.pad d).move o

/-- A planar word among further straight strands. -/
theorem IsPlanarWord.amongStraight (hx : IsPlanarWord n n x) (h : o + n ≤ S) :
    IsPlanarWord S S (x.map (move o)) := by
  obtain ⟨d, rfl⟩ : ∃ d, S = o + (n + d) := ⟨S - (o + n), by omega⟩
  exact ⟨(hx.fits.pad d).move o, by rw [wordCrossings_move]; exact hx.crossings,
    by rw [(hx.fits.pad d).wordAfter_move, hx.fits.wordAfter_pad, hx.after]⟩

/-- **The smoothings of a pair among further straight strands.** -/
theorem IsApartPair.exists_smoothings_amongStraight (hp : IsApartPair k n n β β₁ δ)
    (h : o + n ≤ S) :
    ∃ D D' : Diagram S S, HasSmoothing k S (β.map (move o)) D 0 ∧
      HasSmoothing k S (β₁.map (move o)) D' 0 ∧ IsApart δ D 0 D' 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, S = o + (n + d) := ⟨S - (o + n), by omega⟩
  have ex : ∀ {z : List PlanarPiece}, IsPlanarWord n n z → IsCapsCups n z →
      ∃ D : Diagram (o + (n + d)) (o + (n + d)), HasSmoothing k _ (z.map (move o)) D 0 := by
    intro z pz cz
    obtain ⟨b', D, hD⟩ := (cz.amongStraight o d).exists_hasSmoothing k
    obtain rfl : b' = o + (n + d) :=
      hD.wordAfter_eq.symm.trans (pz.amongStraight (S := o + (n + d)) (by omega)).after
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := ex hp.planar hp.capsCups
  obtain ⟨D', hD'⟩ := ex hp.planar₁ hp.capsCups₁
  exact ⟨D, D', hD, hD', hp.apart o d hD hD'⟩

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ w j : ℕ} {left : Bool} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some (w + 2))
  (hl : decide ((M.point i).2 = P₀) = left)

include h hw hl

/-- The turnback of the component stands next to the band of `j` caps. -/
theorem markPlace_slid (ha : a = M.ringPlace i P₀ j 0 (m i - j)) (hj : j ≤ m i) :
    M.markOffset m i P₀ + (if M.runsUp (M.point i) then a else m i - a) =
      if left then m i - j else w + 2 + j := by
  obtain ⟨-, hp⟩ := h.ringPlace_spec hw (j := j) (a := 0) (b := m i - j)
  rw [show 0 + (m i - j) + j = m i by omega, Function.update_eq_self, ← ha, Nat.add_zero] at hp
  rw [hp, ← hl]
  simp

omit hl in
/-- **The two bundles**, and their room on the strands of the level at both ends of the way. -/
theorem slidWidths :
    h.siteWidth = m i + w + 2 + (if M.runsUp (M.point i) then 0 else 2) ∧
      h.siteWidth' = m i + w + 2 + (if M.runsUp (M.point i) then 2 else 0) ∧
      M.siteOffset m i P₀ + (m i + w + 2) ≤ M.siteStrands m i ∧
      M.siteOffset (Function.update m i (m i + 2)) i P₀ + (m i + w + 4) ≤
        M.siteStrands (Function.update m i (m i + 2)) i := by
  obtain ⟨n, e₁, e₂, -, en⟩ := h.exists_siteWidth
  obtain ⟨-, eb⟩ := h.bundles_colour hw (m i)
  rw [Function.update_eq_self] at eb
  have h₀ := h.offset_add_le hw (m i)
  rw [Function.update_eq_self] at h₀
  have h₂ := h.offset_add_le hw (m i + 2)
  exact ⟨by omega, by omega, by omega, by omega⟩

variable (k) [Nontrivial k]

omit hl in
/-- Bridges of one outer cap more are a saddle apart at the site. -/
theorem isApartPair_siteBridge (hN : j + o ≤ m i) (ho : j + o ≤ w) :
    IsApartPair k h.siteWidth h.siteWidth'
      (slidBridge left (M.runsUp (M.point i)) (m i) w j o)
      (slidBridge left (M.runsUp (M.point i)) (m i) w j (o + 1)) (-1) := by
  obtain ⟨e₁, e₂, -, -⟩ := h.slidWidths hw
  rw [e₁, e₂]
  exact isApartPair_slidBridge k left _ hN ho

/-- The ring beside the band and the bridge of no outer cap are a saddle apart at the site. -/
theorem isApartPair_ring_siteBridge (ha : a = M.ringPlace i P₀ j 0 (m i - j)) (hN : j ≤ m i)
    (hj : j ≤ w) :
    IsApartPair k h.siteWidth h.siteWidth'
      (M.ringWord m i a P₀ (M.levelBand i P₀ (m i) (w + 2) j))
      (slidBridge left (M.runsUp (M.point i)) (m i) w j 0) (-1) := by
  obtain ⟨e₁, e₂, -, -⟩ := h.slidWidths hw
  have eq := h.markPlace_slid hw hl ha hN
  have eb : M.levelBand i P₀ (m i) (w + 2) j =
      bandWord (if left then m i - j else w + 2 - j) j := by
    rw [levelBand, if_pos ⟨hN, by omega⟩, bandStart, ← hl]
    simp
  rw [e₁, e₂, eb, ringWord]
  have := isApartPair_ring_slidBridge k left (M.runsUp (M.point i)) hN hj
  cases hu : M.runsUp (M.point i) <;> simp only [hu, Bool.false_eq_true, if_false, if_true]
    at this eq ⊢ <;> rwa [eq]

omit hl in
/-- The band of all caps continued and the bridge of all outer caps are a saddle apart at the
site. -/
theorem isApartPair_siteContinued (hN : w ≤ m i) (hj : j ≤ w) :
    IsApartPair k h.siteWidth h.siteWidth'
      (slidContinued left (M.runsUp (M.point i)) (m i) w j)
      (slidBridge left (M.runsUp (M.point i)) (m i) w j (w - j)) (-1) := by
  obtain ⟨e₁, e₂, -, -⟩ := h.slidWidths hw
  rw [e₁, e₂]
  exact isApartPair_slidContinued k left _ hN hj

omit hl in
/-- The bands with a turnback in them fit at the site. -/
theorem isSiteWord_slidTurn (hN : j ≤ m i) (hj : j ≤ w) (hoN : j + o ≤ m i + 1)
    (ho : j + o ≤ w + 1) : M.IsSiteWord m i P₀ (slidTurn left (m i) w j o) := by
  obtain ⟨-, -, hs, -⟩ := h.slidWidths hw
  refine IsPlanarWord.amongStraight (n := m i + w + 2) ?_ hs
  rcases Nat.eq_zero_or_pos o with rfl | ho₀
  · rw [slidTurn_zero]
    exact isPlanarWord_bandWord (by split_ifs <;> omega)
  · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    refine IsPlanarWord.of_wordMove ?_ (wordMove_turned_slidTurn left (by omega) (by omega)).symm
      ?_
    · exact (isCapsCups_turn (n := m i + w) (by split_ifs <;> omega) (by split_ifs <;> omega)).1
    · simp [slidTurn, wordCrossings_capsWordCups, bandWord, wordCrossings_move,
        wordCrossings_of_caps (forall_cap_nestedCaps _),
        wordCrossings_of_cups (forall_cup_nestedCups _)]

omit hl in
/-- **Bands with the turnback in them, one outer cap more**: their smoothings. -/
theorem exists_smoothings_slidTurn (hoN : j + o ≤ m i) (ho : j + o ≤ w) :
    ∃ D D' : Diagram (M.siteStrands m i) (M.siteStrands m i),
      HasSmoothing k _ ((slidTurn left (m i) w j o).map (move (M.siteOffset m i P₀))) D 0 ∧
      HasSmoothing k _ ((slidTurn left (m i) w j (o + 1)).map
        (move (M.siteOffset m i P₀))) D' 0 ∧ IsApart (-1) D 0 D' 0 :=
  (isApartPair_slidTurn k left hoN ho).exists_smoothings_amongStraight
    (h.slidWidths hw).2.2.1

/-- **At the start of the way a bridge is the band with the turnback in it.** -/
theorem exists_smoothing_start (ha : a = M.ringPlace i P₀ j 0 (m i - j)) (hN : j ≤ m i)
    (hj : j ≤ w) (hoN : j + o ≤ m i + 1) (ho : j + o ≤ w + 1) :
    ∃ D : Diagram (M.siteStrands m i) (M.siteStrands m i),
      HasSmoothing k _ ((slidTurn left (m i) w j o).map (move (M.siteOffset m i P₀))) D 0 ∧
      HasSmoothing k _ ((M.startWord m i a P₀
        (slidBridge left (M.runsUp (M.point i)) (m i) w j o)).map
          (move (M.siteOffset m i P₀))) D 0 := by
  obtain ⟨-, -, hs, -⟩ := h.slidWidths hw
  have eq := h.markPlace_slid hw hl ha hN
  obtain ⟨D, hD⟩ : ∃ D : Diagram (M.siteStrands m i) (M.siteStrands m i),
      HasSmoothing k _ ((slidTurn left (m i) w j o).map (move (M.siteOffset m i P₀))) D 0 := by
    rcases Nat.eq_zero_or_pos o with rfl | ho₀
    · rw [slidTurn_zero, map_move_bandWord]
      obtain ⟨D, hD, -⟩ := exists_hasSmoothing_bandWord k
        (n := M.siteStrands m i) (m := j)
        (c := M.siteOffset m i P₀ + if left then m i - j else w + 2 - j) (by split_ifs <;> omega)
      exact ⟨D, hD⟩
    · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
      obtain ⟨-, D, -, hD, -⟩ := h.exists_smoothings_slidTurn k hw (j := j) (o := o) (by omega)
        (by omega)
      exact ⟨D, hD⟩
  refine ⟨D, hD, hD.of_wordMove (wordMove_amongStraight ?_ hs) ?_⟩
  · rw [startWord]
    have := wordMove_start_slidBridge left (M.runsUp (M.point i)) hN hj hoN ho
    cases hu : M.runsUp (M.point i) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true] at this eq ⊢ <;> rwa [eq]
  · rw [startWord]
    have hb : wordCrossings (slidBridge left (M.runsUp (M.point i)) (m i) w j o) = 0 := by
      cases left <;> cases M.runsUp (M.point i) <;>
        simp [slidBridge, wordCrossings_capsWordCups, bandWord, PlanarPiece.crossings,
          wordCrossings_move, wordCrossings_of_caps (forall_cap_nestedCaps _),
          wordCrossings_of_cups (forall_cup_nestedCups _)]
    cases hu : M.runsUp (M.point i) <;> simp only [hu] at hb <;>
      simp [wordCrossings_move, hb, PlanarPiece.crossings]

/-- **At the end of the way a bridge is a saddle from the band of one more**, and it is no band of
the same caps. -/
theorem exists_smoothings_end (ha : a = M.ringPlace i P₀ j 0 (m i - j)) (hN : j ≤ m i)
    (hj : j ≤ w) (hoN : j + o ≤ m i + 1) (ho : j + o ≤ w + 1) :
    let m₂ := Function.update m i (m i + 2)
    ∃ D Db : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i),
      HasSmoothing k _ ((M.endWord m i a P₀
        (slidBridge left (M.runsUp (M.point i)) (m i) w j o)).map
          (move (M.siteOffset m₂ i P₀))) D 0 ∧
      HasSmoothing k _ ((M.levelBand i P₀ (m i + 2) (w + 2) (j + o + 1)).map
        (move (M.siteOffset m₂ i P₀))) Db 0 ∧
      IsApart (-1) D 0 Db 0 ∧
      ∀ {Dt}, HasSmoothing k _ ((M.levelBand i P₀ (m i + 2) (w + 2) (j + o)).map
        (move (M.siteOffset m₂ i P₀))) Dt 0 → D ≠ Dt := by
  intro m₂
  obtain ⟨-, -, -, hs⟩ := h.slidWidths hw
  replace hs : M.siteOffset m₂ i P₀ + (m i + w + 4) ≤ M.siteStrands m₂ i := hs
  have eq := h.markPlace_slid hw hl ha hN
  have hp := isApartPair_end_slidBridge k left (M.runsUp (M.point i)) hN hj hoN ho
  have ee : M.endWord m i a P₀ (slidBridge left (M.runsUp (M.point i)) (m i) w j o) =
      if M.runsUp (M.point i) then .cap (if left then m i - j else w + 2 + j) ::
          slidBridge left (M.runsUp (M.point i)) (m i) w j o
      else slidBridge left (M.runsUp (M.point i)) (m i) w j o ++
        [.cup (if left then m i - j else w + 2 + j)] := by
    rw [endWord]
    cases hu : M.runsUp (M.point i) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true] at eq ⊢ <;> rw [eq]
  have eb : ∀ l, l ≤ w + 2 → l ≤ m i + 2 → M.levelBand i P₀ (m i + 2) (w + 2) l =
      bandWord (if left then m i + 2 - l else w + 2 - l) l := fun l h₁ h₂ => by
    rw [levelBand, if_pos ⟨h₂, h₁⟩, bandStart, ← hl]
    simp
  obtain ⟨D, Db, hD, hDb, hap⟩ := hp.exists_smoothings_amongStraight hs
  refine ⟨D, Db, ee ▸ hD, ?_, hap, fun {Dt} hDt => ?_⟩
  · rw [eb _ (by omega) (by omega), show (if left then m i + 2 - (j + o + 1)
      else w + 2 - (j + o + 1)) = if left then m i + 1 - (j + o) else w + 1 - (j + o) by
        split_ifs <;> omega]
    exact hDb
  · rw [eb _ (by omega) (by omega), map_move_bandWord] at hDt
    obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k
      (n := M.siteStrands m₂ i) (m := j + o) (c := M.siteOffset m₂ i P₀ +
        if left then m i + 2 - (j + o) else w + 2 - (j + o)) (by split_ifs <;> omega)
    obtain ⟨rfl, -⟩ := hDt.unique hD'
    exact IsBandDiagram.ne_end_slidBridge left (M.runsUp (M.point i)) hN hj hoN ho hs hD hb

/-- **The band of all caps continued** has at both ends the smoothings of the bridge around all of
it. -/
theorem exists_smoothings_continued (ha : a = M.ringPlace i P₀ j 0 (m i - j)) (hwN : w ≤ m i)
    (hj : j ≤ w) :
    let m₂ := Function.update m i (m i + 2)
    let β := slidContinued left (M.runsUp (M.point i)) (m i) w j
    ∃ (D : Diagram (M.siteStrands m i) (M.siteStrands m i))
      (D' Db : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i)),
      HasSmoothing k _ ((slidTurn left (m i) w j (w + 1 - j)).map
        (move (M.siteOffset m i P₀))) D 0 ∧
      HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0 ∧
      HasSmoothing k _ ((M.endWord m i a P₀ β).map (move (M.siteOffset m₂ i P₀))) D' 0 ∧
      HasSmoothing k _ ((M.levelBand i P₀ (m i + 2) (w + 2) (w + 2)).map
        (move (M.siteOffset m₂ i P₀))) Db 0 ∧
      IsApart (-1) D' 0 Db 0 ∧
      ∀ {Dt}, HasSmoothing k _ ((M.levelBand i P₀ (m i + 2) (w + 2) (w + 1)).map
        (move (M.siteOffset m₂ i P₀))) Dt 0 → D' ≠ Dt := by
  intro m₂ β
  obtain ⟨-, -, hs, hs₂⟩ := h.slidWidths hw
  have eq := h.markPlace_slid hw hl ha (by omega)
  obtain ⟨D, hD, hS⟩ := h.exists_smoothing_start k hw hl (o := w + 1 - j) ha (by omega) hj
    (by omega) (by omega)
  obtain ⟨D', Db, hD', hDb, hap, hne⟩ := h.exists_smoothings_end k hw hl (o := w + 1 - j) ha
    (by omega) hj (by omega) (by omega)
  rw [show j + (w + 1 - j) + 1 = w + 2 by omega] at hDb
  rw [show j + (w + 1 - j) = w + 1 by omega] at hne
  have hm : WordMove (m i + w + 2 + if M.runsUp (M.point i) then 0 else 2) β
      (slidBridge left (M.runsUp (M.point i)) (m i) w j (w + 1 - j)) :=
    wordMove_slidContinued left _ hwN hj
  have hpl := (isApartPair_slidContinued k left (M.runsUp (M.point i)) hwN hj).planar
  refine ⟨D, D', Db, hD, hS.of_wordMove (wordMove_amongStraight ?_ hs) ?_,
    hD'.of_wordMove (wordMove_amongStraight ?_ hs₂) ?_, hDb, hap, hne⟩
  · rw [startWord, startWord]
    cases hu : M.runsUp (M.point i) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true, Nat.add_zero] at hm eq ⊢
    · rw [eq]
      exact WordMove.cons _ (by simp [PlanarPiece.place, PlanarPiece.ins]; split_ifs <;> omega)
        (by simpa [PlanarPiece.after] using hm)
    · exact hm.append _
  · rw [startWord, wordCrossings_move]
    have := hpl.crossings
    cases M.runsUp (M.point i) <;> simp [β, PlanarPiece.crossings] at this ⊢ <;> simpa using this
  · rw [endWord, endWord]
    cases hu : M.runsUp (M.point i) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true, Nat.add_zero] at hm eq ⊢
    · exact hm.append _
    · rw [eq]
      exact WordMove.cons _ (by simp [PlanarPiece.place, PlanarPiece.ins]; split_ifs <;> omega)
        (by simpa [PlanarPiece.after] using hm)
  · rw [endWord, wordCrossings_move]
    have := hpl.crossings
    cases M.runsUp (M.point i) <;> simp [β, PlanarPiece.crossings] at this ⊢ <;> simpa using this

end TangleMarking.IsBandSite

end FoamCat

end
