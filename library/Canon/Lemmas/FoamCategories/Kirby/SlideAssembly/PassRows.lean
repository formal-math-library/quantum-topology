/-
A turnback passes a word on two bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.JunctionWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PaddedMiddle
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange

/-!
# Passing a word on two bundles

Three stages: words side by side, a word on two straight bundles, words side by side.  When two
such windows stack to the same words on the other bundles they are isomorphic, and where no
circle closes the isomorphisms commute up to units with the classes of the middle stage between
any two words on the two bundles that are apart in a degree not below that of a saddle.

## Main definitions

* `FoamCat.PassRows`: the words on the other bundles below and above.
* `FoamCat.IsApartPair`: two words on two bundles, apart in a degree.

## Main results

* `FoamCat.PassRows.exists_iso`: the isomorphism.
* `FoamCat.PassRows.eqUpToUnit_middle`: the square.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

/-- The words on the bundles left and right of two neighbouring bundles, below and above. -/
structure PassRows where
  /-- The words below on the left. -/
  lowLeft : List (ℕ × List PlanarPiece)
  /-- The words below on the right. -/
  lowRight : List (ℕ × List PlanarPiece)
  /-- The words above on the left. -/
  highLeft : List (ℕ × List PlanarPiece)
  /-- The words above on the right. -/
  highRight : List (ℕ × List PlanarPiece)

namespace PassRows

variable (R : PassRows)

/-- The row below, with straight bundles `a`, `b`. -/
def low (a b : ℕ) : List (ℕ × List PlanarPiece) :=
  R.lowLeft ++ (a, []) :: (b, []) :: R.lowRight

/-- The row above, with straight bundles `a`, `b`. -/
def high (a b : ℕ) : List (ℕ × List PlanarPiece) :=
  R.highLeft ++ (a, []) :: (b, []) :: R.highRight

/-- A word on the two bundles between the rows. -/
def middle (β : List PlanarPiece) : List PlanarPiece :=
  β.map (PlanarPiece.move (sideTops R.lowLeft).sum)

/-- The word on the two bundles with the others stacked. -/
def stacked (n : ℕ) (β : List PlanarPiece) : List (ℕ × List PlanarPiece) :=
  stackPieces R.lowLeft R.highLeft ++ (n, β) :: stackPieces R.lowRight R.highRight

/-- The rows fit, are crossingless and close no circle bundle by bundle. -/
structure Valid : Prop where
  sideLowLeft : IsSide R.lowLeft
  sideLowRight : IsSide R.lowRight
  sideHighLeft : IsSide R.highLeft
  sideHighRight : IsSide R.highRight
  leftEq : sideBottoms R.highLeft = sideTops R.lowLeft
  rightEq : sideBottoms R.highRight = sideTops R.lowRight
  planarLow : ∀ p ∈ R.lowLeft ++ R.lowRight, wordCrossings p.2 = 0
  planarHigh : ∀ p ∈ R.highLeft ++ R.highRight, wordCrossings p.2 = 0
  capsHigh : ∀ p ∈ R.highLeft ++ R.highRight, IsCapsCups p.1 p.2
  capsStacked : ∀ p ∈ stackPieces R.lowLeft R.highLeft ++ stackPieces R.lowRight R.highRight,
    IsCapsCups p.1 p.2

end PassRows

/-- Two planar words between two pairs of bundles, without circles, and apart in the degree `δ`
also among further straight strands. -/
structure IsApartPair (k : Type) [CommRing k] (n n' : ℕ) (β β₁ : List PlanarPiece) (δ : ℤ) :
    Prop where
  planar : IsPlanarWord n n' β
  planar₁ : IsPlanarWord n n' β₁
  capsCups : IsCapsCups n β
  capsCups₁ : IsCapsCups n β₁
  le : -1 ≤ δ
  apart : ∀ (c d : ℕ) {D D' : Diagram (c + (n + d)) (c + (n' + d))},
    HasSmoothing k (c + (n + d)) (β.map (PlanarPiece.move c)) D 0 →
    HasSmoothing k (c + (n + d)) (β₁.map (PlanarPiece.move c)) D' 0 → IsApart δ D 0 D' 0

namespace PassRows

variable {R R' : PassRows} {a b a' b' : ℕ} {β β₁ : List PlanarPiece}

/-- The rows are sides. -/
theorem Valid.sides (h : R.Valid) (a b a' b' : ℕ) :
    IsSide (R.low a b) ∧ IsSide (R.high a' b') := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp only [low, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | rfl | hp
    exacts [h.sideLowLeft p hp, trivial, trivial, h.sideLowRight p hp]
  · simp only [high, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | rfl | hp
    exacts [h.sideHighLeft p hp, trivial, trivial, h.sideHighRight p hp]

/-- The middle word is planar. -/
theorem Valid.planar_middle (hβ : IsPlanarWord (a + b) (a' + b') β) (h : R.Valid) :
    IsPlanarWord (sideTops (R.low a b)).sum (sideBottoms (R.high a' b')).sum (R.middle β) := by
  have e₁ : (sideTops (R.low a b)).sum =
      (sideTops R.lowLeft).sum + ((a + b) + (sideTops R.lowRight).sum) := by
    simp [low, wordAfter, Nat.add_assoc]
  have e₂ : (sideBottoms (R.high a' b')).sum =
      (sideTops R.lowLeft).sum + ((a' + b') + (sideTops R.lowRight).sum) := by
    simp only [sideBottoms, high, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [show R.highLeft.map Prod.fst = sideTops R.lowLeft from h.leftEq,
      show R.highRight.map Prod.fst = sideTops R.lowRight from h.rightEq]
    omega
  rw [e₁, e₂]
  have f := hβ.fits.pad (sideTops R.lowRight).sum
  refine ⟨f.move _, ?_, ?_⟩
  · rw [middle, wordCrossings_move, hβ.crossings]
  · rw [middle, f.wordAfter_move, hβ.fits.wordAfter_pad, hβ.after]

/-- The rows are planar words. -/
theorem Valid.planar_rows (h : R.Valid) (a b a' b' : ℕ) :
    IsPlanarWord (sideBottoms (R.low a b)).sum (sideTops (R.low a b)).sum
        (sideWord (R.low a b)) ∧
      IsPlanarWord (sideBottoms (R.high a' b')).sum (sideTops (R.high a' b')).sum
        (sideWord (R.high a' b')) := by
  obtain ⟨s, s'⟩ := h.sides a b a' b'
  refine ⟨⟨(fits_sideWord s).1, wordCrossings_sideWord fun p hp => ?_, (fits_sideWord s).2⟩,
    ⟨(fits_sideWord s').1, wordCrossings_sideWord fun p hp => ?_, (fits_sideWord s').2⟩⟩
  · simp only [low, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | rfl | hp
    exacts [h.planarLow p (List.mem_append_left _ hp), rfl, rfl,
      h.planarLow p (List.mem_append_right _ hp)]
  · simp only [high, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | rfl | hp
    exacts [h.planarHigh p (List.mem_append_left _ hp), rfl, rfl,
      h.planarHigh p (List.mem_append_right _ hp)]

/-- The window moves to one row. -/
theorem Valid.wordMove (hβ : IsPlanarWord (a + b) (a' + b') β) (h : R.Valid) :
    WordMove (sideBottoms (R.low a b)).sum
      (sideWord (R.low a b) ++ R.middle β ++ sideWord (R.high a' b'))
      (sideWord (R.stacked (a + b) β)) :=
  wordMove_paddedMiddle h.sideLowLeft h.sideLowRight h.sideHighLeft h.sideHighRight h.leftEq
    h.rightEq hβ.fits hβ.after

variable (hR : R.Valid) (hR' : R'.Valid)
  (hl : stackPieces R.lowLeft R.highLeft = stackPieces R'.lowLeft R'.highLeft)
  (hr : stackPieces R.lowRight R.highRight = stackPieces R'.lowRight R'.highRight)

include hR hR' hl hr in
/-- The rows have the same outer strands. -/
theorem outer_eq (a b a' b' : ℕ) :
    (sideBottoms (R'.low a b)).sum = (sideBottoms (R.low a b)).sum ∧
      (sideTops (R'.high a' b')).sum = (sideTops (R.high a' b')).sum := by
  have el := sideBottoms_stack hR.leftEq
  have er := sideBottoms_stack hR.rightEq
  have el' := sideBottoms_stack hR'.leftEq
  have er' := sideBottoms_stack hR'.rightEq
  rw [← hl] at el'
  rw [← hr] at er'
  constructor
  · simp only [sideBottoms, low, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [show R'.lowLeft.map Prod.fst = R.lowLeft.map Prod.fst from el'.1.symm.trans el.1,
      show R'.lowRight.map Prod.fst = R.lowRight.map Prod.fst from er'.1.symm.trans er.1]
  · simp only [sideTops, high, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h₁ := el'.2.symm.trans el.2
    have h₂ := er'.2.symm.trans er.2
    simp only [sideTops] at h₁ h₂
    rw [h₁, h₂]

variable {k : Type} [Field k] {hx qx h g hz qz hx' qx' h' g' hz' qz' : ℤ} {m c : ℕ}

include hR hR' hl hr in
/-- **The two windows are isomorphic.** -/
theorem exists_iso (hm : (sideBottoms (R.low a b)).sum = m)
    (hβ : IsPlanarWord (a + b) (a' + b') β) (eh : hx + h + hz = hx' + h' + hz')
    (eq : qx + g + qz = qx' + g' + qz')
    (hb : towerAfter m [(hx, qx, sideWord (R.low a b)), (h, g, R.middle β),
      (hz, qz, sideWord (R.high a' b'))] = c)
    (hb' : towerAfter m [(hx', qx', sideWord (R'.low a b)), (h', g', R'.middle β),
      (hz', qz', sideWord (R'.high a' b'))] = c) :
    ∃ G : towerArrow k m _ hb ⟶ towerArrow k m _ hb', IsIso G := by
  subst hm
  obtain ⟨p, p'⟩ := hR.planar_rows a b a' b'
  obtain ⟨r, r'⟩ := hR'.planar_rows a b a' b'
  obtain ⟨e₁, e₂⟩ := outer_eq hR hR' hl hr a b a' b'
  rw [e₁] at r
  rw [e₂] at r'
  have hm := hR.wordMove hβ
  have hm' := hR'.wordMove hβ
  rw [e₁] at hm'
  have es : R.stacked (a + b) β = R'.stacked (a + b) β := by rw [stacked, stacked, hl, hr]
  rw [← es] at hm'
  obtain rfl : (sideTops (R.high a' b')).sum = c :=
    (towerAfter_planarWindow p (hR.planar_middle hβ) p').symm.trans hb
  exact exists_planarWindow p (hR.planar_middle hβ) p' r (hR'.planar_middle hβ) r'
    (hm.trans hm'.symm) eh eq

include hR in
/-- Without circles: the middle stage, the two upper stages and the window. -/
theorem exists_smoothings (hβ : IsPlanarWord (a + b) (a' + b') β) (hc : IsCapsCups (a + b) β) :
    (∃ D : Diagram (sideTops (R.low a b)).sum (sideBottoms (R.high a' b')).sum,
      HasSmoothing k _ (R.middle β) D 0) ∧
    (∃ D : Diagram (sideTops (R.low a b)).sum (sideTops (R.high a' b')).sum,
      HasSmoothing k _ (R.middle β ++ sideWord (R.high a' b')) D 0) ∧
    ∃ D : Diagram (sideBottoms (R.low a b)).sum (sideTops (R.high a' b')).sum,
      HasSmoothing k _ (sideWord (R.low a b) ++ R.middle β ++ sideWord (R.high a' b')) D 0 := by
  obtain ⟨p, p'⟩ := hR.planar_rows a b a' b'
  have py := hR.planar_middle hβ
  set S := fun L : List (ℕ × List PlanarPiece) => (sideTops L).map fun x => (x, ([] : List _))
  have key : ∀ {n n' : ℕ} {w : List PlanarPiece} {T : List (ℕ × List PlanarPiece)},
      IsPlanarWord n n' w → WordMove n w (sideWord T) → (sideBottoms T).sum = n →
      (∀ p ∈ T, IsCapsCups p.1 p.2) → ∃ D : Diagram n n', HasSmoothing k n w D 0 := by
    intro n n' w T pw hm hn hT
    obtain ⟨n'', D, hD⟩ := (hn ▸ isCapsCups_sideWord hT).exists_hasSmoothing k
    obtain rfl : n'' = n' := hD.wordAfter_eq.symm.trans (hm.wordAfter_eq.trans pw.after)
    exact ⟨D, hD.of_wordMove hm pw.crossings⟩
  have hS : ∀ L, sideBottoms (S L) = sideTops L ∧ IsSide (S L) ∧
      ∀ p ∈ S L, IsCapsCups p.1 p.2 := fun L =>
    ⟨by simp [S, sideBottoms, Function.comp_def],
      fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; exact trivial,
      fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; exact isCapsCups_nil x⟩
  refine ⟨?_, ?_, ?_⟩
  · refine key (T := S R.lowLeft ++ (a + b, β) :: S R.lowRight) py
      (WordMove.of_eq (sideWord_padded _ _ _ _).symm) ?_ fun q hq => ?_
    · simp [S, low, sideBottoms, sideTops, Function.comp_def, wordAfter, Nat.add_assoc]
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      exacts [(hS _).2.2 q hq, hc, (hS _).2.2 q hq]
  · -- straight bundles below
    have hm := wordMove_paddedMiddle (L₁ := S R.lowLeft) (L₃ := S R.lowRight) (a := a) (b := b)
      (H₁ := R.highLeft) (H₃ := R.highRight) (a' := a') (b' := b') (hS _).2.1 (hS _).2.1
      hR.sideHighLeft hR.sideHighRight
      (hR.leftEq.trans (by simp [S, sideTops, Function.comp_def, wordAfter]))
      (hR.rightEq.trans (by simp [S, sideTops, Function.comp_def, wordAfter])) hβ.fits hβ.after
    have e₀ : sideWord (S R.lowLeft ++ (a, []) :: (b, []) :: S R.lowRight) = [] := by
      rw [show S R.lowLeft ++ (a, []) :: (b, []) :: S R.lowRight =
        (sideTops R.lowLeft ++ a :: b :: sideTops R.lowRight).map fun x => (x, []) by simp [S]]
      exact sideWord_straight _
    have e₁ : (sideTops (S R.lowLeft)).sum = (sideTops R.lowLeft).sum := by
      simp [S, sideTops, Function.comp_def, wordAfter]
    have en : (sideBottoms (S R.lowLeft ++ (a, []) :: (b, []) :: S R.lowRight)).sum =
        (sideTops (R.low a b)).sum := by
      simp [S, low, sideBottoms, sideTops, Function.comp_def, wordAfter]
    rw [e₀, e₁, en, List.nil_append] at hm
    have st : ∀ {L H : List (ℕ × List PlanarPiece)}, sideBottoms H = sideTops L →
        stackPieces (S L) H = H := by
      intro L
      induction L with
      | nil => intro H e; cases H <;> simp [stackPieces, S, sideBottoms, sideTops] at e ⊢
      | cons q L ih =>
        intro H e
        cases H with
        | nil => simp [sideBottoms, sideTops] at e
        | cons q' H =>
          simp only [sideBottoms, sideTops, List.map_cons, List.cons.injEq] at e
          have := ih (H := H) e.2
          simp only [stackPieces, S, sideTops, List.map_map] at this
          simp [stackPieces, S, sideTops, this, e.1.symm]
    rw [st hR.leftEq, st hR.rightEq] at hm
    refine key (py.append p') hm ?_ fun q hq => ?_
    · have e₁ := hR.leftEq
      have e₂ := hR.rightEq
      simp only [sideBottoms] at e₁ e₂
      simp [low, sideBottoms, sideTops, wordAfter, e₁, e₂, Nat.add_assoc]
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      exacts [hR.capsHigh q (List.mem_append_left _ hq), hc,
        hR.capsHigh q (List.mem_append_right _ hq)]
  · refine key ((p.append py).append p') (hR.wordMove hβ) ?_ fun q hq => ?_
    · have el := (sideBottoms_stack hR.leftEq).1
      have er := (sideBottoms_stack hR.rightEq).1
      simp only [sideBottoms] at el er
      simp [stacked, low, sideBottoms, el, er, Nat.add_assoc]
    · simp only [stacked, List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      exacts [hR.capsStacked q (List.mem_append_left _ hq), hc,
        hR.capsStacked q (List.mem_append_right _ hq)]

end PassRows

variable {k : Type} [Field k] {R : PassRows} {a b a' b' : ℕ} {β β₁ : List PlanarPiece} {δ : ℤ}
  {h g g₁ : ℤ}

/-- The middle stages of a pair are apart. -/
theorem IsApartPair.apart_middle (hp : IsApartPair k (a + b) (a' + b') β β₁ δ) (hR : R.Valid)
    {D D' : Diagram (sideTops (R.low a b)).sum (sideBottoms (R.high a' b')).sum}
    (hs : HasSmoothing k _ (R.middle β) D 0) (hs' : HasSmoothing k _ (R.middle β₁) D' 0) :
    IsApart δ D 0 D' 0 := by
  have key : ∀ {n n' : ℕ} {D D' : Diagram n n'} (c d : ℕ), n = c + ((a + b) + d) →
      n' = c + ((a' + b') + d) → HasSmoothing k n (β.map (PlanarPiece.move c)) D 0 →
      HasSmoothing k n (β₁.map (PlanarPiece.move c)) D' 0 → IsApart δ D 0 D' 0 := by
    rintro n n' D D' c d rfl rfl h h'
    exact hp.apart c d h h'
  refine key (sideTops R.lowLeft).sum (sideTops R.lowRight).sum ?_ ?_ hs hs'
  · simp [PassRows.low, wordAfter, Nat.add_assoc]
  · have e₁ := hR.leftEq
    have e₂ := hR.rightEq
    simp only [sideBottoms, sideTops] at e₁ e₂
    simp [PassRows.high, e₁, e₂, Nat.add_assoc]

namespace PassRows

variable {hx qx hz qz hx' qx' hz' qz' : ℤ}

/-- **A nonzero map of the middle stage gives one of the window**, whose lifts are lifts of it. -/
theorem exists_windowMiddle (hR : R.Valid) (hp : IsApartPair k (a + b) (a' + b') β β₁ δ)
    (hg : g - g₁ = δ) {p p' m c : ℕ} (ep : (sideTops (R.low a b)).sum = p)
    (ep' : (sideBottoms (R.high a' b')).sum = p') (em : (sideBottoms (R.low a b)).sum = m)
    {hy : towerAfter p [(h, g, R.middle β)] = p'}
    {hy₁ : towerAfter p [(h, g₁, R.middle β₁)] = p'}
    {U : towerArrow k p [(h, g, R.middle β)] hy ⟶ towerArrow k p [(h, g₁, R.middle β₁)] hy₁}
    (hU : U ≠ 0)
    (hb : towerAfter m [(hx, qx, sideWord (R.low a b)), (h, g, R.middle β),
      (hz, qz, sideWord (R.high a' b'))] = c)
    (hb₁ : towerAfter m [(hx, qx, sideWord (R.low a b)), (h, g₁, R.middle β₁),
      (hz, qz, sideWord (R.high a' b'))] = c) :
    ∃ f : towerArrow k m _ hb ⟶ towerArrow k m _ hb₁, f ≠ 0 ∧
      ∀ {n e pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = e}
        {hS' : towerAfter n S' = e} {F : towerArrow k n S hS ⟶ towerArrow k n S' hS'},
        IsLift pos f F → IsLift (pos + 1) U F := by
  subst ep ep' em
  obtain ⟨px, pz⟩ := hR.planar_rows a b a' b'
  have py := hR.planar_middle hp.planar
  have py₁ := hR.planar_middle hp.planar₁
  obtain rfl : (sideTops (R.high a' b')).sum = c :=
    (towerAfter_planarWindow px py pz).symm.trans hb
  have hw : towerAfter (sideTops (R.low a b)).sum
      ([(h, g, R.middle β)] ++ [(hz, qz, sideWord (R.high a' b'))]) =
        (sideTops (R.high a' b')).sum :=
    towerAfter_window hy pz.after
  have hw₁ : towerAfter (sideTops (R.low a b)).sum
      ([(h, g₁, R.middle β₁)] ++ [(hz, qz, sideWord (R.high a' b'))]) =
        (sideTops (R.high a' b')).sum :=
    towerAfter_window hy₁ pz.after
  refine ⟨extendBelow [(hx, qx, sideWord (R.low a b))] px.after hw hw₁ hb hb₁
    (extendAbove [(hz, qz, sideWord (R.high a' b'))] hy hy₁ pz.after hw hw₁ U), ?_, ?_⟩
  · obtain ⟨⟨D, hD⟩, ⟨E, hE⟩, F, hF⟩ := exists_smoothings (k := k) hR hp.planar hp.capsCups
    obtain ⟨⟨D', hD'⟩, ⟨E', hE'⟩, F', hF'⟩ :=
      exists_smoothings (k := k) hR hp.planar₁ hp.capsCups₁
    have ha := hp.apart_middle hR hD hD'
    have ht := isTopPair_planarObj (hp := py) (hp' := py₁) hD hD' ha hg
    obtain ⟨c, rfl⟩ := eqUpToUnit_topClass h ht hU
    have hne := extend_topClass_ne_zero (hx := hx) (qx := qx) (hz := hz) (qz := qz) (h := h)
      px pz hD hD' ha hp.le hg ht hE hE' hF hF'
    intro e
    erw [extendAbove_smul, extendBelow_smul, IsUnit.smul_eq_zero c.isUnit] at e
    exact hne e
  · intro n e pos S S' hS hS' F hF
    have h₁ := IsLift.of_extendBelow (B := [(h, g, R.middle β), (hz, qz, sideWord (R.high a' b'))])
      (B' := [(h, g₁, R.middle β₁), (hz, qz, sideWord (R.high a' b'))])
      (P := [(hx, qx, sideWord (R.low a b))]) (hB := hw) (hB' := hw₁)
      (g := extendAbove [(hz, qz, sideWord (R.high a' b'))] hy hy₁ pz.after hw hw₁ U) hF px.after
      rfl rfl (by simp)
    exact IsLift.of_extendAbove (U := [(hz, qz, sideWord (R.high a' b'))]) (hB := hy) (hB' := hy₁)
      (g := U) h₁ pz.after rfl rfl (by simp)

/-- **The isomorphisms commute with the maps of the middle stages up to a unit.** -/
theorem eqUpToUnit_middle {R' : PassRows} (hR : R.Valid) (hR' : R'.Valid)
    (hl : stackPieces R.lowLeft R.highLeft = stackPieces R'.lowLeft R'.highLeft)
    (hr : stackPieces R.lowRight R.highRight = stackPieces R'.lowRight R'.highRight)
    (hp : IsApartPair k (a + b) (a' + b') β β₁ δ) (hg : g - g₁ = δ)
    (eh : hx + hz = hx' + hz') (eq : qx + qz = qx' + qz')
    {m c : ℕ} (em : (sideBottoms (R.low a b)).sum = m)
    (em' : (sideBottoms (R'.low a b)).sum = m)
    {hb : towerAfter m [(hx, qx, sideWord (R.low a b)), (h, g, R.middle β),
      (hz, qz, sideWord (R.high a' b'))] = c}
    {hb₁ : towerAfter m [(hx, qx, sideWord (R.low a b)), (h, g₁, R.middle β₁),
      (hz, qz, sideWord (R.high a' b'))] = c}
    {hb' : towerAfter m [(hx', qx', sideWord (R'.low a b)), (h, g, R'.middle β),
      (hz', qz', sideWord (R'.high a' b'))] = c}
    {hb₁' : towerAfter m [(hx', qx', sideWord (R'.low a b)), (h, g₁, R'.middle β₁),
      (hz', qz', sideWord (R'.high a' b'))] = c}
    {f : towerArrow k m _ hb ⟶ towerArrow k m _ hb₁} (hf : f ≠ 0)
    {f' : towerArrow k m _ hb' ⟶ towerArrow k m _ hb₁'} (hf' : f' ≠ 0)
    (G : towerArrow k m _ hb ⟶ towerArrow k m _ hb') [IsIso G]
    (G₁ : towerArrow k m _ hb₁ ⟶ towerArrow k m _ hb₁') [IsIso G₁] :
    EqUpToUnit k (G ≫ f') (f ≫ G₁) := by
  obtain ⟨px, pz⟩ := hR.planar_rows a b a' b'
  obtain ⟨px', pz'⟩ := hR'.planar_rows a b a' b'
  have py := hR.planar_middle hp.planar
  have py' := hR'.planar_middle hp.planar
  have py₁' := hR'.planar_middle hp.planar₁
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, E, hE⟩ := exists_smoothings (k := k) hR' hp.planar hp.capsCups
  obtain ⟨⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩, E₁, hE₁⟩ :=
    exists_smoothings (k := k) hR' hp.planar₁ hp.capsCups₁
  have ha := IsApart.window (x := sideWord (R'.low a b)) (z := sideWord (R'.high a' b')) px' py'
    py₁' pz' hA hA₁ (hp.apart_middle hR' hA hA₁) hp.le hB hB₁ hE hE₁
  have e₂ := (outer_eq hR hR' hl hr a b a' b').2
  have ec : (sideTops (R.high a' b')).sum = c := by
    subst em
    exact (towerAfter_planarWindow px py pz).symm.trans hb
  have hm : WordMove (sideBottoms (R'.low a b)).sum
      (sideWord (R.low a b) ++ R.middle β ++ sideWord (R.high a' b'))
      (sideWord (R'.low a b) ++ R'.middle β ++ sideWord (R'.high a' b')) := by
    have h₁ := hR.wordMove hp.planar
    rw [em, show R.stacked (a + b) β = R'.stacked (a + b) β by rw [stacked, stacked, hl, hr]] at h₁
    rw [em']
    exact h₁.trans (em' ▸ hR'.wordMove hp.planar).symm
  have hc₀ := ((px.append py).append pz).crossings
  have hE₀ := hE.of_wordMove hm hc₀
  have hP₀ := (px.append py).append pz
  have hP₁ := (px'.append py₁').append pz'
  rw [em, ec] at hP₀
  rw [em', e₂, ec] at hP₁
  subst em'
  obtain rfl : (sideTops (R'.high a' b')).sum = c := e₂.trans ec
  refine eqUpToUnit_planarWindow (δ := δ) hf' hf hP₀ hP₁ hE₀ hE₁ ha ?_ ?_
  all_goals simp only [TowerStage.hShift, TowerStage.qShift]
  all_goals omega

end PassRows

end FoamCat

end
