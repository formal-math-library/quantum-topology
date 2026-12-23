/-
Three planar stages as one window, and the squares of their maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.SquareArrows
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageBeside
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow

/-!
# Windows of three planar stages

Three planar stages one above another are isomorphic to three others with the same word up to
moves, so a turnback passes from the stage above a word to the stage below it.  A canonical class
of the middle stage stays canonical with planar words below and above, as long as no circle
closes; so such isomorphisms commute with these classes up to units.

## Main results

* `FoamCat.isApart_of_deg`: one pair of smoothings gives the degree between two diagrams.
* `FoamCat.IsApart.append_right`, `FoamCat.IsApart.append_left`: planar words beside.
* `FoamCat.exists_planarWindow`: two windows with one word.
* `FoamCat.extend_topClass_ne_zero`: a canonical class in the middle is not zero.
* `FoamCat.eqUpToUnit_planarWindow`: the square.
-/

open CategoryTheory BarNatan Bicategory Finset

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {n m p b c : ℕ}

/-- One planar word on another. -/
theorem IsPlanarWord.append {v w : List PlanarPiece} (hv : IsPlanarWord n m v)
    (hw : IsPlanarWord m c w) : IsPlanarWord n c (v ++ w) where
  fits := fits_append.2 ⟨hv.fits, hv.after.symm ▸ hw.fits⟩
  crossings := by rw [wordCrossings_append, hv.crossings, hw.crossings]
  after := by rw [wordAfter_append, hv.after, hw.after]

/-- **One pair of smoothings in each order gives the degree** between two diagrams with
circles. -/
theorem isApart_of_deg {δ : ℤ} {D D' : Diagram n b} {l l' : ℕ} {O O' R R' : Smoothing (n + b)}
    (hO : O.toDiagram = D) (hl : O.loopCount = l) (hO' : O'.toDiagram = D')
    (hl' : O'.loopCount = l') (hR : R.toDiagram = D) (hm : R.loopCount = l)
    (hR' : R'.toDiagram = D') (hm' : R'.loopCount = l') (h : (bareDisks O O').deg = δ)
    (h' : (bareDisks R' R).deg = δ) : IsApart δ D l D' l' := by
  intro P P' hP hn hP' hn'
  have key : ∀ {A A' B B' : Smoothing (n + b)}, A.toDiagram (m := n) (n := b) = B.toDiagram →
      A'.toDiagram (m := n) (n := b) = B'.toDiagram → A.loopCount = B.loopCount →
      A'.loopCount = B'.loopCount → (bareDisks A A').deg = (bareDisks B B').deg := by
    intro A A' B B' e e' el el'
    have p : A.pair = B.pair := funext fun i => Smoothing.pair_eq_of_toDiagram e i
    have p' : A'.pair = B'.pair := funext fun i => Smoothing.pair_eq_of_toDiagram e' i
    have ha : arcCircles A A' = arcCircles B B' := by
      have ht : A.turn A' = B.turn B' := funext fun i => by simp [Smoothing.turn, p, p']
      have hs : ∀ i, univ.filter (A.SameCircle A' i) = univ.filter (B.SameCircle B' i) := fun i =>
        Finset.filter_congr fun j _ => by
          simp only [Smoothing.SameCircle, ht, p]
      simp only [arcCircles, hs]
    change Fintype.card A.Loop = Fintype.card B.Loop at el
    change Fintype.card A'.Loop = Fintype.card B'.Loop at el'
    rw [deg_bareDisks, deg_bareDisks, ha, el, el']
  exact ⟨(key (hP.trans hO.symm) (hP'.trans hO'.symm) (hn.trans hl.symm)
    (hn'.trans hl'.symm)).trans h, (key (hP'.trans hR'.symm) (hP.trans hR.symm)
    (hn'.trans hm'.symm) (hn.trans hm.symm)).trans h'⟩

variable {k : Type} [CommRing k] [Nontrivial k] {w w' v : List PlanarPiece}

/-- **A planar word above** keeps two words apart, if neither then closes a circle. -/
theorem IsApart.append_right {δ : ℤ} {D D' : Diagram n b} (ha : IsApart δ D 0 D' 0)
    (hs : HasSmoothing k n w D 0) (hs' : HasSmoothing k n w' D' 0) (hw : IsPlanarWord n b w)
    (hw' : IsPlanarWord n b w') (hv : IsPlanarWord b c v) {E E' : Diagram n c}
    (he : HasSmoothing k n (w ++ v) E 0) (he' : HasSmoothing k n (w' ++ v) E' 0) (hδ : -1 ≤ δ) :
    IsApart δ E 0 E' 0 := by
  have hv₀ := (isEmpty_loop_of_append hw hv he).2.1
  have key : ∀ {x x' : List PlanarPiece} {A A' : Diagram n b} {F F' : Diagram n c}
      (hx : IsPlanarWord n b x) (hx' : IsPlanarWord n b x'),
      HasSmoothing k n x A 0 → HasSmoothing k n x' A' 0 → IsApart δ A 0 A' 0 →
      HasSmoothing k n (x ++ v) F 0 → HasSmoothing k n (x' ++ v) F' 0 →
      ∃ O O' : Smoothing (n + c), O.toDiagram = F ∧ O.loopCount = 0 ∧ O'.toDiagram = F' ∧
        O'.loopCount = 0 ∧ (bareDisks O O').deg = δ := by
    intro x x' A A' F F' hx hx' hA hA' hAA hF hF'
    have hP : IsTopPair (planarObj k hv 0) (planarObj k hv 0) :=
      isTopPair_planarObj (hasSmoothing_planarSmoothing hv) (hasSmoothing_planarSmoothing hv)
        (isApart_birth _ _ _) (by
          rw [show (planarSmoothing k hv).loopCount = 0 from Fintype.card_eq_zero_iff.2 hv₀]
          simp)
    have hQ : IsTopPair (planarObj k hx δ) (planarObj k hx' 0) :=
      isTopPair_planarObj hA hA' hAA (by simp)
    obtain ⟨ht, -⟩ := topMap_stack_of_loops_le hP hQ (by
      rw [card_loop_stackObj hx hv hF, card_loop_stackObj hx' hv hF', shift_stackObj,
        shift_stackObj]
      simp only [ShiftedDotted.shift_of]
      omega)
    have hd : ∀ {y : List PlanarPiece} {B : Diagram n b} {G : Diagram n c}
        (hy : IsPlanarWord n b y) (t : ℤ), HasSmoothing k n y B 0 → HasSmoothing k n (y ++ v) G 0 →
        (stackObj (planarObj k hv 0) (planarObj k hy t)).smoothing.toDiagram = G := fun hy t hB hG => by
      rw [toDiagram_stackObj]
      exact ((hG.unique ((hasSmoothing_planarSmoothing hy).append
        (hasSmoothing_planarSmoothing hv))).1).symm
    refine ⟨_, _, hd hx δ hA hF, card_loop_stackObj hx hv hF _ _, hd hx' 0 hA' hF',
      card_loop_stackObj hx' hv hF' _ _, ?_⟩
    rw [IsTopPair, shift_stackObj, shift_stackObj] at ht
    simp only [ShiftedDotted.shift_of] at ht
    rw [deg_bareDisks_eq_degree]
    have e : _ = δ := ht.symm.trans (by omega)
    exact e
  obtain ⟨O, O', h₁, h₂, h₃, h₄, h₅⟩ := key hw hw' hs hs' ha he he'
  obtain ⟨R', R, r₁, r₂, r₃, r₄, r₅⟩ := key hw' hw hs' hs ha.symm he' he
  exact isApart_of_deg h₁ h₂ h₃ h₄ r₃ r₄ r₁ r₂ h₅ r₅

/-- **A planar word below** keeps two words apart, if neither then closes a circle. -/
theorem IsApart.append_left {δ : ℤ} {D D' : Diagram b c} (ha : IsApart δ D 0 D' 0)
    (hs : HasSmoothing k b w D 0) (hs' : HasSmoothing k b w' D' 0) (hw : IsPlanarWord b c w)
    (hw' : IsPlanarWord b c w') (hv : IsPlanarWord n b v) {E E' : Diagram n c}
    (he : HasSmoothing k n (v ++ w) E 0) (he' : HasSmoothing k n (v ++ w') E' 0) (hδ : -1 ≤ δ) :
    IsApart δ E 0 E' 0 := by
  have hv₀ := (isEmpty_loop_of_append hv hw he).1
  have key : ∀ {x x' : List PlanarPiece} {A A' : Diagram b c} {F F' : Diagram n c}
      (hx : IsPlanarWord b c x) (hx' : IsPlanarWord b c x'),
      HasSmoothing k b x A 0 → HasSmoothing k b x' A' 0 → IsApart δ A 0 A' 0 →
      HasSmoothing k n (v ++ x) F 0 → HasSmoothing k n (v ++ x') F' 0 →
      ∃ O O' : Smoothing (n + c), O.toDiagram = F ∧ O.loopCount = 0 ∧ O'.toDiagram = F' ∧
        O'.loopCount = 0 ∧ (bareDisks O O').deg = δ := by
    intro x x' A A' F F' hx hx' hA hA' hAA hF hF'
    have hQ : IsTopPair (planarObj k hv 0) (planarObj k hv 0) :=
      isTopPair_planarObj (hasSmoothing_planarSmoothing hv) (hasSmoothing_planarSmoothing hv)
        (isApart_birth _ _ _) (by
          rw [show (planarSmoothing k hv).loopCount = 0 from Fintype.card_eq_zero_iff.2 hv₀]
          simp)
    have hP : IsTopPair (planarObj k hx δ) (planarObj k hx' 0) :=
      isTopPair_planarObj hA hA' hAA (by simp)
    obtain ⟨ht, -⟩ := topMap_stack_of_loops_le hP hQ (by
      rw [card_loop_stackObj hv hx hF, card_loop_stackObj hv hx' hF', shift_stackObj,
        shift_stackObj]
      simp only [ShiftedDotted.shift_of]
      omega)
    have hd : ∀ {y : List PlanarPiece} {B : Diagram b c} {G : Diagram n c}
        (hy : IsPlanarWord b c y) (t : ℤ), HasSmoothing k b y B 0 → HasSmoothing k n (v ++ y) G 0 →
        (stackObj (planarObj k hy t) (planarObj k hv 0)).smoothing.toDiagram = G := fun hy t hB hG => by
      rw [toDiagram_stackObj]
      exact ((hG.unique ((hasSmoothing_planarSmoothing hv).append
        (hasSmoothing_planarSmoothing hy))).1).symm
    refine ⟨_, _, hd hx δ hA hF, card_loop_stackObj hv hx hF _ _, hd hx' 0 hA' hF',
      card_loop_stackObj hv hx' hF' _ _, ?_⟩
    rw [IsTopPair, shift_stackObj, shift_stackObj] at ht
    simp only [ShiftedDotted.shift_of] at ht
    rw [deg_bareDisks_eq_degree]
    have e : _ = δ := ht.symm.trans (by omega)
    exact e
  obtain ⟨O, O', h₁, h₂, h₃, h₄, h₅⟩ := key hw hw' hs hs' ha he he'
  obtain ⟨R', R, r₁, r₂, r₃, r₄, r₅⟩ := key hw' hw hs' hs ha.symm he' he
  exact isApart_of_deg h₁ h₂ h₃ h₄ r₃ r₄ r₁ r₂ h₅ r₅

variable {x x' y y' z z' : List PlanarPiece} {m' p' : ℕ} {hx hy hz qx qy qz : ℤ}
  {hx' hy' hz' qx' qy' qz' : ℤ}

omit [Nontrivial k] in
/-- The strands above three planar stages. -/
theorem towerAfter_planarWindow (px : IsPlanarWord n m x) (py : IsPlanarWord m p y)
    (pz : IsPlanarWord p c z) :
    towerAfter n [(hx, qx, x), (hy, qy, y), (hz, qz, z)] = c := by
  rw [towerAfter_three]
  exact ((px.append py).append pz).after

omit [Nontrivial k] in
/-- **Two windows of planar stages with one word and one shift are isomorphic.** -/
theorem exists_planarWindow (px : IsPlanarWord n m x) (py : IsPlanarWord m p y)
    (pz : IsPlanarWord p c z) (px' : IsPlanarWord n m' x') (py' : IsPlanarWord m' p' y')
    (pz' : IsPlanarWord p' c z') (hm : WordMove n (x ++ y ++ z) (x' ++ y' ++ z'))
    (eh : hx + hy + hz = hx' + hy' + hz') (eq : qx + qy + qz = qx' + qy' + qz') :
    ∃ G : towerArrow k n [(hx, qx, x), (hy, qy, y), (hz, qz, z)]
        (towerAfter_planarWindow px py pz) ⟶
      towerArrow k n [(hx', qx', x'), (hy', qy', y'), (hz', qz', z')]
        (towerAfter_planarWindow px' py' pz'), IsIso G := by
  obtain ⟨i⟩ := nonempty_iso_block (k := k) (x := (hx, qx, x)) (y := (hy, qy, y))
    (z := (hz, qz, z)) (x' := (hx', qx', x')) (y' := (hy', qy', y')) (z' := (hz', qz', z')) hm
    (towerAfter_planarWindow px py pz) (towerAfter_planarWindow px' py' pz')
    ((towerAfter_three _ _ _ _).symm.trans (towerAfter_planarWindow px py pz))
    (by
      simp only [TowerStage.hShift, TowerStage.word, ((px.append py).append pz).crossings,
        ((px'.append py').append pz').crossings]
      omega)
    (by
      simp only [TowerStage.qShift, TowerStage.word, ((px.append py).append pz).crossings,
        ((px'.append py').append pz').crossings]
      omega)
  let j : towerArrow k n [(hx, qx, x), (hy, qy, y), (hz, qz, z)]
        (towerAfter_planarWindow px py pz) ≅
      towerArrow k n [(hx', qx', x'), (hy', qy', y'), (hz', qz', z')]
        (towerAfter_planarWindow px' py' pz') := tangleKomIso i
  exact ⟨j.hom, Iso.isIso_hom j⟩

variable {K : Type} [Field K]

/-- The apartness of two windows whose middle stages are apart. -/
theorem IsApart.window {δ : ℤ} (px : IsPlanarWord n m x) (py : IsPlanarWord m p y)
    (py' : IsPlanarWord m p y') (pz : IsPlanarWord p c z) {A A' : Diagram m p}
    (hs : HasSmoothing K m y A 0) (hs' : HasSmoothing K m y' A' 0) (ha : IsApart δ A 0 A' 0)
    (hδ : -1 ≤ δ) {D D' : Diagram m c} (h₁ : HasSmoothing K m (y ++ z) D 0)
    (h₁' : HasSmoothing K m (y' ++ z) D' 0) {E E' : Diagram n c}
    (h₂ : HasSmoothing K n (x ++ y ++ z) E 0) (h₂' : HasSmoothing K n (x ++ y' ++ z) E' 0) :
    IsApart δ E 0 E' 0 :=
  (ha.append_right hs hs' py py' pz h₁ h₁' hδ).append_left h₁ h₁' (py.append pz) (py'.append pz)
    px (by simpa [List.append_assoc] using h₂) (by simpa [List.append_assoc] using h₂') hδ

/-- **A canonical class in the middle of a window is not zero**, if no circle closes. -/
theorem extend_topClass_ne_zero {h δ : ℤ} {q q' : ℤ} (px : IsPlanarWord n m x)
    {py : IsPlanarWord m p y} {py' : IsPlanarWord m p y'} (pz : IsPlanarWord p c z)
    {A A' : Diagram m p} (hs : HasSmoothing K m y A 0) (hs' : HasSmoothing K m y' A' 0)
    (ha : IsApart δ A 0 A' 0) (hδ : -1 ≤ δ) (hq : q - q' = δ)
    (ht : IsTopPair (planarObj K py q) (planarObj K py' q')) {D D' : Diagram m c}
    (h₁ : HasSmoothing K m (y ++ z) D 0) (h₁' : HasSmoothing K m (y' ++ z) D' 0)
    {E E' : Diagram n c} (h₂ : HasSmoothing K n (x ++ y ++ z) E 0)
    (h₂' : HasSmoothing K n (x ++ y' ++ z) E' 0) :
    extendBelow (k := K) [(hx, qx, x)] px.after
        (towerAfter_window (B := [(h, q, y)]) py.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_window (B := [(h, q', y')]) py'.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_planarWindow px py pz) (towerAfter_planarWindow px py' pz)
        (extendAbove (B := [(h, q, y)]) (B' := [(h, q', y')]) [(hz, qz, z)] py.after py'.after
          pz.after _ _ (topClass h ht)) ≠ 0 := by
  have hne : topClass h ht ▷ towerArrow K p [(hz, qz, z)] pz.after ≠ 0 :=
    topClass_whiskerRight_ne_zero pz h hz ht h₁ h₁' (by omega)
  -- the two upper stages as one
  have one : ∀ {w : List PlanarPiece} (pw : IsPlanarWord m p w) (t : ℤ),
      Nonempty (towerArrow K m [(h, t, w)] pw.after ≫ towerArrow K p [(hz, qz, z)] pz.after ≅
        towerArrow K m [(h + hz, t + qz, w ++ z)] (pw.append pz).after) := by
    intro w pw t
    have hb : towerAfter m [(h, t, w), (hz, qz, z)] = c :=
      towerAfter_window (B := [(h, t, w)]) pw.after (post := [(hz, qz, z)]) pz.after
    rw [towerArrow_pair (h, t, w) (hz, qz, z) pw.after pz.after hb]
    obtain ⟨i⟩ := nonempty_iso_stages (k := K) (S := [(h, t, w), (hz, qz, z)])
      (S' := [(h + hz, t + qz, w ++ z)])
      (.of_wordMove (WordMove.of_eq (by simp [stagesWord, TowerStage.word]))) hb
      (pw.append pz).after
      (by simp [stagesHShift, stagesWord, TowerStage.hShift, TowerStage.word])
      (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift])
    exact ⟨tangleKomIso i⟩
  obtain ⟨i⟩ := one py q
  obtain ⟨i'⟩ := one py' q'
  have hap := ha.append_right hs hs' py py' pz h₁ h₁' hδ
  have htp : IsTopPair (planarObj K (py.append pz) (q + qz))
      (planarObj K (py'.append pz) (q' + qz)) :=
    isTopPair_planarObj h₁ h₁' hap (by omega)
  have hmid : i.inv ≫ (topClass h ht ▷ towerArrow K p [(hz, qz, z)] pz.after) ≫ i'.hom ≠ 0 :=
    fun e => hne (by
      simpa using congrArg (fun u => i.hom ≫ u ≫ i'.inv) e)
  obtain ⟨u, hu⟩ := eqUpToUnit_topClass (h + hz) htp hmid
  have hout := whiskerLeft_topClass_ne_zero px (h + hz) hx (t := qx) htp
    (by simpa [List.append_assoc] using h₂) (by simpa [List.append_assoc] using h₂') (by omega)
  intro H
  simp only [extendBelow, extendAbove, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero, whiskerLeft_comp] at H
  have : (towerArrow K n [(hx, qx, x)] px.after) ◁
      (i.inv ≫ (topClass h ht ▷ towerArrow K p [(hz, qz, z)] pz.after) ≫ i'.hom) = 0 := by
    simp [whiskerLeft_comp, H]
  rw [hu, TangleBicat.whiskerLeft_smul, IsUnit.smul_eq_zero u.isUnit] at this
  exact hout this

/-- **Two isomorphisms of windows commute with classes of the middle stages up to a unit**, if
the classes are not zero and the diagrams at the two corners are apart in their degree. -/
theorem eqUpToUnit_planarWindow {δ : ℤ} {x y z x' y' z' : TowerStage}
    {S₁ S₁' : List TowerStage} {hS₁ : towerAfter n S₁ = c} {hS₁' : towerAfter n S₁' = c}
    {hb : towerAfter n [x, y, z] = c} {hb' : towerAfter n [x', y', z'] = c}
    {G : towerArrow K n [x, y, z] hb ⟶ towerArrow K n S₁ hS₁} [IsIso G]
    {G' : towerArrow K n S₁' hS₁' ⟶ towerArrow K n [x', y', z'] hb'} [IsIso G']
    {f : towerArrow K n S₁ hS₁ ⟶ towerArrow K n [x', y', z'] hb'}
    {f' : towerArrow K n [x, y, z] hb ⟶ towerArrow K n S₁' hS₁'} (hf : f ≠ 0) (hf' : f' ≠ 0)
    (hp : IsPlanarWord n c (x.word ++ y.word ++ z.word))
    (hp' : IsPlanarWord n c (x'.word ++ y'.word ++ z'.word)) {E E' : Diagram n c}
    (hE : HasSmoothing K n (x.word ++ y.word ++ z.word) E 0)
    (hE' : HasSmoothing K n (x'.word ++ y'.word ++ z'.word) E' 0) (ha : IsApart δ E 0 E' 0)
    (eh : x.hShift + y.hShift + z.hShift = x'.hShift + y'.hShift + z'.hShift)
    (eq : x.qShift + y.qShift + z.qShift - (x'.qShift + y'.qShift + z'.qShift) = δ) :
    EqUpToUnit K (G ≫ f) (f' ≫ G') := by
  have hfree : HasFreeHom (towerArrow K n [x, y, z] hb) (towerArrow K n [x', y', z'] hb') :=
    hasFreeHom_block ⟨c, _, _, [], E, E', 0, 0, isCrossingWord_nil c,
      WordMove.of_eq (List.append_nil _).symm, WordMove.of_eq (List.append_nil _).symm, hE, hE', ha⟩
      hb hb' hp.after hp'.after (by rw [hp.crossings, hp'.crossings]; omega)
      (by rw [hp.crossings, hp'.crossings]; omega)
  exact hfree.eqUpToUnit (fun e => hf ((Preadditive.IsIso.comp_left_eq_zero G f).1 e))
    fun e => hf' ((Preadditive.IsIso.comp_right_eq_zero f' G').1 e)

end FoamCat

end
