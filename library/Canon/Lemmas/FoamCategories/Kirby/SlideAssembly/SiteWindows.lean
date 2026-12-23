/-
The windows at the ends of the way, collapsed to one stage.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PlanarSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteArrows

/-!
# The ends of the way as words on two bundles

At both ends of the way the window at the cut is three planar stages, the outer ones with at most
the turnback.  It is isomorphic to straight stages around one word on the two bundles, the word
with the turnback put on.  The isomorphism commutes up to units with the maps of the middle stage,
as long as no circle closes.

## Main definitions

* `FoamCat.TangleMarking.markOffset`: the strands of the two bundles left of the mark.
* `FoamCat.TangleMarking.startWord`, `FoamCat.TangleMarking.endWord`: the words with the turnback.

## Main results

* `FoamCat.exists_middleWindow`: a map of the middle stage in a window without circles.
* `FoamCat.exists_collapse`: the same word between straight stages.
* `FoamCat.TangleMarking.IsBandSite.startWin`, `FoamCat.TangleMarking.IsBandSite.endWin`: the
  windows at the two ends.
* `FoamCat.TangleMarking.IsBandSite.exists_passCuts`: the cuts of the windows along the way.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-! ### Windows without circles -/

section Window

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {n m p c : ℕ} {δ hx qx h g g₁ hz qz : ℤ}
  {x y y₁ z : List PlanarPiece}

/-- **A nonzero map of the middle stage gives one of the window**, if no circle closes and the
middle words are apart in their degree. -/
theorem exists_middleWindow (px : IsPlanarWord n m x) (py : IsPlanarWord m p y)
    (py₁ : IsPlanarWord m p y₁) (pz : IsPlanarWord p c z) {E E₁ : Diagram n c}
    (hE : HasSmoothing k n (x ++ y ++ z) E 0) (hE₁ : HasSmoothing k n (x ++ y₁ ++ z) E₁ 0)
    (ha : ∀ A A₁ : Diagram m p, HasSmoothing k m y A 0 → HasSmoothing k m y₁ A₁ 0 →
      IsApart δ A 0 A₁ 0)
    (hδ : -1 ≤ δ) (hg : g - g₁ = δ)
    {U : towerArrow k m [(h, g, y)] py.after ⟶ towerArrow k m [(h, g₁, y₁)] py₁.after}
    (hU : U ≠ 0) :
    IsApart δ E 0 E₁ 0 ∧
      ∃ f : towerArrow k n [(hx, qx, x), (h, g, y), (hz, qz, z)]
          (towerAfter_planarWindow px py pz) ⟶
        towerArrow k n [(hx, qx, x), (h, g₁, y₁), (hz, qz, z)]
          (towerAfter_planarWindow px py₁ pz),
        f ≠ 0 ∧ ∀ {N e pos : ℕ} {S S' : List TowerStage} {hS : towerAfter N S = e}
          {hS' : towerAfter N S' = e} {F : towerArrow k N S hS ⟶ towerArrow k N S' hS'},
          IsLift pos f F → IsLift (pos + 1) U F := by
  have parts : ∀ {w : List PlanarPiece} {F : Diagram n c}, IsPlanarWord m p w →
      HasSmoothing k n (x ++ w ++ z) F 0 →
      (∃ D : Diagram m c, HasSmoothing k m (w ++ z) D 0) ∧
        ∃ A : Diagram m p, HasSmoothing k m w A 0 := by
    intro w F pw hF
    have e₁ := (isEmpty_loop_of_append px (pw.append pz)
      (by simpa [List.append_assoc] using hF)).2.1
    have hD : HasSmoothing k m (w ++ z)
        ((planarSmoothing k (pw.append pz)).toDiagram (m := m) (n := c)) 0 := by
      have := hasSmoothing_planarSmoothing (k := k) (pw.append pz)
      rwa [show (planarSmoothing k (pw.append pz)).loopCount = 0 from
        Fintype.card_eq_zero_iff.2 e₁] at this
    have e₂ := (isEmpty_loop_of_append pw pz hD).1
    refine ⟨⟨_, hD⟩, (planarSmoothing k pw).toDiagram, ?_⟩
    have := hasSmoothing_planarSmoothing (k := k) pw
    rwa [show (planarSmoothing k pw).loopCount = 0 from Fintype.card_eq_zero_iff.2 e₂] at this
  obtain ⟨⟨D, hD⟩, A, hA⟩ := parts py hE
  obtain ⟨⟨D₁, hD₁⟩, A₁, hA₁⟩ := parts py₁ hE₁
  have hap := ha A A₁ hA hA₁
  refine ⟨IsApart.window px py py₁ pz hA hA₁ hap hδ hD hD₁ hE hE₁,
    extendBelow [(hx, qx, x)] px.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)
      (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after) _ _
      (extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, z)] py.after py₁.after
        pz.after _ _ U), ?_, ?_⟩
  · have ht := isTopPair_planarObj (hp := py) (hp' := py₁) hA hA₁ hap hg
    obtain ⟨u, rfl⟩ := eqUpToUnit_topClass h ht hU
    have hne := extend_topClass_ne_zero (hx := hx) (qx := qx) (hz := hz) (qz := qz) (h := h)
      px pz hA hA₁ hap hδ hg ht hD hD₁ hE hE₁
    intro e
    erw [extendAbove_smul, extendBelow_smul, IsUnit.smul_eq_zero u.isUnit] at e
    exact hne e
  · intro N e pos S S' hS hS' F hF
    have h₁ := IsLift.of_extendBelow (B := [(h, g, y), (hz, qz, z)])
      (B' := [(h, g₁, y₁), (hz, qz, z)]) (P := [(hx, qx, x)])
      (hB := towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)
      (hB' := towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after)
      (g := extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, z)] py.after py₁.after
        pz.after _ _ U) hF px.after rfl rfl
      (by simp)
    exact IsLift.of_extendAbove (U := [(hz, qz, z)]) (B := [(h, g, y)]) (B' := [(h, g₁, y₁)])
      (hB := py.after) (hB' := py₁.after) (g := U) h₁ pz.after rfl rfl (by simp)

variable {N b : ℕ} {pre post : List TowerStage} {hx₀ qx₀ hz₀ qz₀ : ℤ}
  {v : List PlanarPiece}

/-- **A collapse of a window exists**: the same word between straight stages. -/
theorem exists_collapse (px : IsPlanarWord n m x) (py : IsPlanarWord m p y)
    (pz : IsPlanarWord p c z) (hv : x ++ y ++ z = v)
    (hs : hx + h + hz = hx₀ + h + hz₀) (hq : qx + g + qz = qx₀ + g + qz₀)
    {S S₀ : List TowerStage} {hS : towerAfter N S = b} {hS₀ : towerAfter N S₀ = b}
    (eS : S = pre ++ ([(hx, qx, x), (h, g, y), (hz, qz, z)] ++ post))
    (eS₀ : S₀ = pre ++ ([(hx₀, qx₀, []), (h, g, v), (hz₀, qz₀, [])] ++ post))
    (hpre : towerAfter N pre = n) (hpost : towerAfter c post = b) :
    ∃ (pv : IsPlanarWord n c v) (G : towerArrow k n [(hx, qx, x), (h, g, y), (hz, qz, z)]
        (towerAfter_planarWindow px py pz) ⟶
      towerArrow k n [(hx₀, qx₀, []), (h, g, v), (hz₀, qz₀, [])]
        (towerAfter_planarWindow ⟨trivial, rfl, rfl⟩ pv ⟨trivial, rfl, rfl⟩))
      (P : towerArrow k N S hS ⟶ towerArrow k N S₀ hS₀),
      IsIso G ∧ IsIso P ∧ IsLift pre.length G P := by
  have pv : IsPlanarWord n c v := hv ▸ (px.append py).append pz
  have p₀ : IsPlanarWord n n ([] : List PlanarPiece) := ⟨trivial, rfl, rfl⟩
  have p₁ : IsPlanarWord c c ([] : List PlanarPiece) := ⟨trivial, rfl, rfl⟩
  obtain ⟨G, hG⟩ := exists_planarWindow (k := k) (qx := qx) (qy := g) (qz := qz) (hx := hx)
    (hy := h) (hz := hz) (qx' := qx₀) (qy' := g) (qz' := qz₀) (hx' := hx₀) (hy' := h)
    (hz' := hz₀) px py pz p₀ pv p₁
    (WordMove.of_eq (by simpa using hv)) hs hq
  obtain ⟨P, hP⟩ := exists_isLift G (hS := hS) (hS' := hS₀) eS eS₀ hpre hpost
  exact ⟨pv, G, P, hG, hP.isIso, hP⟩

end Window

/-! ### The two bundles -/

namespace TangleMarking

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (a P₀ : ℕ)

/-- The strands of the two bundles to the left of the mark. -/
def markOffset : ℕ := M.siteOffset m i (M.point i).2 - M.siteOffset m i P₀

/-- The word on the two bundles with the turnback after the mark. -/
def startWord (β : List PlanarPiece) : List PlanarPiece :=
  if M.runsUp (M.point i) then β ++ [.cap (M.markOffset m i P₀ + a)]
  else .cup (M.markOffset m i P₀ + (m i - a)) :: β

/-- The word on the two bundles with the turnback before the mark. -/
def endWord (β : List PlanarPiece) : List PlanarPiece :=
  if M.runsUp (M.point i) then .cap (M.markOffset m i P₀ + a) :: β
  else β ++ [.cup (M.markOffset m i P₀ + (m i - a))]

variable {M m i a P₀}

/-- The strands up to the mark, counted from the first bundle of the site. -/
theorem IsBandSite.siteOffset_mark (h : M.IsBandSite m i a P₀) :
    M.siteOffset m i (M.point i).2 = M.siteOffset m i P₀ + M.markOffset m i P₀ := by
  rw [markOffset]
  rcases h.mark with e | e
  · rw [e]
    omega
  · rw [e]
    simp only [siteOffset, List.take_add_one, List.map_append, List.sum_append]
    omega

/-- The cable with two parallels more has as many strands left of the site and of the mark. -/
theorem IsBandSite.siteOffset_update (h : M.IsBandSite m i a P₀) :
    M.markOffset (Function.update m i (m i + 2)) i P₀ = M.markOffset m i P₀ := by
  simp only [markOffset]
  rcases h.mark with e | e
  · rw [e]
    omega
  · have hlt := h.inRange
    simp only [siteOffset, e, List.take_add_one, List.map_append, List.sum_append,
      List.getElem?_eq_getElem (show P₀ < (levelWord u T.layers (M.point i).1).length by omega),
      Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hne := h.off P₀ _ (Or.inl rfl) (by omega)
      (List.getElem?_eq_getElem (show P₀ < (levelWord u T.layers (M.point i).1).length by omega))
    have : ∀ c : Option (Fin r), c ≠ some i →
        cableBase (Function.update m i (m i + 2)) c = cableBase m c := by
      rintro (_ | c) hc
      · rfl
      · have : c ≠ i := fun e => hc (by rw [e])
        simp [cableBase, this]
    rw [this _ hne]
    omega

/-- A change of the middle stage keeps the stages around it. -/
theorem middleTower_replace {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {μ : ℕ × ℕ → ℕ} {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' : ℕ → ℤ} {γ γ₀ : TowerStage}
    {j : ℕ} {pre post : List TowerStage} {X Z : TowerStage} (hj : j < ls.length)
    (e : middleTower ls base μ P q γ P' q' j = pre ++ ([X, γ₀, Z] ++ post))
    (hl : pre.length = 2 * j) :
    γ = γ₀ ∧ ∀ γ', middleTower ls base μ P q γ' P' q' j = pre ++ ([X, γ', Z] ++ post) := by
  have hlen : ((stateTower ls base μ P q).take (2 * j + 1)).length = 2 * j + 1 := by
    rw [take_stateTower hj.le, List.length_append, length_flatMap_stateLevel hj.le]
    rfl
  have e' : (stateTower ls base μ P q).take (2 * j + 1) ++
      γ :: (stateTower ls base μ P' q').drop (2 * j) = (pre ++ [X]) ++ γ₀ :: (Z :: post) := by
    rw [show (pre ++ [X]) ++ γ₀ :: (Z :: post) = pre ++ ([X, γ₀, Z] ++ post) by simp]
    exact e
  obtain ⟨e₁, e₂⟩ := List.append_inj e' (by simp [hlen, hl])
  obtain ⟨e₂, e₃⟩ := List.cons.inj e₂
  refine ⟨e₂, fun γ' => ?_⟩
  rw [middleTower, e₁, e₃]
  simp

/-- The middle stage of a pair in a state is apart in its degree. -/
theorem IsBandSite.apart_passMiddle (h : M.IsBandSite m i a P₀) {x : ℕ} {e : Bool}
    (hst : IsPassState (M.path i).length x e) {k : Type} [Field k] {β β₁ : List PlanarPiece}
    {δ : ℤ} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ δ)
    (A A₁ : TemperleyLiebB.Diagram (M.midBelow m i x e).sum (M.midAbove m i x e).sum)
    (hA : HasSmoothing k _ ((M.passRows m i a P₀ x e).middle β) A 0)
    (hA₁ : HasSmoothing k _ ((M.passRows m i a P₀ x e).middle β₁) A₁ 0) : IsApart δ A 0 A₁ 0 := by
  obtain ⟨el, er⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
    (h.getElem?_midBelow hst (Or.inr rfl)))
  have s₂ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midAbove hst (Or.inl rfl))
    (h.getElem?_midAbove hst (Or.inr rfl)))
  simp only [List.sum_append, List.sum_cons] at s₁ s₂
  rw [← el, ← er] at s₂
  have em : ∀ γ, (M.passRows m i a P₀ x e).middle γ =
      γ.map (move ((M.midBelow m i x e).take P₀).sum) := fun γ => by
    rw [PassRows.middle, ← h.tops_passLower hst]
    simp [passRows, sideTops, List.map_take]
  have key : ∀ {n n' : ℕ} {D D' : TemperleyLiebB.Diagram n n'} (c d : ℕ),
      n = c + (h.siteWidth + d) → n' = c + (h.siteWidth' + d) →
      HasSmoothing k n (β.map (move c)) D 0 → HasSmoothing k n (β₁.map (move c)) D' 0 →
      IsApart δ D 0 D' 0 := by
    rintro n n' D D' c d rfl rfl hD hD'
    exact hp.apart c d hD hD'
  rw [em] at hA hA₁
  refine key ((M.midBelow m i x e).take P₀).sum ((M.midBelow m i x e).drop (P₀ + 2)).sum ?_ ?_
    hA hA₁
  · rw [s₁, IsBandSite.siteWidth]
    omega
  · rw [s₂, IsBandSite.siteWidth']
    omega

/-- The site with two parallels more on the component. -/
theorem IsBandSite.update (h : M.IsBandSite m i a P₀) :
    M.IsBandSite (Function.update m i (m i + 2)) i a P₀ :=
  ⟨h.place_le.trans (by simp), h.pos, h.lt, h.inRange, h.mark, h.off⟩

variable (M m i) in
/-- No segment is reached at the start. -/
theorem reachedMultiplicity_start : M.reachedMultiplicity m i 0 = segmentBase T.layers m := by
  funext s
  simp [reachedMultiplicity]

variable (M m i) in
/-- All segments are reached at the end. -/
theorem reachedMultiplicity_end : M.reachedMultiplicity m i (M.path i).length =
    segmentBase T.layers (Function.update m i (m i + 2)) := by
  funext s
  simp [reachedMultiplicity, ← M.segmentBase_full (m := m) i s]

/-- The window at the start of the way and that of the cable. -/
theorem IsBandSite.startWin (h : M.IsBandSite m i a P₀) (q q' : ℕ → ℤ) (g g₁ : ℤ)
    (β β₀ : List PlanarPiece) :
      ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
        pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
        Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
        (X.word = [] ∨ Z.word = []) ∧
        X.word ++ β.map (move (M.siteOffset m i P₀)) ++ Z.word =
          (M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀)) ∧
        M.passTower m i a P₀ 0 true q q' g β = pre ++
          ([X, (0, g, β.map (move (M.siteOffset m i P₀))), Z] ++ post) ∧
        M.siteTower m i P₀ q q' g₁ β₀ = pre ++
          ([X₀, (0, g₁, β₀.map (move (M.siteOffset m i P₀))), Z₀] ++ post) := by
  obtain ⟨pre, post, X, Z, X₀, Z₀, up, hl, hup, e₁, e₂, e₃, e₄, e₅, e₆, eX, eZ, eS, eS₀⟩ :=
    h.exists_startWindow q q' g g₁ β β₀
  refine ⟨pre, post, X, Z, X₀, Z₀, hl, e₁, e₂, e₃, e₄, e₅, e₆, ?_, ?_, eS, eS₀⟩
  · rw [eX, eZ]
    cases up <;> simp
  rw [eX, eZ, h.siteOffset_mark, startWord, hup]
  cases up <;> simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc]


/-- The window at the end of the way and that of the cable with two parallels more. -/
theorem IsBandSite.endWin (h : M.IsBandSite m i a P₀) (q q' : ℕ → ℤ) (g g₁ : ℤ)
    (β β₀ : List PlanarPiece) :
      ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
        pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
        Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
        (X.word = [] ∨ Z.word = []) ∧
        X.word ++ β.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)) ++ Z.word =
          (M.endWord m i a P₀ β).map
            (move (M.siteOffset (Function.update m i (m i + 2)) i P₀)) ∧
        M.passTower m i a P₀ (M.path i).length false q q' g β = pre ++
          ([X, (0, g, β.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))), Z] ++
            post) ∧
        M.siteTower (Function.update m i (m i + 2)) i P₀ q q' g₁ β₀ = pre ++
          ([X₀, (0, g₁, β₀.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))), Z₀] ++
            post) := by
  obtain ⟨pre, post, X, Z, X₀, Z₀, up, hl, hup, e₁, e₂, e₃, e₄, e₅, e₆, eX, eZ, eS, eS₀⟩ :=
    h.exists_endWindow q q' g g₁ β β₀
  refine ⟨pre, post, X, Z, X₀, Z₀, hl, e₁, e₂, e₃, e₄, e₅, e₆, ?_, ?_, eS, eS₀⟩
  · rw [eX, eZ]
    cases up <;> simp
  rw [eX, eZ, h.update.siteOffset_mark, h.siteOffset_update, endWord, hup]
  cases up <;> simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc]


variable {k : Type} [Field k]

/-- **The windows of a state and of the cable, cut around the site**: the same stages for all
words, the outer ones straight in the cable. -/
theorem IsBandSite.exists_passCuts (h : M.IsBandSite m i a P₀) {x : ℕ} {e : Bool}
    (hst : IsPassState (M.path i).length x e) (m' : Fin r → ℕ)
    (hν : M.reachedMultiplicity m i x = segmentBase T.layers m')
    (W : List PlanarPiece → List PlanarPiece) (q q' : ℕ → ℤ)
    (R : List PlanarPiece → List PlanarPiece → Prop)
    (win : ∀ (g g₁ : ℤ) (β β₀ : List PlanarPiece),
      ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
        pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
        Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
        R X.word Z.word ∧
        X.word ++ β.map (move (M.siteOffset m' i P₀)) ++ Z.word =
          (W β).map (move (M.siteOffset m' i P₀)) ∧
        M.passTower m i a P₀ x e q q' g β = pre ++
          ([X, (0, g, β.map (move (M.siteOffset m' i P₀))), Z] ++ post) ∧
        M.siteTower m' i P₀ q q' g₁ β₀ = pre ++
          ([X₀, (0, g₁, β₀.map (move (M.siteOffset m' i P₀))), Z₀] ++ post)) :
    ∃ (pre post : List TowerStage) (hX qX hZ qZ : ℤ) (wX wZ : List PlanarPiece),
      pre.length = 2 * (M.point i).1 ∧ R wX wZ ∧
      ∀ (g : ℤ) (β : List PlanarPiece),
        M.siteTower m' i P₀ q q' g β = pre ++ ([(hX, qX, ([] : List PlanarPiece)),
          (0, g, β.map (move (M.siteOffset m' i P₀))), (hZ, qZ, [])] ++ post) ∧
        M.passTower m i a P₀ x e q q' g β = pre ++
          ([(hX, qX, wX), (0, g, β.map (move (M.siteOffset m' i P₀))), (hZ, qZ, wZ)] ++ post) ∧
        (M.passRows m i a P₀ x e).middle β = β.map (move (M.siteOffset m' i P₀)) ∧
        wX ++ β.map (move (M.siteOffset m' i P₀)) ++ wZ =
          (W β).map (move (M.siteOffset m' i P₀)) ∧
        (IsPlanarWord h.siteWidth h.siteWidth' β →
          IsPlanarWord (M.siteStrands m' i) (M.midBelow m i x e).sum wX ∧
          IsPlanarWord (M.midBelow m i x e).sum (M.midAbove m i x e).sum
            (β.map (move (M.siteOffset m' i P₀))) ∧
          IsPlanarWord (M.midAbove m i x e).sum (M.siteStrands m' i) wZ ∧
          towerAfter u.length pre = M.siteStrands m' i ∧
          towerAfter (M.siteStrands m' i) post = v.length) := by
  set j := (M.point i).1 with hj
  obtain ⟨pre, post, X, Z, X₀, Z₀, hl, hX₀, hZ₀, exh, ezh, exq, ezq, hR, -, eS, eS₀⟩ :=
    win 0 0 [] []
  -- the same stages for all words
  obtain ⟨-, hpass⟩ := middleTower_replace h.lt (show middleTower _ _ _ _ _ _ _ _ _ = _ from eS) hl
  obtain ⟨-, hsite⟩ :=
    middleTower_replace h.lt (show middleTower _ _ _ _ _ _ _ _ _ = _ from eS₀) hl
  have all : ∀ (g : ℤ) (β : List PlanarPiece),
      (M.passRows m i a P₀ x e).middle β = β.map (move (M.siteOffset m' i P₀)) ∧
      X.word ++ β.map (move (M.siteOffset m' i P₀)) ++ Z.word =
        (W β).map (move (M.siteOffset m' i P₀)) ∧
      M.passTower m i a P₀ x e q q' g β = pre ++
        ([X, (0, g, β.map (move (M.siteOffset m' i P₀))), Z] ++ post) := by
    intro g β
    obtain ⟨pre', post', X', Z', X₀', Z₀', hl', -, -, -, -, -, -, -, ew, e₁, -⟩ := win g g β []
    obtain ⟨em, hpass'⟩ := middleTower_replace h.lt
      (show middleTower _ _ _ _ _ _ _ _ _ = _ from e₁) hl'
    obtain ⟨rfl, hh⟩ := List.append_inj ((hpass' (0, 0, [])).symm.trans (hpass (0, 0, [])))
      (hl'.trans hl.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact ⟨congrArg (fun γ : TowerStage => γ.2.2) em, ew, e₁⟩
  -- the stages are planar
  set n := M.siteStrands m' i with hn
  obtain ⟨hb, ht⟩ : (sideBottoms (M.passLower m i a x e j)).sum = n ∧
      (sideTops (M.passUpper m i a x e j)).sum = n := by
    obtain ⟨b₁, b₂⟩ := M.multiplicities_siteLevel (m := m') h.pos h.lt
    obtain ⟨d₁, d₂⟩ := sideMultiplicities_base (T := T) (m := m) (m' := m')
      (segmentBase T.layers m') h.lt.le
    refine ⟨(congrArg List.sum ((h.isCutConfig hst).lower _ le_rfl).spec.2.1).trans ?_,
      (congrArg List.sum ((h.isCutConfig hst).upper _ le_rfl h.lt.le).spec.2.2.1).trans ?_⟩
    · rw [hν, d₁, b₁]
    · rw [hν, d₂, b₂]
  set p := (M.midBelow m i x e).sum
  set p' := (M.midAbove m i x e).sum
  have cut : ∀ (g : ℤ) (β : List PlanarPiece) (hβ : IsPlanarWord h.siteWidth h.siteWidth' β),
      IsPlanarWord n p X.word ∧ IsPlanarWord p p' (β.map (move (M.siteOffset m' i P₀))) ∧
        IsPlanarWord p' n Z.word ∧ towerAfter u.length pre = n ∧ towerAfter n post = v.length := by
    intro g β hβ
    obtain ⟨pre', post', hl', e', hpre', hB'⟩ := h.exists_cutWindow q q' hst hβ g
    obtain ⟨em, -, eg⟩ := all g β
    rw [em] at e' hB'
    obtain ⟨rfl, hh⟩ := List.append_inj (e'.symm.trans eg) (hl'.trans hl.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
    obtain ⟨eX, -, eZ, rfl⟩ := hh
    subst eX eZ
    rw [ht] at hB'
    rw [hb] at hpre' hB'
    obtain ⟨s, hcr, -, -⟩ := ((h.isCutConfig hst).lower _ le_rfl).spec
    obtain ⟨s', hcr', -, -⟩ := ((h.isCutConfig hst).upper _ le_rfl h.lt.le).spec
    have hpost : towerAfter n post' = v.length := by
      have := h.towerAfter_passTower hst hβ q q' g
      rw [e', towerAfter_append, hpre', towerAfter_append] at this
      rwa [hB'] at this
    refine ⟨⟨hb ▸ (fits_sideWord (show IsSide (M.passLower m i a x e j) from s)).1,
        wordCrossings_sideWord fun z hz => ?_, ?_⟩, em ▸ h.planar_passMiddle hst hβ,
      ⟨?_, wordCrossings_sideWord fun z hz => ?_, ?_⟩, hpre', hpost⟩
    · exact ((h.isCutConfig hst).lower _ le_rfl).spec.2.2.2 z hz
    · exact hb ▸ (fits_sideWord (show IsSide (M.passLower m i a x e j) from s)).2.trans
        (congrArg List.sum (h.tops_passLower hst))
    · have := (fits_sideWord (show IsSide (M.passUpper m i a x e j) from s')).1
      rwa [show (sideBottoms (M.passUpper m i a x e j)).sum = p' from
        congrArg List.sum (h.bottoms_passUpper hst)] at this
    · exact ((h.isCutConfig hst).upper _ le_rfl h.lt.le).spec.2.2.2 z hz
    · have := (fits_sideWord (show IsSide (M.passUpper m i a x e j) from s')).2
      rwa [ht, show (sideBottoms (M.passUpper m i a x e j)).sum = p' from
        congrArg List.sum (h.bottoms_passUpper hst)] at this
  refine ⟨pre, post, X.hShift, X.qShift, Z.hShift, Z.qShift, X.word, Z.word, hl, hR,
    fun g β => ?_⟩
  obtain ⟨em, ew, eg⟩ := all g β
  refine ⟨?_, eg, em, ew, fun hβ => cut g β hβ⟩
  have eX₀ : X₀ = (X.hShift, X.qShift, ([] : List PlanarPiece)) := by rw [exh, exq, ← hX₀]
  have eZ₀ : Z₀ = (Z.hShift, Z.qShift, ([] : List PlanarPiece)) := by rw [ezh, ezq, ← hZ₀]
  rw [show M.siteTower m' i P₀ q q' g β = _ from hsite _, eX₀, eZ₀]

end TangleMarking

end FoamCat

end
