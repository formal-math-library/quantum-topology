/-
The slides of a turnback read with the cup of the turn at the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledStates

/-!
# Slides with the cup at the mark

The tower with the cup at the mark is that of the state of the way after three changes of windows:
each junction at the cut leaves the cup in a stage of its own, and the two stages of cups join
the middle word.  A slide of the way, carried back along these changes, is a slide of the towers
with the cup at the mark.

## Main definitions

* `FoamCat.TangleMarking.IsStraddleIso`: the three changes.

## Main results

* `FoamCat.exists_threeCut`: lists that differ in three entries.
* `FoamCat.TangleMarking.IsBandSite.exists_straddleIso`: the changes exist.
* `FoamCat.TangleMarking.IsBandSite.exists_straddleSlide`: **slides**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- The entries of two towers outside a window of the isomorphism between them agree. -/
theorem IsWindowIso.outside {k : Type} [CommRing k] {n b pos : ℕ} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {g : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hg : IsWindowIso pos 3 3 g) :
    S'.length = S.length ∧ pos + 3 ≤ S.length ∧
      ∀ t, t < pos ∨ pos + 3 ≤ t → S[t]? = S'[t]? := by
  obtain ⟨_, _, B, B', _, _, _, hB, hB', -, hlift⟩ := hg
  obtain ⟨pre, post, -, -, rfl, rfl, hl, -⟩ := hlift
  refine ⟨by simp [hB, hB'], by simp [hB]; omega, fun t ht => ?_⟩
  rcases ht with ht | ht
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hB, hB']

/-- **Lists that differ in three entries.** -/
theorem exists_threeCut {α : Type*} {S S' : List α} {pos : ℕ} (hlen : S'.length = S.length)
    (hpos : pos + 3 ≤ S.length) (h : ∀ t, t < pos ∨ pos + 3 ≤ t → S[t]? = S'[t]?) :
    ∃ (A Q : List α) (x y z x' y' z' : α), A.length = pos ∧ S = A ++ ([x, y, z] ++ Q) ∧
      S' = A ++ ([x', y', z'] ++ Q) := by
  have cut : ∀ L : List α, (hL : pos + 3 ≤ L.length) →
      L = L.take pos ++ ([L[pos], L[pos + 1], L[pos + 2]] ++ L.drop (pos + 3)) := fun L hL => by
    simp only [List.cons_append, List.nil_append, ← List.drop_eq_getElem_cons,
      List.take_append_drop]
  refine ⟨S.take pos, S.drop (pos + 3), S[pos], S[pos + 1], S[pos + 2], S'[pos], S'[pos + 1],
    S'[pos + 2], by simp; omega, cut S hpos, ?_⟩
  have e₁ : S.take pos = S'.take pos := List.ext_getElem? fun t => by
    rw [List.getElem?_take, List.getElem?_take]
    split
    exacts [h t (Or.inl ‹_›), rfl]
  have e₂ : S.drop (pos + 3) = S'.drop (pos + 3) := List.ext_getElem? fun t => by
    rw [List.getElem?_drop, List.getElem?_drop]
    exact h _ (Or.inr (by omega))
  rw [e₁, e₂]
  exact cut S' (by omega)

/-- **A change of the stages at a cut**: outside a window the entries still agree. -/
theorem outside_replace {α : Type*} {P P' Γ Γ' Δ Δ' Q Q' : List α} {c pos pos' : ℕ}
    (hP : P.length = c) (hP' : P'.length = c) (hΓ : Γ'.length = Γ.length) (hΓ₀ : 1 ≤ Γ.length)
    (hΔ : Δ'.length = Δ.length)
    (h : ∀ t, t < pos' ∨ pos' + 3 ≤ t → (P ++ (Γ ++ Q))[t]? = (P' ++ (Γ' ++ Q'))[t]?)
    (hpos : pos + 3 ≤ c + 1 ∧ pos' = pos ∨
      c + Γ.length ≤ pos' + 1 ∧ pos + Γ.length = pos' + Δ.length)
    (hin : ∀ t, t < Δ.length → c + t < pos ∨ pos + 3 ≤ c + t → Δ[t]? = Δ'[t]?) :
    ∀ t, t < pos ∨ pos + 3 ≤ t → (P ++ (Δ ++ Q))[t]? = (P' ++ (Δ' ++ Q'))[t]? := by
  intro t ht
  have right : ∀ (L R : List α) {t : ℕ}, L.length ≤ t → (L ++ R)[t]? = R[t - L.length]? :=
    fun L R _ h => List.getElem?_append_right h
  rcases Nat.lt_or_ge t c with h₁ | h₁
  · have := h t (by omega)
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at this ⊢
    exact this
  rw [right P _ (by omega), right P' _ (by omega), hP, hP']
  rcases Nat.lt_or_ge (t - c) Δ.length with h₂ | h₂
  · rw [List.getElem?_append_left h₂, List.getElem?_append_left (by omega)]
    exact hin _ h₂ (by omega)
  rw [right Δ _ h₂, right Δ' _ (by omega), hΔ]
  have := h (c + Γ.length + (t - c - Δ.length)) (by omega)
  rw [right P _ (by omega), right P' _ (by omega), hP, hP', right Γ _ (by omega),
    right Γ' _ (by omega), hΓ,
    show c + Γ.length + (t - c - Δ.length) - c - Γ.length = t - c - Δ.length by omega] at this
  exact this

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (a P₀ x : ℕ) (e : Bool)

/-- **The three changes** from the tower with the cup at the mark to the tower of the state of the
way: the two junctions at the cut put the cup in stages of their own, and these join the middle
word. -/
def IsStraddleIso {k : Type} [CommRing k] (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece)
    {hS : towerAfter u.length (M.straddledTower m i a P₀ x e q q' g β) = v.length}
    {hR : towerAfter u.length
      (M.passTower m i a P₀ x e q q' g (M.ringWord m i a P₀ β)) = v.length}
    (κ : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hR) : Prop :=
  let j := (M.point i).1
  let X := stateStage T.layers (cableBase m) (M.passLower m i a x e) q j
  let Z := stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' j
  let Xs := stateStage T.layers (cableBase m) (M.straddleLower m i a x e) q j
  let Zs := stateStage T.layers (cableBase m) (M.straddleUpper m i a x e) q' j
  let γ : TowerStage := (0, g, (M.passRows m i a P₀ x e).middle β)
  let γ' : TowerStage := (0, g, (M.passRows m i a P₀ x e).middle (M.ringWord m i a P₀ β))
  let τ := M.markStage m i a P₀ x e
  ∃ (pre post : List TowerStage)
    (h₁ : towerAfter u.length (pre ++ ([X, τ false, γ, Zs] ++ post)) = v.length)
    (h₂ : towerAfter u.length (pre ++ ([X, τ false, γ, τ true, Z] ++ post)) = v.length)
    (A : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ h₁)
    (B : towerArrow k u.length _ h₁ ⟶ towerArrow k u.length _ h₂)
    (C : towerArrow k u.length _ h₂ ⟶ towerArrow k u.length _ hR),
    pre.length = 2 * j ∧
    M.straddledTower m i a P₀ x e q q' g β = pre ++ ([Xs, γ, Zs] ++ post) ∧
    M.passTower m i a P₀ x e q q' g (M.ringWord m i a P₀ β) = pre ++ ([X, γ', Z] ++ post) ∧
    IsWindowIso (2 * j) 1 2 A ∧ IsWindowIso (2 * j + 3) 1 2 B ∧ IsWindowIso (2 * j + 1) 3 1 C ∧
    κ = A ≫ B ≫ C

variable {M m i a P₀ x e} {k : Type} [Field k] {q q' : ℕ → ℤ} {g : ℤ} {β : List PlanarPiece}

/-- The three changes together change the three stages at the cut. -/
theorem IsStraddleIso.isWindowIso
    {hS : towerAfter u.length (M.straddledTower m i a P₀ x e q q' g β) = v.length}
    {hR : towerAfter u.length
      (M.passTower m i a P₀ x e q q' g (M.ringWord m i a P₀ β)) = v.length}
    {κ : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hR}
    (hκ : M.IsStraddleIso m i a P₀ x e q q' g β κ) :
    IsWindowIso (2 * (M.point i).1) 3 3 κ := by
  obtain ⟨pre, post, h₁, h₂, A, B, C, hl, eS, -, hA, hB, hC, rfl⟩ := hκ
  refine (hA.widen (lo := 2 * (M.point i).1) (L := 3) (L' := 4) le_rfl (by omega)
    (by rw [eS]; simp; omega) (by omega)).comp ((hB.widen (lo := 2 * (M.point i).1) (L := 4)
      (L' := 5) (by omega) (by omega) (by simp; omega) (by omega)).comp
      (hC.widen (lo := 2 * (M.point i).1) (L := 5) (L' := 3) (by omega) (by omega)
        (by simp; omega) (by omega)))

variable (h : M.IsBandSite m i a P₀)
include h

/-- **The changes exist.** -/
theorem IsBandSite.exists_straddleIso (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ)
    (g : ℤ)
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) :
    ∃ κ : towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g) ⟶
        h.passArrow k hst q q' g (h.planar_ringWord hβ),
      M.IsStraddleIso m i a P₀ x e q q' g β κ := by
  set j := (M.point i).1 with hj
  set γ : TowerStage := (0, g, (M.passRows m i a P₀ x e).middle β) with hγ
  set γ' : TowerStage := (0, g, (M.passRows m i a P₀ x e).middle (M.ringWord m i a P₀ β)) with hγ'
  obtain ⟨pre, post, hl, rfl, eS, eR⟩ := middleTower_surgery_middle (γ := γ) (γ₁ := γ')
    (μ := M.reachedMultiplicity m i x) (base := cableBase m)
    (P := M.straddleLower m i a x e) (Q := M.passLower m i a x e) (q := q) (s := q)
    (P' := M.straddleUpper m i a x e) (Q' := M.passUpper m i a x e) (q' := q') (s' := q')
    (j := j) h.lt (fun l hl => (straddle_off hl.ne).1) (fun _ _ => rfl)
    (fun l hl => (straddle_off hl.ne').2) fun _ _ => rfl
  obtain ⟨-, -, -, w₀, w₁⟩ := h.straddle_stack hst
  obtain ⟨l₀, l₁, e₀, e₁⟩ := h.markLevels hst
  have hc := h.isCutConfig_straddle hst
  have hp := h.isCutConfig hst
  have hsp := hc.lower _ le_rfl
  have hsu := hc.upper _ le_rfl h.lt.le
  have hpp := hp.lower _ le_rfl
  have hpu := hp.upper _ le_rfl h.lt.le
  simp only [if_true] at hsp hsu hpp hpu
  set A := belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j
  set B := aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j
  have planar : ∀ {A B : List ℕ} {W : ℕ × ℕ → List PlanarPiece},
      IsLevel (levelWord u T.layers j) A B W j →
      IsPlanarWord A.sum B.sum (sideWord (levelPieces (levelWord u T.layers j) A B W j)) :=
    fun {A B W} hl => by
      obtain ⟨s, eb, et, hcr⟩ := hl.spec
      obtain ⟨f, f'⟩ := fits_sideWord (show IsSide _ from s)
      rw [eb] at f f'
      rw [et] at f'
      exact ⟨f, wordCrossings_sideWord hcr, f'⟩
  have pXs : IsPlanarWord A.sum (M.straddleMid m i x e).sum
      (sideWord (M.straddleLower m i a x e j)) := by
    simpa [straddleLower, lowerPieces, j] using planar hsp
  have pZs : IsPlanarWord (M.straddleMid m i x e).sum B.sum
      (sideWord (M.straddleUpper m i a x e j)) := by
    simpa [straddleUpper, upperPieces, j] using planar hsu
  have pX : IsPlanarWord A.sum (M.midBelow m i x e).sum (sideWord (M.passLower m i a x e j)) := by
    simpa [passLower, lowerPieces, j] using planar hpp
  have pZ : IsPlanarWord (M.midAbove m i x e).sum B.sum (sideWord (M.passUpper m i a x e j)) := by
    simpa [passUpper, upperPieces, j] using planar hpu
  have p₀ : IsPlanarWord (M.midBelow m i x e).sum (M.straddleMid m i x e).sum
      (M.markStage m i a P₀ x e false).word := e₀ ▸ planar l₀
  have p₁ : IsPlanarWord (M.straddleMid m i x e).sum (M.midAbove m i x e).sum
      (M.markStage m i a P₀ x e true).word := e₁ ▸ planar l₁
  have pγ := h.planar_straddleMiddle hst hβ
  set X := stateStage T.layers (cableBase m) (M.passLower m i a x e) q j
  set Z := stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' j
  set Xs := stateStage T.layers (cableBase m) (M.straddleLower m i a x e) q j
  set Zs := stateStage T.layers (cableBase m) (M.straddleUpper m i a x e) q' j
  set τ := M.markStage m i a P₀ x e
  set pre := (List.range j).flatMap (stateLevel T.layers (cableBase m)
    (M.reachedMultiplicity m i x) (M.straddleLower m i a x e) q)
  have hpre : towerAfter u.length pre = A.sum := by
    refine ((hc.isMiddle rfl T.isPath (γ := γ) pγ.after).towerAfter_below le_rfl).trans ?_
    simp only [lowerPieces, if_true]
    rw [hsp.spec.2.1]
  have after : ∀ {n n' : ℕ} {s : TowerStage}, IsPlanarWord n n' s.word →
      towerAfter n [s] = n' := fun hs => hs.after
  have hXs : towerAfter A.sum [Xs] = (M.straddleMid m i x e).sum := pXs.after
  have hZs : towerAfter (M.straddleMid m i x e).sum [Zs] = B.sum := pZs.after
  have hX : towerAfter A.sum [X] = (M.midBelow m i x e).sum := pX.after
  have hZ : towerAfter (M.midAbove m i x e).sum [Z] = B.sum := pZ.after
  have h3 : towerAfter A.sum [Xs, γ, Zs] = B.sum :=
    towerAfter_window (B := [Xs]) hXs (towerAfter_window (B := [γ]) (after pγ) hZs)
  have hpost : towerAfter B.sum post = v.length := by
    have := h.towerAfter_straddledTower hst hβ q q' g
    rw [show M.straddledTower m i a P₀ x e q q' g β = _ from eS, towerAfter_append, hpre,
      towerAfter_append, h3] at this
    exact this
  have hlo : towerAfter A.sum [X, τ false] = (M.straddleMid m i x e).sum :=
    towerAfter_window (B := [X]) hX (post := [τ false]) (after p₀)
  have hhi : towerAfter (M.straddleMid m i x e).sum [τ true, Z] = B.sum :=
    towerAfter_window (B := [τ true]) (after p₁) (post := [Z]) hZ
  have h4 : towerAfter A.sum [X, τ false, γ, Zs] = B.sum :=
    towerAfter_window (B := [X, τ false]) hlo (towerAfter_window (B := [γ]) (after pγ) hZs)
  have h5 : towerAfter A.sum [X, τ false, γ, τ true, Z] = B.sum :=
    towerAfter_window (B := [X, τ false]) hlo (towerAfter_window (B := [γ]) (after pγ) hhi)
  have h₁ : towerAfter u.length (pre ++ ([X, τ false, γ, Zs] ++ post)) = v.length :=
    towerAfter_window hpre (towerAfter_window h4 hpost)
  have h₂ : towerAfter u.length (pre ++ ([X, τ false, γ, τ true, Z] ++ post)) = v.length :=
    towerAfter_window hpre (towerAfter_window h5 hpost)
  have hb : junctionBalance T.layers (cableBase m) j = 0 := if_neg h.pos.ne'
  obtain ⟨Fa, hFa⟩ := exists_windowIso (k := k)
    (hS := h.towerAfter_straddledTower hst hβ q q' g) (hS' := h₁) (B := [Xs]) (B' := [X, τ false])
    (m := A.sum) (c := (M.straddleMid m i x e).sum) (pre := pre) (post := [γ, Zs] ++ post) hXs hlo
    (.of_wordMove (by simpa [stagesWord, Xs, X, τ, stateStage, TowerStage.word] using w₀))
    (by
      have := pXs.crossings; have := pX.crossings; have := p₀.crossings
      simp [stagesHShift, stagesWord, Xs, X, τ, markStage, stateStage, TowerStage.word,
        TowerStage.hShift, hb] at *
      omega)
    (by
      simp [stagesHShift, stagesQShift, Xs, X, τ, markStage, stateStage, TowerStage.hShift,
        TowerStage.qShift])
    (by rw [show M.straddledTower m i a P₀ x e q q' g β = _ from eS]; simp [pre, Xs, γ, Zs])
    (by simp) hpre (towerAfter_window (B := [γ, Zs]) (post := post)
      (towerAfter_window (B := [γ]) (after pγ) (post := [Zs]) hZs) hpost)
  obtain ⟨Fb, hFb⟩ := exists_windowIso (k := k) (hS := h₁) (hS' := h₂) (B := [Zs])
    (B' := [τ true, Z]) (m := (M.straddleMid m i x e).sum) (c := B.sum)
    (pre := pre ++ [X, τ false, γ]) (post := post) hZs hhi
    (.of_wordMove (by simpa [stagesWord, Zs, Z, τ, stateStage, TowerStage.word] using w₁))
    (by
      have := pZs.crossings; have := pZ.crossings; have := p₁.crossings
      simp [stagesHShift, stagesWord, Zs, Z, τ, markStage, stateStage, TowerStage.word,
        TowerStage.hShift, hb] at *
      omega)
    (by
      simp [stagesHShift, stagesQShift, Zs, Z, τ, markStage, stateStage, TowerStage.hShift,
        TowerStage.qShift])
    (by simp) (by simp)
    (by rw [towerAfter_append, hpre]
        exact towerAfter_window (B := [X, τ false]) hlo (post := [γ]) (after pγ))
    hpost
  have hmid : towerAfter (M.midBelow m i x e).sum [γ'] = (M.midAbove m i x e).sum :=
    (h.planar_passMiddle hst (h.planar_ringWord hβ)).after
  obtain ⟨Fc, hFc⟩ := exists_windowIso (k := k) (hS := h₂)
    (hS' := h.towerAfter_passTower hst (h.planar_ringWord hβ) q q' g)
    (B := [τ false, γ, τ true]) (B' := [γ']) (pre := pre ++ [X]) (post := [Z] ++ post)
    (m := (M.midBelow m i x e).sum) (c := (M.midAbove m i x e).sum)
    (towerAfter_window (B := [τ false]) (after p₀) (post := [γ, τ true])
      (towerAfter_window (B := [γ]) (after pγ) (post := [τ true]) (after p₁))) hmid
    (.of_eq (by
      simp [stagesWord, τ, γ, γ', TowerStage.word, middle_ringWord_split, List.append_assoc]))
    (by
      have := (h.planar_passMiddle hst (h.planar_ringWord hβ)).crossings
      have := pγ.crossings
      simp only [stagesHShift, stagesWord, List.flatMap_cons, List.flatMap_nil,
        wordCrossings_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        TowerStage.word, TowerStage.hShift, γ, γ'] at *
      have := p₀.crossings; have := p₁.crossings
      simp [τ, markStage, wordCrossings_nil] at *
      omega)
    (by simp [stagesHShift, stagesQShift, τ, γ, γ', markStage, TowerStage.hShift,
      TowerStage.qShift])
    (by simp) (by rw [show M.passTower m i a P₀ x e q q' g (M.ringWord m i a P₀ β) = _ from eR]
                  simp [pre, X, γ', Z])
    (by rw [towerAfter_append, hpre]; exact hX)
    (towerAfter_window (B := [Z]) hZ hpost)
  simp only [List.length_cons, List.length_nil, List.length_append, hl] at hFa hFb hFc
  exact ⟨Fa ≫ Fb ≫ Fc, pre, post, h₁, h₂, Fa, Fb, Fc, hl, eS, eR, hFa, hFb, hFc, rfl⟩

omit h in
/-- **A slide leaves the other half of the cut**: its junction at the cut stays unless its layer
is next to it. -/
theorem slide_halves (hx : x < (M.path i).length) :
    (((M.path i)[x]).1 + 1 ≠ (M.point i).1 →
      M.passLower m i a (x + 1) false (M.point i).1 = M.passLower m i a x true (M.point i).1) ∧
    (((M.path i)[x]).1 ≠ (M.point i).1 →
      M.passUpper m i a (x + 1) false (M.point i).1 = M.passUpper m i a x true (M.point i).1) := by
  obtain ⟨eM, eM', -, -⟩ :=
    IsBandSite.middle_slide (M := M) (m := m) (a := a) (P₀ := 0) hx []
  obtain ⟨σ, hσ, -, tσ, dσ⟩ := M.exists_pathSegment i hx
  obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
  set i₀ := ((M.path i)[x]).1
  set j := (M.point i).1
  have hne : σ.tail ≠ σ.head := (isEnd_layerSegments hσ').2
  have hν : ∀ l t, l ≠ i₀ →
      M.reachedMultiplicity m i (x + 1) (l, t) = M.reachedMultiplicity m i x (l, t) := by
    intro l t hlt
    have hmem : (l, t) ∈ (M.path i).take (x + 1) ↔ (l, t) ∈ (M.path i).take x := by
      rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hx]
      refine or_iff_left fun e => ?_
      simp only [Option.toList_some, List.mem_singleton] at e
      exact hlt (congrArg Prod.fst e)
    simp only [reachedMultiplicity, hmem]
  have runs : ∀ Q, Q = σ.tail ∨ Q = σ.head → (Q.1 = i₀ ∨ Q.1 = i₀ + 1) ∧
      M.runsUp Q = if Q.1 = i₀ then decide (σ.tail = Q) else decide (σ.head = Q) := by
    intro Q hQ
    have hQ' : σ.tail = Q ∨ σ.head = Q := hQ.imp Eq.symm Eq.symm
    refine ⟨?_, ?_⟩
    · rcases ((isEnd_layerSegments hσ').1 Q).1 hQ' with ⟨e, -⟩ | ⟨e, -⟩
      exacts [Or.inl e, Or.inr e]
    · simp only [runsUp, strand_of_end T.isPath hσ hQ', i₀]
      rfl
  have words : ∀ Q : ℕ × ℕ, Q.1 = j →
      (i₀ + 1 ≠ j → M.turnBelow i a x true Q = [] ∧ M.turnBelow i a (x + 1) false Q = []) ∧
      (i₀ ≠ j → M.turnAbove i a x true Q = [] ∧ M.turnAbove i a (x + 1) false Q = []) := by
    intro Q hQ
    simp only [turnBelow, turnAbove, ← tσ, ← dσ]
    by_cases hT : Q = σ.tail
    · obtain ⟨h₁, h₂⟩ := runs Q (Or.inl hT)
      have hH : Q ≠ σ.head := hT ▸ hne
      simp only [hH, false_and, if_false, and_true, ← hT, decide_true,
        decide_eq_false (Ne.symm hH)] at h₂ ⊢
      constructor <;> intro hne' <;>
        refine if_neg fun e => ?_ <;> have := e.2 hQ <;> rw [h₂] at this
      · rw [if_pos (by omega)] at this
        simp at this
      · rw [if_neg (by omega)] at this
        simp at this
    · by_cases hH : Q = σ.head
      · obtain ⟨h₁, h₂⟩ := runs Q (Or.inr hH)
        simp only [hT, false_and, if_false, true_and, ← hH, decide_true,
          decide_eq_false (Ne.symm hT)] at h₂ ⊢
        constructor <;> intro hne' <;>
          refine if_neg fun e => ?_ <;> have := e hQ <;> rw [h₂] at this
        · rw [if_pos (by omega)] at this
          simp at this
        · rw [if_neg (by omega)] at this
          simp at this
      · simp [hT, hH]
  constructor <;> intro hij
  · simp only [passLower, lowerPieces, if_true, eM, j]
    rw [belowMultiplicities_congr fun l t (e : l + 1 = j) => hν l t (by omega)]
    exact levelPieces_congr_words fun P _ _ => by
      rw [((words (j, P) rfl).1 hij).1, ((words (j, P) rfl).1 hij).2]
  · simp only [passUpper, upperPieces, if_true, eM', j]
    rw [aboveMultiplicities_congr_level fun t => hν j t (Ne.symm hij)]
    exact levelPieces_congr_words fun P _ _ => by
      rw [((words (j, P) rfl).2 hij).1, ((words (j, P) rfl).2 hij).2]

/-- **Slides with the cup at the mark**: a slide of the way followed back along the changes. -/
theorem IsBandSite.exists_straddleSlide (hx : x < (M.path i).length)
    (hst : IsPassState (M.path i).length x true)
    (hst' : IsPassState (M.path i).length (x + 1) false)
    {hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β}
    {pos : ℕ} (hpos : pos = if ((M.path i)[x]).1 < (M.point i).1 then 2 * ((M.path i)[x]).1
      else 2 * ((M.path i)[x]).1 + 2)
    {φ : h.passArrow k hst q q' g (h.planar_ringWord hβ) ⟶
      h.passArrow k hst' q q' g (h.planar_ringWord hβ)} (hφ : IsWindowIso pos 3 3 φ)
    {κ : towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g) ⟶
      h.passArrow k hst q q' g (h.planar_ringWord hβ)}
    (hκ : M.IsStraddleIso m i a P₀ x true q q' g β κ) :
    ∃ (u₁ : towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g) ⟶
        towerArrow k u.length _ (h.towerAfter_straddledTower hst' hβ q q' g))
      (κ' : towerArrow k u.length _ (h.towerAfter_straddledTower hst' hβ q q' g) ⟶
        h.passArrow k hst' q q' g (h.planar_ringWord hβ)),
      IsWindowIso pos 3 3 u₁ ∧ M.IsStraddleIso m i a P₀ (x + 1) false q q' g β κ' ∧
        u₁ ≫ κ' = κ ≫ φ := by
  obtain ⟨κ₀, hκ₀⟩ := h.exists_straddleIso (k := k) hst' q q' g hβ
  obtain ⟨pre', post', h₁', h₂', A₀, B₀, C₀, hl', eS', eR', hA₀, hB₀, hC₀, -⟩ := hκ₀
  obtain ⟨pre, post, h₁, h₂, A, B, C, hl, eS, eR, hA, hB, hC, rfl⟩ := hκ
  obtain ⟨s₀, s₁⟩ := slide_halves (m := m) (a := a) hx
  obtain ⟨-, c₀, c₁, -, -⟩ := h.straddle_stack hst
  obtain ⟨-, d₀, d₁, -, -⟩ := h.straddle_stack hst'
  obtain ⟨eM, eM', -, -⟩ := middle_slide (M := M) (m := m) (a := a) (P₀ := P₀) hx []
  have eγ := fun w => (middle_slide (M := M) (m := m) (a := a) (P₀ := P₀) hx w).2.2.2 h
  have eτ : M.markStage m i a P₀ (x + 1) false = M.markStage m i a P₀ x true := by
    funext b
    simp only [markStage, eγ]
  have emid : M.straddleMid m i (x + 1) false = M.straddleMid m i x true := by
    simp only [straddleMid, eM, eM']
  set i₀ := ((M.path i)[x]).1
  set j := (M.point i).1
  have eX : i₀ + 1 ≠ j →
      stateStage T.layers (cableBase m) (M.passLower m i a (x + 1) false) q j =
        stateStage T.layers (cableBase m) (M.passLower m i a x true) q j ∧
      stateStage T.layers (cableBase m) (M.straddleLower m i a (x + 1) false) q j =
        stateStage T.layers (cableBase m) (M.straddleLower m i a x true) q j := fun hne => by
    simp only [stateStage, c₀, d₀, s₀ hne, eM, emid, j, and_self]
  have eZ : i₀ ≠ j →
      stateStage T.layers (cableBase m) (M.passUpper m i a (x + 1) false) q' j =
        stateStage T.layers (cableBase m) (M.passUpper m i a x true) q' j ∧
      stateStage T.layers (cableBase m) (M.straddleUpper m i a (x + 1) false) q' j =
        stateStage T.layers (cableBase m) (M.straddleUpper m i a x true) q' j := fun hne => by
    simp only [stateStage, c₁, d₁, s₁ hne, eM', emid, j, and_self]
  obtain ⟨el, ehi, out⟩ := hφ.outside
  rw [eR, eR'] at el out
  rw [eR] at ehi
  simp only [List.length_append, List.length_cons, List.length_nil, hl, hl'] at el ehi
  -- the cut of the last change
  have key : ∀ {Δ Δ' : List TowerStage} {pos₁ : ℕ}, Δ'.length = Δ.length →
      (pos + 3 ≤ 2 * j + 1 ∧ pos₁ = pos ∨
        2 * j + 2 ≤ pos ∧ pos₁ + 3 = pos + Δ.length) →
      pos₁ + 3 ≤ 2 * j + Δ.length + post.length →
      (∀ t, t < Δ.length → 2 * j + t < pos₁ ∨ pos₁ + 3 ≤ 2 * j + t → Δ[t]? = Δ'[t]?) →
      ∃ (A₁ Q₁ : List TowerStage) (a₁ b₁ c₁ a₂ b₂ c₂ : TowerStage), A₁.length = pos₁ ∧
        pre ++ (Δ ++ post) = A₁ ++ ([a₁, b₁, c₁] ++ Q₁) ∧
        pre' ++ (Δ' ++ post') = A₁ ++ ([a₂, b₂, c₂] ++ Q₁) := by
    intro Δ Δ' pos₁ hΔ hp hlen hin
    refine exists_threeCut (by simp [hl, hl', hΔ]; omega) (by simp [hl]; omega)
      (outside_replace hl hl' (by simp) (by simp) hΔ out (by simp; omega) hin)
  have range : pos + 3 ≤ 2 * j + 1 ∧ i₀ < j ∧ pos = 2 * i₀ ∨
      2 * j + 2 ≤ pos ∧ j ≤ i₀ ∧ pos = 2 * i₀ + 2 := by
    rcases Nat.lt_or_ge i₀ j with hij | hij
    · rw [if_pos hij] at hpos
      exact Or.inl ⟨by omega, hij, hpos⟩
    · rw [if_neg (by omega)] at hpos
      exact Or.inr ⟨by omega, hij, hpos⟩
  -- through the change of the middle word
  obtain ⟨p₁, p₂, sb, sa⟩ : ∃ p₁ p₂, (i₀ < j → p₂ = pos ∧ p₁ = pos) ∧
      (j ≤ i₀ → p₂ = pos + 2 ∧ p₁ = pos + 1) := by
    rcases Nat.lt_or_ge i₀ j with hij | hij
    · exact ⟨pos, pos, fun _ => ⟨rfl, rfl⟩, fun h' => absurd hij (by omega)⟩
    · exact ⟨pos + 1, pos + 2, fun h' => absurd hij (by omega), fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨P₂, Q₂, x₂, y₂, z₂, x₂', y₂', z₂', hP₂, e₂, e₂'⟩ := key (pos₁ := p₂)
    (Δ := [stateStage T.layers (cableBase m) (M.passLower m i a x true) q j,
      M.markStage m i a P₀ x true false, (0, g, (M.passRows m i a P₀ x true).middle β),
      M.markStage m i a P₀ x true true,
      stateStage T.layers (cableBase m) (M.passUpper m i a x true) q' j])
    (Δ' := [stateStage T.layers (cableBase m) (M.passLower m i a (x + 1) false) q j,
      M.markStage m i a P₀ (x + 1) false false,
      (0, g, (M.passRows m i a P₀ (x + 1) false).middle β),
      M.markStage m i a P₀ (x + 1) false true,
      stateStage T.layers (cableBase m) (M.passUpper m i a (x + 1) false) q' j])
    (by simp only [List.length_cons])
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | _ | _ | t
      · simp [(eX (by omega)).1]
      iterate 3 simp [eτ, eγ]
      · simp [(eZ (by omega)).1]
      · simp only [List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u₂, C₁, hu₂, hC₁, eC⟩ := exists_windowConjugate (pos := p₂) e₂ e₂' hP₂ hC hC₀ hφ
    (by omega)
  -- through the change of the upper junction
  obtain ⟨P₁, Q₁, x₁, y₁, z₁, x₁', y₁', z₁', hP₁, e₁, e₁'⟩ := key (pos₁ := p₁)
    (Δ := [stateStage T.layers (cableBase m) (M.passLower m i a x true) q j,
      M.markStage m i a P₀ x true false, (0, g, (M.passRows m i a P₀ x true).middle β),
      stateStage T.layers (cableBase m) (M.straddleUpper m i a x true) q' j])
    (Δ' := [stateStage T.layers (cableBase m) (M.passLower m i a (x + 1) false) q j,
      M.markStage m i a P₀ (x + 1) false false,
      (0, g, (M.passRows m i a P₀ (x + 1) false).middle β),
      stateStage T.layers (cableBase m) (M.straddleUpper m i a (x + 1) false) q' j])
    (by simp only [List.length_cons])
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | _ | t
      · simp [(eX (by omega)).1]
      iterate 2 simp [eτ, eγ]
      · simp [(eZ (by omega)).2]
      · simp only [List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u₁, B₁, hu₁, hB₁, eB⟩ := exists_windowConjugate (pos := p₁) e₁ e₁' hP₁ hB hB₀ hu₂
    (by omega)
  -- through the change of the lower junction
  obtain ⟨P₃, Q₃, x₃, y₃, z₃, x₃', y₃', z₃', hP₃, e₃, e₃'⟩ := key (pos₁ := pos)
    (Δ := [stateStage T.layers (cableBase m) (M.straddleLower m i a x true) q j,
      (0, g, (M.passRows m i a P₀ x true).middle β),
      stateStage T.layers (cableBase m) (M.straddleUpper m i a x true) q' j])
    (Δ' := [stateStage T.layers (cableBase m) (M.straddleLower m i a (x + 1) false) q j,
      (0, g, (M.passRows m i a P₀ (x + 1) false).middle β),
      stateStage T.layers (cableBase m) (M.straddleUpper m i a (x + 1) false) q' j])
    (by simp only [List.length_cons])
    (range.imp (fun h => ⟨h.1, rfl⟩) fun h => ⟨h.1, rfl⟩)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | t
      · simp [(eX (by omega)).2]
      · simp [eγ]
      · simp [(eZ (by omega)).2]
      · simp only [List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u₀, A₁, hu₀, hA₁, eA⟩ := exists_windowConjugate (pos := pos) (eS.trans e₃)
    (eS'.trans e₃') hP₃ hA hA₀ hu₁ (by omega)
  refine ⟨u₀, A₁ ≫ B₁ ≫ C₁, hu₀,
    ⟨pre', post', h₁', h₂', A₁, B₁, C₁, hl', eS', eR', hA₁, hB₁, hC₁, rfl⟩, ?_⟩
  rw [reassoc_of% eA, reassoc_of% eB, eC]
  simp

end TangleMarking

end FoamCat

end
