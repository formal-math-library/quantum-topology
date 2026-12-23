/-
The steps of a turnback round a component past a word on two bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteDots

/-!
# The steps of the way

A slide moves the turnback along one segment by one isomorphism of windows away from the middle
stage, the same for every word on the two bundles, so it commutes exactly with the maps of that
stage.  At a point of the level of the mark a second step carries the turnback across the middle
stage; it is an isomorphism of three planar stages and commutes with those maps up to units.
Both pass the dots at the points of the two bundles exactly.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_passSlide`: slides.
* `FoamCat.TangleMarking.IsBandSite.exists_passTransfer`: the steps across the cut.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ x : ℕ} (h : M.IsBandSite m i a P₀)
  {k : Type} [Field k] (q q' : ℕ → ℤ)

/-- The multiplicities and the middle word do not change in a slide. -/
theorem middle_slide (hx : x < (M.path i).length) (β : List PlanarPiece) :
    M.midBelow m i (x + 1) false = M.midBelow m i x true ∧
      M.midAbove m i (x + 1) false = M.midAbove m i x true ∧
      (IsPassState (M.path i).length x true ∧ IsPassState (M.path i).length (x + 1) false) ∧
      (M.IsBandSite m i a P₀ → (M.passRows m i a P₀ (x + 1) false).middle β =
        (M.passRows m i a P₀ x true).middle β) := by
  have e₁ : M.midBelow m i (x + 1) false = M.midBelow m i x true := by
    simp [midBelow, midMultiplicity]
  have s₁ : IsPassState (M.path i).length x true := by simpa [IsPassState] using hx
  have s₂ : IsPassState (M.path i).length (x + 1) false := by simp [IsPassState]; omega
  refine ⟨e₁, by simp [midAbove, midMultiplicity], ⟨s₁, s₂⟩, fun h => ?_⟩
  have t₁ := h.tops_passLower s₁
  have t₂ := h.tops_passLower s₂
  simp only [sideTops] at t₁ t₂
  simp only [PassRows.middle, passRows, sideTops, List.map_take, t₁, t₂, e₁]

/-- **A slide**: one isomorphism of windows for every word on the two bundles, so a family that
commutes exactly with the maps of the middle stage. -/
theorem exists_passSlide (hx : x < (M.path i).length)
    (hst : IsPassState (M.path i).length x true)
    (hst' : IsPassState (M.path i).length (x + 1) false) :
    ∃ (pos : ℕ) (B B' : List TowerStage) (n c : ℕ) (hB : towerAfter n B = c)
      (hB' : towerAfter n B' = c) (G : towerArrow k n B hB ⟶ towerArrow k n B' hB')
      (φ : h.PassFamily k hst hst' q q'),
      IsIso G ∧ (∀ g β hβ, IsLift pos G (φ g β hβ)) ∧ (∀ g β hβ, IsIso (φ g β hβ)) ∧
        h.IsNaturalPass φ ∧ h.IsDotPass φ ∧ B.length = 3 ∧ B'.length = 3 ∧
        pos = (if ((M.path i)[x]).1 < (M.point i).1 then 2 * ((M.path i)[x]).1
          else 2 * ((M.path i)[x]).1 + 2) := by
  obtain ⟨σ, hσ, -, tσ, dσ⟩ := M.exists_pathSegment i hx
  obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
  set i₀ := ((M.path i)[x]).1
  obtain ⟨hi₀, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  set j := (M.point i).1
  obtain ⟨eM, eM', -, -⟩ := middle_slide (M := M) (m := m) (a := a) (P₀ := P₀) hx []
  have hν : ∀ l t, l ≠ i₀ →
      M.reachedMultiplicity m i x (l, t) = M.reachedMultiplicity m i (x + 1) (l, t) := by
    intro l t hlt
    have hmem : (l, t) ∈ (M.path i).take (x + 1) ↔ (l, t) ∈ (M.path i).take x := by
      rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hx]
      refine or_iff_left fun e => ?_
      simp only [Option.toList_some, List.mem_singleton] at e
      exact hlt (congrArg Prod.fst e)
    simp only [reachedMultiplicity, hmem]
  -- the ends of the segment and the strands there
  have hne : σ.tail ≠ σ.head := (isEnd_layerSegments hσ').2
  have ends : ∀ Q, Q = σ.tail ∨ Q = σ.head →
      (Q.1 = i₀ ∨ Q.1 = i₀ + 1) ∧
      (M.runsUp Q = if Q.1 = i₀ then decide (σ.tail = Q) else decide (σ.head = Q)) := by
    intro Q hQ
    have hQ' : σ.tail = Q ∨ σ.head = Q := hQ.imp Eq.symm Eq.symm
    refine ⟨?_, ?_⟩
    · rcases ((isEnd_layerSegments hσ').1 Q).1 hQ' with ⟨e, -⟩ | ⟨e, -⟩
      exacts [Or.inl e, Or.inr e]
    · simp only [runsUp, strand_of_end T.isPath hσ hQ', i₀]
      rfl
  have turn : ∀ Q : ℕ × ℕ, (Q.1 = j → (i₀ < j → Q.1 = i₀ + 1) ∧ (j ≤ i₀ → Q.1 = i₀) ∨
        (Q ≠ σ.tail ∧ Q ≠ σ.head)) := by
    intro Q hQj
    by_cases hQ : Q = σ.tail ∨ Q = σ.head
    · have := (ends Q hQ).1
      exact Or.inl ⟨fun _ => by omega, fun _ => by omega⟩
    · exact Or.inr (not_or.1 hQ)
  have words : ∀ Q : ℕ × ℕ,
      (i₀ < j → Q.1 ≤ j →
        M.turnBelow i a x true Q = (if Q = σ.tail then [.cap a] else []) ∧
          M.turnBelow i a (x + 1) false Q = (if Q = σ.head then [.cap a] else [])) ∧
      (i₀ < j → j ≤ Q.1 →
        M.turnAbove i a x true Q = [] ∧ M.turnAbove i a (x + 1) false Q = []) ∧
      (j ≤ i₀ → j ≤ Q.1 →
        M.turnAbove i a x true Q = (if Q = σ.tail then [.cap a] else []) ∧
          M.turnAbove i a (x + 1) false Q = (if Q = σ.head then [.cap a] else [])) ∧
      (j ≤ i₀ → Q.1 ≤ j →
        M.turnBelow i a x true Q = [] ∧ M.turnBelow i a (x + 1) false Q = []) := by
    intro Q
    simp only [turnBelow, turnAbove, ← tσ, ← dσ]
    by_cases hT : Q = σ.tail
    · obtain ⟨h₁, h₂⟩ := ends Q (Or.inl hT)
      have hH : Q ≠ σ.head := hT ▸ hne
      simp only [hH, false_and, if_false, and_true]
      simp only [← hT, decide_true, decide_eq_false (Ne.symm hH), true_and] at h₂ ⊢
      refine ⟨fun a₁ a₂ => if_pos fun e => ?_, fun a₁ a₂ => if_neg fun e => ?_,
        fun a₁ a₂ => if_pos fun e => ?_, fun a₁ a₂ => if_neg fun e => ?_⟩
      · rw [h₂, if_neg (by omega)]
        simp
      · have := e (by omega)
        rw [h₂, if_neg (by omega)] at this
        simp at this
      · rw [h₂, if_pos (by omega)]
      · have := e (by omega)
        rw [h₂, if_pos (by omega)] at this
        simp at this
    · by_cases hH : Q = σ.head
      · obtain ⟨h₁, h₂⟩ := ends Q (Or.inr hH)
        simp only [hT, false_and, if_false, true_and]
        simp only [← hH, decide_true, decide_eq_false (Ne.symm hT), true_and] at h₂ ⊢
        refine ⟨fun a₁ a₂ => if_pos fun e => ?_, fun a₁ a₂ => if_neg fun e => ?_,
          fun a₁ a₂ => if_pos fun e => ?_, fun a₁ a₂ => if_neg fun e => ?_⟩
        · rw [h₂, if_neg (by omega)]
          simp
        · have := e (by omega)
          rw [h₂, if_neg (by omega)] at this
          simp at this
        · rw [h₂, if_pos (by omega)]
        · have := e (by omega)
          rw [h₂, if_pos (by omega)] at this
          simp at this
      · simp [hT, hH]
  have along : ∀ τ ∈ layerSegments T.layers[i₀] i₀, τ = σ ∨
      (τ.tail ≠ σ.tail ∧ τ.tail ≠ σ.head ∧ τ.head ≠ σ.tail ∧ τ.head ≠ σ.head) := by
    intro τ hτ
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hτ
    by_cases hts : t = ((M.path i)[x]).2
    · subst hts
      exact Or.inl (Option.some.inj (ht.symm.trans hσ'))
    · refine Or.inr ?_
      have g : segmentAt T.layers (i₀, t) = some τ := segmentAt_eq_some.2 ⟨_, hl, ht⟩
      have off : ∀ P, (τ.tail = P ∨ τ.head = P) → (σ.tail = P ∨ σ.head = P) → False :=
        fun P h₁ h₂ => by
          obtain ⟨_, _, -, -, hc⟩ := exists_slots_of_sharedEnd (s := (i₀, t))
            (s' := (M.path i)[x]) (fun e => hts (congrArg Prod.snd e)) g hσ h₁ h₂
          rcases hc with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> simp only [i₀] at e <;> omega
      exact ⟨fun e => off _ (Or.inl e) (Or.inl rfl), fun e => off _ (Or.inl e) (Or.inr rfl),
        fun e => off _ (Or.inr e) (Or.inl rfl), fun e => off _ (Or.inr e) (Or.inr rfl)⟩
  have hW : ∀ Q : ℕ × ℕ, Q.1 ≠ i₀ → Q.1 ≠ i₀ + 1 →
      M.turnBelow i a x true Q = M.turnBelow i a (x + 1) false Q ∧
        M.turnAbove i a x true Q = M.turnAbove i a (x + 1) false Q := by
    intro Q h₁ h₂
    have hT : Q ≠ M.pathPoint i x := fun e => by
      have := (ends Q (Or.inl (e.trans tσ.symm))).1
      omega
    have hH : Q ≠ M.pathPoint i (x + 1) := fun e => by
      have := (ends Q (Or.inr (e.trans dσ.symm))).1
      omega
    simp [turnBelow, turnAbove, hT, hH]
  have hc := h.isCutConfig hst
  have hc' := h.isCutConfig hst'
  rw [eM, eM'] at hc'
  have lvl : ∀ τ ∈ layerSegments T.layers[i₀] i₀,
      (τ.tail.1 = i₀ ∨ τ.tail.1 = i₀ + 1) ∧ (τ.head.1 = i₀ ∨ τ.head.1 = i₀ + 1) := by
    intro τ hτ
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hτ
    constructor
    · rcases ((isEnd_layerSegments ht).1 τ.tail).1 (Or.inl rfl) with ⟨e, -⟩ | ⟨e, -⟩
      exacts [Or.inl e, Or.inr e]
    · rcases ((isEnd_layerSegments ht).1 τ.head).1 (Or.inr rfl) with ⟨e, -⟩ | ⟨e, -⟩
      exacts [Or.inl e, Or.inr e]
  -- the window and the lifts
  obtain ⟨pos, B, B', n, c, hB, hB', G, hG, hlB, hlB', hpos, epos, φ⟩ : ∃ (pos : ℕ)
      (B B' : List TowerStage) (n c : ℕ) (hB : towerAfter n B = c) (hB' : towerAfter n B' = c)
      (G : towerArrow k n B hB ⟶ towerArrow k n B' hB'),
      IsIso G ∧ B.length = 3 ∧ B'.length = 3 ∧ (pos + 3 ≤ 2 * j + 1 ∨ 2 * j + 2 ≤ pos) ∧
      pos = (if i₀ < j then 2 * i₀ else 2 * i₀ + 2) ∧
      ∀ (g : ℤ) (β : List PlanarPiece) (hβ : IsPlanarWord h.siteWidth h.siteWidth' β),
        ∃ f : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ, IsLift pos G f := by
    rcases Nat.lt_or_ge i₀ j with hij | hij
    · have hup : ∀ l, j ≤ l → ∀ R,
          M.turnAbove i a x true (l, R) = M.turnAbove i a (x + 1) false (l, R) := fun l hl R =>
        ((words (l, R)).2.1 hij hl).1.trans ((words (l, R)).2.1 hij hl).2.symm
      have hc'' : IsCutConfig u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
          (M.turnBelow i a (x + 1) false) (M.turnAbove i a x true) (M.midBelow m i x true)
          (M.midAbove m i x true) j :=
        ⟨hc'.pos, hc'.lt, hc'.lower, fun l hl hl' => by
          obtain ⟨d₁, d₂, d₃⟩ := hc'.upper l hl hl'
          exact ⟨d₁, d₂, fun P y A B hy hA hB => by
            rw [hup l hl P]
            exact d₃ P y A B hy hA hB⟩⟩
      obtain ⟨B, B', n, c, hB, hB', G, hlB, hlB', hG, hf⟩ := exists_slideBelow (k := k) (q := q)
        (s := q) (q' := q') T.isPath rfl hij hi₀ hc hc'' hν (fun Q h₁ h₂ => (hW Q h₁ h₂).1)
        (fun τ hτ => by
          obtain ⟨l₁, l₂⟩ := lvl τ hτ
          rw [((words τ.tail).1 hij (by omega)).1, ((words τ.head).1 hij (by omega)).1,
            ((words τ.tail).1 hij (by omega)).2, ((words τ.head).1 hij (by omega)).2]
          rcases along τ hτ with rfl | ⟨n₁, n₂, n₃, n₄⟩
          · simp [hne, hne.symm]
          · simp [n₁, n₂, n₃, n₄]) (fun _ _ _ => rfl) rfl
      refine ⟨2 * i₀, B, B', n, c, hB, hB', G, hG, hlB, hlB', Or.inl (by omega),
        (if_pos hij).symm, fun g β hβ => ?_⟩
      have e : M.passTower m i a P₀ (x + 1) false q q' g β =
          middleTower T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
            (lowerPieces u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
              (M.turnBelow i a (x + 1) false) (M.midBelow m i x true) j) q
            (0, g, (M.passRows m i a P₀ x true).middle β)
            (upperPieces u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
              (M.turnAbove i a x true) (M.midAbove m i x true) j) q' j := by
        simp only [passTower, passLower, passUpper, (middle_slide hx β).2.2.2 h, eM, eM',
          middleTower]
        congr 2
        exact drop_stateTower_congr h.lt.le (fun l hl => upperPieces_congr
          (fun R => (hup l hl R).symm) (fun _ _ _ _ => rfl) fun _ => rfl) (fun _ _ => rfl)
          fun _ _ _ => rfl
      have h₀ := h.towerAfter_passTower hst' hβ q q' g
      rw [e] at h₀
      obtain ⟨f, hf⟩ := hf (0, g, (M.passRows m i a P₀ x true).middle β)
        (h.planar_passMiddle hst hβ).after (h.towerAfter_passTower hst hβ q q' g) h₀
      obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := hf
      obtain ⟨f', hf'⟩ := exists_isLift G (hS := h.towerAfter_passTower hst hβ q q' g)
        (hS' := h.towerAfter_passTower hst' hβ q q' g) eS (e.trans eS') hpre hpost
      exact ⟨f', hl ▸ hf'⟩
    · have hlo : ∀ l, l ≤ j → ∀ R,
          M.turnBelow i a x true (l, R) = M.turnBelow i a (x + 1) false (l, R) := fun l hl R =>
        ((words (l, R)).2.2.2 hij hl).1.trans ((words (l, R)).2.2.2 hij hl).2.symm
      have hc'' : IsCutConfig u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
          (M.turnBelow i a x true) (M.turnAbove i a (x + 1) false) (M.midBelow m i x true)
          (M.midAbove m i x true) j :=
        ⟨hc'.pos, hc'.lt, fun l hl => by
          obtain ⟨d₁, d₂, d₃⟩ := hc'.lower l hl
          exact ⟨d₁, d₂, fun P y A B hy hA hB => by
            rw [hlo l hl P]
            exact d₃ P y A B hy hA hB⟩, hc'.upper⟩
      obtain ⟨B, B', n, c, hB, hB', G, hlB, hlB', hG, hf⟩ := exists_slideAbove (k := k) (q := q)
        (q' := q') (s' := q') T.isPath rfl hij hi₀ hc hc'' hν (fun Q h₁ h₂ => (hW Q h₁ h₂).2)
        (fun τ hτ => by
          obtain ⟨l₁, l₂⟩ := lvl τ hτ
          rw [((words τ.tail).2.2.1 hij (by omega)).1, ((words τ.head).2.2.1 hij (by omega)).1,
            ((words τ.tail).2.2.1 hij (by omega)).2, ((words τ.head).2.2.1 hij (by omega)).2]
          rcases along τ hτ with rfl | ⟨n₁, n₂, n₃, n₄⟩
          · simp [hne, hne.symm]
          · simp [n₁, n₂, n₃, n₄]) (fun _ _ _ => rfl) rfl
      refine ⟨2 * i₀ + 2, B, B', n, c, hB, hB', G, hG, hlB, hlB', Or.inr (by omega),
        (if_neg hij.not_gt).symm, fun g β hβ => ?_⟩
      have e : M.passTower m i a P₀ (x + 1) false q q' g β =
          middleTower T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
            (lowerPieces u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
              (M.turnBelow i a x true) (M.midBelow m i x true) j) q
            (0, g, (M.passRows m i a P₀ x true).middle β)
            (upperPieces u T.layers (cableBase m) (M.reachedMultiplicity m i (x + 1))
              (M.turnAbove i a (x + 1) false) (M.midAbove m i x true) j) q' j := by
        simp only [passTower, passLower, passUpper, (middle_slide hx β).2.2.2 h, eM, eM',
          middleTower]
        congr 1
        exact take_stateTower_congr h.lt.le (fun l hl => lowerPieces_congr
          (fun R => (hlo l hl R).symm) (fun _ _ _ => rfl) fun _ _ => rfl) (fun _ _ => rfl)
          fun _ _ _ => rfl
      have h₀ := h.towerAfter_passTower hst' hβ q q' g
      rw [e] at h₀
      obtain ⟨f, hf⟩ := hf (0, g, (M.passRows m i a P₀ x true).middle β)
        (h.planar_passMiddle hst hβ).after (h.towerAfter_passTower hst hβ q q' g) h₀
      obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := hf
      obtain ⟨f', hf'⟩ := exists_isLift G (hS := h.towerAfter_passTower hst hβ q q' g)
        (hS' := h.towerAfter_passTower hst' hβ q q' g) eS (e.trans eS') hpre hpost
      exact ⟨f', hl ▸ hf'⟩
  choose φ hφ using φ
  obtain ⟨em, em'⟩ : (M.midBelow m i (x + 1) false).sum = (M.midBelow m i x true).sum ∧
      (M.midAbove m i (x + 1) false).sum = (M.midAbove m i x true).sum := ⟨by rw [eM], by rw [eM']⟩
  have eo : (sideTops (M.passRows m i a P₀ (x + 1) false).lowLeft).sum =
      (sideTops (M.passRows m i a P₀ x true).lowLeft).sum := by
    have t₁ := h.tops_passLower hst
    have t₂ := h.tops_passLower hst'
    simp only [sideTops] at t₁ t₂
    simp only [passRows, sideTops, List.map_take, t₁, t₂, eM]
  refine ⟨pos, B, B', n, c, hB, hB', G, φ, hG, hφ, fun g β hβ => (hφ g β hβ).isIso, ?_,
    isDotPass_of_lift hφ hlB hlB' hpos em em' eo fun β => (middle_slide hx β).2.2.2 h, hlB, hlB',
    epos⟩
  intro β β₁ δ g g₁ hp hg U U' F F' hU hU' hF hF'
  -- the class of the state after the slide, read before it
  obtain ⟨V, hV, hV0⟩ := hF'.exists_congr_window
    (D := [((0 : ℤ), g, (M.passRows m i a P₀ x true).middle β)])
    (D' := [((0 : ℤ), g₁, (M.passRows m i a P₀ x true).middle β₁)])
    (hD := (h.planar_passMiddle hst hp.planar).after)
    (hD' := (h.planar_passMiddle hst hp.planar₁).after) em em'
    (congrArg (fun w => [((0 : ℤ), g, w)]) ((middle_slide hx β).2.2.2 h))
    (congrArg (fun w => [((0 : ℤ), g₁, w)]) ((middle_slide hx β₁).2.2.2 h))
  obtain ⟨U₀, -, huniq⟩ := h.exists_middleClass hst hp hg
  obtain ⟨F₀, hF₀⟩ := h.exists_passLift hst q q' hp.planar hp.planar₁ V
  have hFF₀ : EqUpToUnit k F₀ F :=
    hF₀.eqUpToUnit hF ((huniq V (hV0 hU')).trans (huniq U hU).symm)
  rcases hpos with hpos | hpos
  · have e := (hφ g β hp.planar).comm hV hF₀ (hφ g₁ β₁ hp.planar₁) (hlB.trans hlB'.symm)
      (by omega)
    rw [e]
    exact hFF₀.comp_right _
  · have e := hF₀.comm (hφ g₁ β₁ hp.planar₁) (hφ g β hp.planar) hV rfl (by simp; omega)
    rw [← e]
    exact hFF₀.comp_right _

/-- The window at the cut. -/
theorem exists_cutWindow {e : Bool} (hst : IsPassState (M.path i).length x e)
    {β : List PlanarPiece} (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) (g : ℤ) :
    ∃ pre post : List TowerStage,
      pre.length = 2 * (M.point i).1 ∧
      M.passTower m i a P₀ x e q q' g β = pre ++
        ([stateStage T.layers (cableBase m) (M.passLower m i a x e) q (M.point i).1,
          (0, g, (M.passRows m i a P₀ x e).middle β),
          stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' (M.point i).1] ++ post) ∧
      towerAfter u.length pre = (sideBottoms (M.passLower m i a x e (M.point i).1)).sum ∧
      towerAfter (sideBottoms (M.passLower m i a x e (M.point i).1)).sum
        [stateStage T.layers (cableBase m) (M.passLower m i a x e) q (M.point i).1,
          (0, g, (M.passRows m i a P₀ x e).middle β),
          stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' (M.point i).1] =
        (sideTops (M.passUpper m i a x e (M.point i).1)).sum := by
  obtain ⟨pre, post, hl, hpre, e₁, -⟩ := middleTower_surgery_middle
    (γ := (0, g, (M.passRows m i a P₀ x e).middle β))
    (γ₁ := (0, g, (M.passRows m i a P₀ x e).middle β))
    (μ := M.reachedMultiplicity m i x) (base := cableBase m)
    (P := M.passLower m i a x e) (Q := M.passLower m i a x e) (q := q) (s := q)
    (P' := M.passUpper m i a x e) (Q' := M.passUpper m i a x e) (q' := q') (s' := q') h.lt
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have hmid := (h.isCutConfig hst).isMiddle rfl T.isPath
    (γ := (0, g, (M.passRows m i a P₀ x e).middle β)) (h.planar_passMiddle hst hβ).after
  refine ⟨pre, post, hl, e₁, hpre ▸ hmid.towerAfter_below le_rfl, ?_⟩
  obtain ⟨s, -⟩ := ((h.isCutConfig hst).lower _ le_rfl).spec
  obtain ⟨s', -⟩ := ((h.isCutConfig hst).upper _ le_rfl h.lt.le).spec
  rw [towerAfter_three, wordAfter_append, wordAfter_append]
  simp only [stateStage, TowerStage.word]
  rw [(fits_sideWord (show IsSide (M.passLower m i a x e _) from s)).2, h.tops_passLower hst,
    (h.planar_passMiddle hst hβ).after, ← h.bottoms_passUpper hst,
    (fits_sideWord (show IsSide (M.passUpper m i a x e _) from s')).2]

/-- The windows at the cut of two words in one place. -/
theorem exists_cutWindow_pair {e : Bool} (hst : IsPassState (M.path i).length x e)
    {β β₁ : List PlanarPiece} {δ : ℤ} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ δ)
    (g g₁ : ℤ) :
    ∃ pre post : List TowerStage,
      pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = (sideBottoms (M.passLower m i a x e (M.point i).1)).sum ∧
      M.passTower m i a P₀ x e q q' g β = pre ++
        ([stateStage T.layers (cableBase m) (M.passLower m i a x e) q (M.point i).1,
          (0, g, (M.passRows m i a P₀ x e).middle β),
          stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' (M.point i).1] ++ post) ∧
      M.passTower m i a P₀ x e q q' g₁ β₁ = pre ++
        ([stateStage T.layers (cableBase m) (M.passLower m i a x e) q (M.point i).1,
          (0, g₁, (M.passRows m i a P₀ x e).middle β₁),
          stateStage T.layers (cableBase m) (M.passUpper m i a x e) q' (M.point i).1] ++ post) ∧
      towerAfter (sideTops (M.passUpper m i a x e (M.point i).1)).sum post = v.length := by
  obtain ⟨pre, post, hl, eS, hpre, hB⟩ := h.exists_cutWindow q q' hst hp.planar g
  obtain ⟨pre', post', hl', -, e₁, e₂⟩ := middleTower_surgery_middle
    (γ := (0, g, (M.passRows m i a P₀ x e).middle β))
    (γ₁ := (0, g₁, (M.passRows m i a P₀ x e).middle β₁))
    (μ := M.reachedMultiplicity m i x) (base := cableBase m)
    (P := M.passLower m i a x e) (Q := M.passLower m i a x e) (q := q) (s := q)
    (P' := M.passUpper m i a x e) (Q' := M.passUpper m i a x e) (q' := q') (s' := q') h.lt
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨rfl, rfl⟩ := cut_unique (eS.symm.trans e₁) (hl.trans hl'.symm)
  refine ⟨pre, post, hl, hpre, eS, e₂, ?_⟩
  have := h.towerAfter_passTower hst hp.planar q q' g
  rwa [eS, towerAfter_append, hpre, towerAfter_append, hB] at this

/-- **The step across the cut**: isomorphisms of three planar stages, natural up to units. -/
theorem exists_passTransfer (hx : 1 ≤ x) (hxL : x < (M.path i).length)
    (hst : IsPassState (M.path i).length x false) (hst' : IsPassState (M.path i).length x true) :
    ∃ φ : h.PassFamily k hst hst' q q',
      (∀ g β hβ, IsIso (φ g β hβ)) ∧ h.IsNaturalPass φ ∧ h.IsDotPass φ ∧
      ∀ g β hβ, ∃ (B B' : List TowerStage) (n c : ℕ) (hB : towerAfter n B = c)
        (hB' : towerAfter n B' = c) (G : towerArrow k n B hB ⟶ towerArrow k n B' hB'),
        B.length = 3 ∧ B'.length = 3 ∧ IsIso G ∧ IsLift (2 * (M.point i).1) G (φ g β hβ) := by
  obtain ⟨hR, eL, eU⟩ := h.valid_passRows (e := false) hx hxL
  obtain ⟨hR', eL', eU'⟩ := h.valid_passRows (e := true) hx hxL
  obtain ⟨hl, hr⟩ := h.stack_passRows hx hxL
  set R := M.passRows m i a P₀ x false
  set R' := M.passRows m i a P₀ x true
  set j := (M.point i).1
  obtain ⟨o₁, o₂⟩ := PassRows.outer_eq hR hR' hl hr (M.siteBelow m i P₀)
    (M.siteBelow m i (P₀ + 1)) (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1))
  rw [← eL, ← eL'] at o₁
  rw [← eU, ← eU'] at o₂
  have off : ∀ l, l ≠ j → ∀ R₀, M.turnBelow i a x false (l, R₀) = M.turnBelow i a x true (l, R₀) ∧
      M.turnAbove i a x false (l, R₀) = M.turnAbove i a x true (l, R₀) := fun l hl R₀ => by
    simp [turnBelow, turnAbove, hl, j]
  have step : ∀ β (hβ : IsPlanarWord h.siteWidth h.siteWidth' β),
      ∃ f : ∀ g, h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ,
        (∀ g, IsIso (f g) ∧ ∃ (B B' : List TowerStage) (n c : ℕ) (hB : towerAfter n B = c)
          (hB' : towerAfter n B' = c) (G : towerArrow k n B hB ⟶ towerArrow k n B' hB'),
          B = [stateStage T.layers (cableBase m) (M.passLower m i a x false) q j,
            (0, g, R.middle β),
            stateStage T.layers (cableBase m) (M.passUpper m i a x false) q' j] ∧
          B' = [stateStage T.layers (cableBase m) (M.passLower m i a x true) q j,
            (0, g, R'.middle β),
            stateStage T.layers (cableBase m) (M.passUpper m i a x true) q' j] ∧
          n = (sideBottoms (M.passLower m i a x false j)).sum ∧
          IsIso G ∧ IsLift (2 * j) G (f g)) ∧
        ∀ {P : ℕ ⊕ ℕ}, Sum.elim (· < h.siteWidth) (· < h.siteWidth') P → ∀ {g : ℤ}
          {D : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' (g + 2) hβ}
          {D' : h.passArrow k hst' q q' g hβ ⟶ h.passArrow k hst' q q' (g + 2) hβ},
          IsPointDot (2 * j + 1) (M.passPoint m i a P₀ x false P) D →
          IsPointDot (2 * j + 1) (M.passPoint m i a P₀ x true P) D' → D ≫ f (g + 2) = f g ≫ D' := by
    intro β hβ
    obtain ⟨pre, post, hlp, eS₀, hpre, hB⟩ := h.exists_cutWindow q q' hst hβ 0
    have eS : ∀ g, M.passTower m i a P₀ x false q q' g β = pre ++
        ([stateStage T.layers (cableBase m) (M.passLower m i a x false) q j, (0, g, R.middle β),
          stateStage T.layers (cableBase m) (M.passUpper m i a x false) q' j] ++ post) ∧
        M.passTower m i a P₀ x true q q' g β = pre ++
        ([stateStage T.layers (cableBase m) (M.passLower m i a x true) q j, (0, g, R'.middle β),
          stateStage T.layers (cableBase m) (M.passUpper m i a x true) q' j] ++ post) := by
      intro g
      obtain ⟨pre₁, post₁, hl₁, -, e₁, e₂⟩ := middleTower_surgery_middle
        (γ := (0, 0, R.middle β)) (γ₁ := (0, g, R.middle β))
        (μ := M.reachedMultiplicity m i x) (base := cableBase m)
        (P := M.passLower m i a x false) (Q := M.passLower m i a x false) (q := q) (s := q)
        (P' := M.passUpper m i a x false) (Q' := M.passUpper m i a x false) (q' := q') (s' := q')
        h.lt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
      obtain ⟨rfl, rfl⟩ := cut_unique (eS₀.symm.trans e₁) (hlp.trans hl₁.symm)
      obtain ⟨pre', post', hl', -, e₃, e₄⟩ := middleTower_surgery_middle
        (γ := (0, g, R.middle β)) (γ₁ := (0, g, R'.middle β))
        (μ := M.reachedMultiplicity m i x) (base := cableBase m)
        (P := M.passLower m i a x false) (Q := M.passLower m i a x true) (q := q) (s := q)
        (P' := M.passUpper m i a x false) (Q' := M.passUpper m i a x true) (q' := q') (s' := q')
        h.lt
        (fun l hl' => by
          simp only [passLower, lowerPieces, levelPieces, if_neg hl'.ne, (off l hl'.ne _).1])
        (fun _ _ => rfl)
        (fun l hl' => by
          simp only [passUpper, upperPieces, levelPieces, if_neg hl'.ne', (off l hl'.ne' _).2])
        fun _ _ => rfl
      obtain ⟨rfl, rfl⟩ := cut_unique (e₂.symm.trans e₃) (hlp.trans hl'.symm)
      exact ⟨e₂, e₄⟩
    have hpost : towerAfter (sideTops (M.passUpper m i a x false j)).sum post = v.length := by
      have := h.towerAfter_passTower hst hβ q q' 0
      rw [eS₀, towerAfter_append, hpre, towerAfter_append, hB] at this
      exact this
    obtain ⟨f, hf, hlift, hdot⟩ := PassRows.exists_dotLifts (k := k) hR hR' hl hr hβ eL eU eL' eU'
      rfl rfl (S := fun g => M.passTower m i a P₀ x false q q' g β)
      (S' := fun g => M.passTower m i a P₀ x true q q' g β)
      (hS := h.towerAfter_passTower hst hβ q q') (hS' := h.towerAfter_passTower hst' hβ q q')
      (fun g => (eS g).1) (fun g => (eS g).2) hpre hpost
    rw [hlp] at hlift hdot
    refine ⟨f, fun g => ⟨hf g, ?_⟩, @hdot⟩
    obtain ⟨hb, hb', G, hG, hl₀⟩ := hlift g
    exact ⟨_, _, _, _, hb, hb', G, rfl, rfl, rfl, hG, hl₀⟩
  choose φ step hdot using step
  choose hiso B B' n c hB hB' G eB eB' en hG hφ using fun g β hβ => step β hβ g
  refine ⟨fun g β hβ => φ β hβ g, hiso, ?_, ?_, fun g β hβ => ⟨_, _, _, _, hB g β hβ, hB' g β hβ,
    G g β hβ, by simp [eB g β hβ], by simp [eB' g β hβ], hG g β hβ, hφ g β hβ⟩⟩
  swap
  · intro g g' β hβ P hP D D' hD hD'
    obtain rfl := h.shift_of_passDot hst q q' hD
    exact hdot β hβ hP hD hD'
  intro β β₁ δ g g₁ hp hg U U' F F' hU hU' hF hF'
  obtain ⟨pre, post, hlp, hpre, eS, eS₁, hpost⟩ := h.exists_cutWindow_pair q q' hst hp g g₁
  obtain ⟨pre', post', hlp', hpre', eS', eS₁', hpost'⟩ := h.exists_cutWindow_pair q q' hst' hp g g₁
  rw [o₁] at hpre'
  rw [o₂] at hpost'
  -- the squares in the windows
  have key : ∀ {lo hi lo' hi' : List (ℕ × List PlanarPiece)} {p p' ρ ρ' n c n₁ c₁ : ℕ}
      {hx' qx hz qz : ℤ} {B B' B₁ B₁' : List TowerStage},
      lo = R.low (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1)) →
      hi = R.high (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1)) →
      lo' = R'.low (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1)) →
      hi' = R'.high (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1)) →
      (sideTops lo).sum = p → (sideBottoms hi).sum = p' →
      (sideTops lo').sum = ρ → (sideBottoms hi').sum = ρ' →
      (sideBottoms lo).sum = n → n₁ = n → c₁ = c →
      B = [(hx', qx, sideWord lo), (0, g, R.middle β), (hz, qz, sideWord hi)] →
      B' = [(hx', qx, sideWord lo'), (0, g, R'.middle β), (hz, qz, sideWord hi')] →
      B₁ = [(hx', qx, sideWord lo), (0, g₁, R.middle β₁), (hz, qz, sideWord hi)] →
      B₁' = [(hx', qx, sideWord lo'), (0, g₁, R'.middle β₁), (hz, qz, sideWord hi')] →
      ∀ {hy : towerAfter p [((0 : ℤ), g, R.middle β)] = p'}
        {hy₁ : towerAfter p [((0 : ℤ), g₁, R.middle β₁)] = p'}
        {hy' : towerAfter ρ [((0 : ℤ), g, R'.middle β)] = ρ'}
        {hy₁' : towerAfter ρ [((0 : ℤ), g₁, R'.middle β₁)] = ρ'}
        {U : towerArrow k p _ hy ⟶ towerArrow k p _ hy₁}
        {U' : towerArrow k ρ _ hy' ⟶ towerArrow k ρ _ hy₁'}
        {hb : towerAfter n B = c} {hb' : towerAfter n B' = c}
        {hb₁ : towerAfter n₁ B₁ = c₁} {hb₁' : towerAfter n₁ B₁' = c₁}
        {G : towerArrow k n B hb ⟶ towerArrow k n B' hb'}
        {G₁ : towerArrow k n₁ B₁ hb₁ ⟶ towerArrow k n₁ B₁' hb₁'}
        {pre post pre' post' : List TowerStage} {S S₁ S' S₁' : List TowerStage}
        {hS : towerAfter u.length S = v.length} {hS₁ : towerAfter u.length S₁ = v.length}
        {hS' : towerAfter u.length S' = v.length} {hS₁' : towerAfter u.length S₁' = v.length}
        {F : towerArrow k u.length S hS ⟶ towerArrow k u.length S₁ hS₁}
        {F' : towerArrow k u.length S' hS' ⟶ towerArrow k u.length S₁' hS₁'}
        {P : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
        {P₁ : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₁' hS₁'},
        IsIso G → IsIso G₁ → U ≠ 0 → U' ≠ 0 →
        pre.length = 2 * j → pre'.length = 2 * j →
        towerAfter u.length pre = n → towerAfter u.length pre' = n →
        towerAfter c post = v.length → towerAfter c post' = v.length →
        S = pre ++ (B ++ post) → S₁ = pre ++ (B₁ ++ post) →
        S' = pre' ++ (B' ++ post') → S₁' = pre' ++ (B₁' ++ post') →
        IsLift (2 * j + 1) U F → IsLift (2 * j + 1) U' F' →
        IsLift (2 * j) G P → IsLift (2 * j) G₁ P₁ →
        EqUpToUnit k (P ≫ F') (F ≫ P₁) := by
    rintro lo hi lo' hi' p p' ρ ρ' n c _ _ hx' qx hz qz B B' B₁ B₁' rfl rfl rfl rfl ep ep' eρ eρ'
      en rfl rfl rfl rfl rfl rfl hy hy₁ hy' hy₁' U U' hb hb' hb₁ hb₁' G G₁ pre post pre' post'
      S S₁ S' S₁' hS hS₁ hS' hS₁' F F' P P₁ hG hG₁ hU hU' hl₀ hl₀' hpre hpre' hpost hpost' eS eS₁
      eS' eS₁' hF hF' hP hP₁
    obtain ⟨f, hf, hfU⟩ := PassRows.exists_windowMiddle hR hp hg ep ep' en hU hb hb₁
    obtain ⟨f', hf', hfU'⟩ := PassRows.exists_windowMiddle hR' hp hg eρ eρ'
      ((PassRows.outer_eq hR hR' hl hr _ _ (M.siteAbove m i P₀)
        (M.siteAbove m i (P₀ + 1))).1.trans en) hU' hb' hb₁'
    obtain ⟨F₂, hF₂⟩ := exists_isLift f (hS := hS) (hS' := hS₁) eS eS₁ hpre hpost
    obtain ⟨F₂', hF₂'⟩ := exists_isLift f' (hS := hS') (hS' := hS₁') eS' eS₁' hpre' hpost'
    rw [hl₀] at hF₂
    rw [hl₀'] at hF₂'
    obtain rfl : F₂ = F := (hfU hF₂).eq hF
    obtain rfl : F₂' = F' := (hfU' hF₂').eq hF'
    exact (hP.comp hF₂').eqUpToUnit (hF₂.comp hP₁)
      (PassRows.eqUpToUnit_middle hR hR' hl hr hp hg rfl rfl en
        ((PassRows.outer_eq hR hR' hl hr _ _ (M.siteAbove m i P₀)
          (M.siteAbove m i (P₀ + 1))).1.trans en) hf hf' G G₁)
  have ec : ∀ g β hβ, c g β hβ = (sideTops (M.passUpper m i a x false j)).sum := by
    intro g β hβ
    obtain ⟨-, -, -, -, -, hw⟩ := h.exists_cutWindow q q' hst hβ g
    have := hB g β hβ
    rw [eB g β hβ, en g β hβ] at this
    exact this.symm.trans hw
  exact key eL eU eL' eU' (congrArg List.sum (h.tops_passLower hst))
    (congrArg List.sum (h.bottoms_passUpper hst)) (congrArg List.sum (h.tops_passLower hst'))
    (congrArg List.sum (h.bottoms_passUpper hst')) (en g β hp.planar).symm
    ((en g₁ β₁ hp.planar₁).trans (en g β hp.planar).symm)
    ((ec g₁ β₁ hp.planar₁).trans (ec g β hp.planar).symm) (eB _ _ _) (eB' _ _ _) (eB _ _ _)
    (eB' _ _ _) (hG _ _ _) (hG _ _ _) hU hU' hlp hlp' (hpre.trans (en _ _ _).symm)
    (hpre'.trans (en _ _ _).symm) (by rw [ec]; exact hpost) (by rw [ec]; exact hpost')
    (by rw [eB]; exact eS) (by rw [eB]; exact eS₁) (by rw [eB']; exact eS')
    (by rw [eB']; exact eS₁') hF hF' (hφ _ _ _) (hφ _ _ _)

end FoamCat.TangleMarking.IsBandSite

end
