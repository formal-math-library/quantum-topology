/-
The way of a turnback at a band read beside the waiting cup of another component.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ForeignStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StackedSlides
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledWay

/-!
# The way beside a waiting cup

The tower of a state beside the cup of another component becomes the tower of the state of the
way, its middle word with the turn of that component, by three changes at the cut.  The steps and
slides of the way carried back along them are isomorphisms of the towers with the cup, free on
one.  So the chosen family round the component is such a chain between two changes.

## Main definitions

* `FoamCat.TangleMarking.foreignCut`: the stages at the cut.
* `FoamCat.TangleMarking.IsForeignSite.IsForeignIso`: the three changes.
* `FoamCat.TangleMarking.IsForeignSite.IsForeignChain`: slides and steps in turn.

## Main results

* `FoamCat.TangleMarking.IsForeignSite.exists_foreignIso`: the changes exist.
* `FoamCat.TangleMarking.IsForeignSite.exists_foreignSlide`: slides.
* `FoamCat.TangleMarking.IsForeignSite.exists_wayFamily_eq`: **the way is such a chain**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- The stages at the cut of a state beside the cup of `c`. -/
def foreignCut (M : TangleMarking T) (m₁ : Fin r → ℕ) (i c : Fin r) (a b P₀ x : ℕ) (e : Bool)
    (q q' : ℕ → ℤ) (g : ℤ) (γ : List PlanarPiece) : StackedCut where
  lower := stateStage T.layers (cableBase (addTwo m₁ c)) (M.passLower (addTwo m₁ c) i a x e) q
    (M.point i).1
  lowerStacked := stateStage T.layers (cableBase (addTwo m₁ c)) (M.foreignLower m₁ i c a b x e) q
    (M.point i).1
  below := M.foreignStage m₁ i c a b P₀ x e false
  middle := (0, g, (M.passRows (addTwo m₁ c) i a P₀ x e).middle γ)
  joined := (0, g, (M.passRows (addTwo m₁ c) i a P₀ x e).middle (M.ringWord m₁ c b P₀ γ))
  above := M.foreignStage m₁ i c a b P₀ x e true
  upperStacked := stateStage T.layers (cableBase (addTwo m₁ c)) (M.foreignUpper m₁ i c a b x e) q'
    (M.point i).1
  upper := stateStage T.layers (cableBase (addTwo m₁ c)) (M.passUpper (addTwo m₁ c) i a x e) q'
    (M.point i).1

namespace IsForeignSite

variable {k : Type} [Field k] {M : TangleMarking T} {m₁ : Fin r → ℕ} {i c : Fin r}
  {a b P₀ x : ℕ} {e : Bool} (H : M.IsForeignSite m₁ i c a b P₀) {q q' : ℕ → ℤ} {g : ℤ}
  {γ : List PlanarPiece}
  {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)}

variable (k) in
include H in
/-- The tower of a state beside the cup as an arrow. -/
abbrev foreignArrow (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ) (g : ℤ)
    {γ : List PlanarPiece}
    (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length _ (H.towerAfter_foreign hst hγ q q' g)

include H

/-- **The changes at the cut**: the junctions leave the cup, and it joins the middle word. -/
def IsForeignIso {hst : IsPassState (M.path i).length x e}
    (κ : H.foreignArrow k hst q q' g hγ ⟶ H.site.passArrow k hst q q' g hγ) : Prop :=
  ∃ pre post : List TowerStage, pre.length = 2 * (M.point i).1 ∧
    (M.foreignCut m₁ i c a b P₀ x e q q' g γ).IsIso pre post κ

/-- The changes change three stages. -/
theorem IsForeignIso.isWindowIso {hst : IsPassState (M.path i).length x e}
    {κ : H.foreignArrow k hst q q' g hγ ⟶ H.site.passArrow k hst q q' g hγ}
    (hκ : H.IsForeignIso κ) : IsWindowIso (2 * (M.point i).1) 3 3 κ := by
  obtain ⟨pre, post, hl, h⟩ := hκ
  exact hl ▸ h.isWindowIso

/-- **The changes exist.** -/
theorem exists_foreignIso (hst : IsPassState (M.path i).length x e) :
    ∃ κ : H.foreignArrow k hst q q' g hγ ⟶ H.site.passArrow k hst q q' g hγ,
      H.IsForeignIso κ := by
  set m := addTwo m₁ c
  set j := (M.point i).1
  obtain ⟨pre, post, hl, rfl, eS, eR⟩ := middleTower_surgery_middle
    (γ := ((0, g, (M.passRows m i a P₀ x e).middle γ) : TowerStage))
    (γ₁ := ((0, g, (M.passRows m i a P₀ x e).middle (M.ringWord m₁ c b P₀ γ)) : TowerStage))
    (μ := M.reachedMultiplicity m i x) (base := cableBase m)
    (P := M.foreignLower m₁ i c a b x e) (Q := M.passLower m i a x e) (q := q) (s := q)
    (P' := M.foreignUpper m₁ i c a b x e) (Q' := M.passUpper m i a x e) (q' := q') (s' := q')
    (j := j) H.site.lt (fun l hl => (foreign_off H.level hl.ne).1) (fun _ _ => rfl)
    (fun l hl => (foreign_off H.level hl.ne').2) fun _ _ => rfl
  obtain ⟨-, -, -, w₀, w₁⟩ := H.stack hst
  obtain ⟨l₀, l₁, e₀, e₁⟩ := H.levels hst
  have hc := H.isCutConfig hst
  have hp := H.site.isCutConfig hst
  have hsp := hc.lower _ le_rfl
  have hsu := hc.upper _ le_rfl H.site.lt.le
  have hpp := hp.lower _ le_rfl
  have hpu := hp.upper _ le_rfl H.site.lt.le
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
  have pXs : IsPlanarWord A.sum (M.foreignLow m₁ i c x e).sum
      (sideWord (M.foreignLower m₁ i c a b x e j)) := by
    simpa [foreignLower, lowerPieces, j] using planar hsp
  have pZs : IsPlanarWord (M.foreignHigh m₁ i c x e).sum B.sum
      (sideWord (M.foreignUpper m₁ i c a b x e j)) := by
    simpa [foreignUpper, upperPieces, j] using planar hsu
  have hb : junctionBalance T.layers (cableBase m) j = 0 := if_neg H.site.pos.ne'
  have hpre : towerAfter u.length ((List.range j).flatMap (stateLevel T.layers (cableBase m)
      (M.reachedMultiplicity m i x) (M.foreignLower m₁ i c a b x e) q)) = A.sum := by
    refine ((hc.isMiddle rfl T.isPath
      (γ := (0, g, (M.passRows m i a P₀ x e).middle γ))
      (H.planar_middle hst hγ).after).towerAfter_below le_rfl).trans ?_
    simp only [lowerPieces, if_true]
    rw [hsp.spec.2.1]
  obtain ⟨κ, hκ⟩ := (M.foreignCut m₁ i c a b P₀ x e q q' g γ).exists_isIso (k := k)
    (hS := H.towerAfter_foreign hst hγ q q' g) (hR := H.site.towerAfter_passTower hst hγ q q' g)
    (m := A.sum) (c := B.sum)
    (pre := (List.range j).flatMap (stateLevel T.layers (cableBase m)
      (M.reachedMultiplicity m i x) (M.foreignLower m₁ i c a b x e) q))
    ⟨(M.midBelow m i x e).sum, (M.foreignLow m₁ i c x e).sum, (M.foreignHigh m₁ i c x e).sum,
      (M.midAbove m i x e).sum,
      by simpa [foreignCut, passLower, lowerPieces, stateStage, TowerStage.word, j, m] using
        planar hpp,
      pXs, e₀ ▸ planar l₀, H.planar_middle hst hγ, H.site.planar_passMiddle hst hγ,
      e₁ ▸ planar l₁, pZs,
      by simpa [foreignCut, passUpper, upperPieces, stateStage, TowerStage.word, j, m] using
        planar hpu,
      w₀, w₁,
      .of_eq (by simp [foreignCut, TowerStage.word, middle_foreignWord_split]),
      by simp [foreignCut, stateStage, foreignStage, TowerStage.hShift, hb, m, j],
      by simp [foreignCut, stateStage, foreignStage, TowerStage.qShift],
      by simp [foreignCut, stateStage, foreignStage, TowerStage.hShift, hb, m, j],
      by simp [foreignCut, stateStage, foreignStage, TowerStage.qShift],
      by simp [foreignCut, foreignStage, TowerStage.hShift],
      by simp [foreignCut, foreignStage, TowerStage.qShift]⟩
    eS eR hpre
  exact ⟨κ, _, _, hl, hκ⟩

/-- **Slides beside the cup**: a slide of the way followed back along the changes. -/
theorem exists_foreignSlide (hx : x < (M.path i).length)
    (hst : IsPassState (M.path i).length x true)
    (hst' : IsPassState (M.path i).length (x + 1) false)
    {φ : H.site.passArrow k hst q q' g hγ ⟶ H.site.passArrow k hst' q q' g hγ}
    (hφ : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 φ)
    {κ : H.foreignArrow k hst q q' g hγ ⟶ H.site.passArrow k hst q q' g hγ}
    (hκ : H.IsForeignIso κ) :
    ∃ (w : H.foreignArrow k hst q q' g hγ ⟶ H.foreignArrow k hst' q q' g hγ)
      (κ' : H.foreignArrow k hst' q q' g hγ ⟶ H.site.passArrow k hst' q q' g hγ),
      IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
        else 2 * M.stepLevel i x + 2) 3 3 w ∧ H.IsForeignIso κ' ∧ w ≫ κ' = κ ≫ φ := by
  obtain ⟨κ₀, hκ₀⟩ := H.exists_foreignIso (k := k) (q := q) (q' := q') (g := g) (hγ := hγ) hst'
  obtain ⟨pre', post', hl', hC'⟩ := hκ₀
  obtain ⟨pre, post, hl, hC⟩ := hκ
  obtain ⟨s₀, s₁⟩ := slide_halves (m := addTwo m₁ c) (a := a) hx
  obtain ⟨-, c₀, c₁, -, -⟩ := H.stack hst
  obtain ⟨-, d₀, d₁, -, -⟩ := H.stack hst'
  obtain ⟨eM, eM', -, -⟩ :=
    IsBandSite.middle_slide (M := M) (m := addTwo m₁ c) (a := a) (P₀ := P₀) hx []
  have eγ := fun w =>
    (IsBandSite.middle_slide (M := M) (m := addTwo m₁ c) (a := a) (P₀ := P₀) hx w).2.2.2 H.site
  have emid : M.foreignLow m₁ i c (x + 1) false = M.foreignLow m₁ i c x true ∧
      M.foreignHigh m₁ i c (x + 1) false = M.foreignHigh m₁ i c x true := by
    simp only [foreignLow, foreignHigh, eM, eM', and_self]
  rw [M.stepLevel_eq hx] at hφ ⊢
  obtain ⟨w, κ', hw, hκ', e⟩ := StackedCut.exists_slide (pos := if ((M.path i)[x]).1 < (M.point i).1
      then 2 * ((M.path i)[x]).1 else 2 * ((M.path i)[x]).1 + 2) hC hC' (by omega)
    ⟨by simp only [foreignCut, foreignStage, eγ], by simp only [foreignCut, eγ],
      by simp only [foreignCut, foreignStage, eγ]⟩
    (by split <;> omega)
    (fun hne => by
      have hi : ((M.path i)[x]).1 + 1 ≠ (M.point i).1 := by
        intro e'
        rw [if_pos (by omega)] at hne
        omega
      simp only [foreignCut, stateStage, c₀, d₀, s₀ hi, eM, emid.1, and_self])
    (fun hne => by
      have hi : ((M.path i)[x]).1 ≠ (M.point i).1 := by
        intro e'
        rw [if_neg (by omega)] at hne
        omega
      simp only [foreignCut, stateStage, c₁, d₁, s₁ hi, eM', emid.2, and_self])
    hφ
  exact ⟨w, κ', hw, ⟨pre', post', hl', hκ'⟩, e⟩

/-- The words of a state are caps followed by cups at the window of a slide. -/
theorem capsCups_foreign (hx : x < (M.path i).length) {i₀ : ℕ}
    (hil : i₀ < T.layers.length) {W : ℕ × ℕ → List PlanarPiece}
    (hmark : ∀ p ∈ W (M.point c), ∃ t, p = PlanarPiece.cup t)
    (hcap : ∀ Q, Q ≠ M.point c → ∀ p ∈ W Q, ∃ t, p = PlanarPiece.cap t)
    (hat : ∀ Q, Q ≠ M.point c → W Q ≠ [] → Q = M.pathPoint i x) :
    ∀ τ ∈ layerSegments T.layers[i₀] i₀, ∃ y z, W τ.tail ++ W τ.head = y ++ z ∧
      (∀ p ∈ y, ∃ t, p = PlanarPiece.cap t) ∧ ∀ p ∈ z, ∃ t, p = PlanarPiece.cup t := by
  intro τ hτ
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hτ
  have hne : τ.tail ≠ τ.head := (isEnd_layerSegments ht).2
  have hg : segmentAt T.layers (i₀, t) = some τ :=
    segmentAt_eq_some.2 ⟨_, List.getElem?_eq_getElem hil, ht⟩
  by_cases hT : τ.tail = M.point c
  · by_cases hH : W τ.head = []
    · exact ⟨[], W τ.tail, by simp [hH], by simp, hT ▸ hmark⟩
    · -- a segment from the mark of `c` is not one of `i`
      have hh := hat _ (fun e' => hne (hT.trans e'.symm)) hH
      obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
      obtain ⟨σ, hσ, hσi, tσ, -⟩ := M.exists_pathSegment i hx
      have h₁ := strand_of_end T.isPath hg (Q := M.point c) (Or.inl hT)
      have h₂ := strand_of_end T.isPath hg (Q := M.pathPoint i x) (Or.inr hh)
      have h₃ := strand_of_end T.isPath hσ (Q := M.pathPoint i x) (Or.inl tσ)
      rw [hy] at h₁
      rw [h₂] at h₃
      have e₁ := congrArg Prod.fst (Option.some.inj h₁)
      have e₃ := congrArg Prod.fst (Option.some.inj h₃)
      simp only [hyc, hσi] at e₁ e₃
      exact absurd (Option.some.inj (e₁.trans e₃)) H.ne
  · by_cases hH : τ.head = M.point c
    · exact ⟨W τ.tail, W τ.head, rfl, hcap _ hT, hH ▸ hmark⟩
    · refine ⟨W τ.tail ++ W τ.head, [], by simp, fun p hp => ?_, by simp⟩
      rcases List.mem_append.1 hp with hp | hp
      exacts [hcap _ hT p hp, hcap _ hH p hp]

/-- **A slide beside the cup is free.** -/
theorem isFreeLift_foreignSlide {hst : IsPassState (M.path i).length x true} {S : List TowerStage}
    {hS : towerAfter u.length S = v.length} (hx : x < (M.path i).length)
    {φ : H.foreignArrow k hst q q' g hγ ⟶ towerArrow k u.length S hS}
    (hφ : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 φ) :
    IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 φ := by
  obtain ⟨σ, hσ, hσi, tσ, -⟩ := M.exists_pathSegment i hx
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hx] at hφ ⊢
  set m := addTwo m₁ c
  set i₀ := ((M.path i)[x]).1
  set j := (M.point i).1
  have hil : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  have hc := H.isCutConfig hst
  have hmid := hc.isMiddle rfl T.isPath (γ := (0, g, (M.passRows m i a P₀ x true).middle γ))
    (H.planar_middle hst hγ).after
  have hoff : M.point c ≠ M.pathPoint i x := fun e' => by
    obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
    have := strand_of_end T.isPath hσ (Q := M.point c) (Or.inl (tσ.trans e'.symm))
    rw [hy] at this
    have e₁ := congrArg Prod.fst (Option.some.inj this)
    simp only [hyc, hσi] at e₁
    exact H.ne (Option.some.inj e₁)
  rcases Nat.lt_or_ge i₀ j with hij | hij
  · rw [if_pos hij] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_below
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.foreignLower m₁ i c a b x true)
      (Q := M.foreignLower m₁ i c a b x true) (q := q) (s := q)
      (P' := M.foreignUpper m₁ i c a b x true) (q' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle γ)) H.site.lt.le hij (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    exact hφ.isFreeLift e (length_flatMap_stateLevel hil.le) rfl
      (hmid.towerAfter_below hij.le) rfl
      (hc.hasFreeHom_lower T.isPath hij hil (H.capsCups_foreign hx hil
        (by simp [foreignBelow, markCup, turnBelow, splitPointWord, hoff])
        (fun Q hQ => by simp [foreignBelow, markCup, turnBelow, splitPointWord, hQ])
        fun Q hQ hW => by
          by_contra hne
          exact hW (by simp [foreignBelow, markCup, turnBelow, splitPointWord, hQ, hne])) rfl rfl)
  · rw [if_neg hij.not_gt] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_above
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.foreignLower m₁ i c a b x true) (q := q)
      (P' := M.foreignUpper m₁ i c a b x true) (Q' := M.foreignUpper m₁ i c a b x true)
      (q' := q') (s' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle γ)) hij hil (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    have h₁ : ((List.range' j (i₀ - j)).flatMap (stateLevel T.layers (cableBase m)
        (M.reachedMultiplicity m i x) (M.foreignUpper m₁ i c a b x true) q')).length =
        2 * (i₀ - j) := by
      have := length_flatMap_stateLevel (μ := M.reachedMultiplicity m i x) (base := cableBase m)
        (P := M.foreignUpper m₁ i c a b x true) (q := q') hil.le
      rw [List.range_eq_range', show i₀ = j + (i₀ - j) by omega, ← List.range'_append_1,
        List.flatMap_append, List.length_append, ← List.range_eq_range',
        length_flatMap_stateLevel H.site.lt.le, Nat.zero_add] at this
      omega
    exact hφ.isFreeLift e
      (by simp only [List.length_append, List.length_cons, List.length_nil, h₁,
        length_flatMap_stateLevel (show j ≤ T.layers.length from H.site.lt.le)]; omega) rfl
      (hmid.towerAfter_above hij hil.le) rfl
      (hc.hasFreeHom_upper T.isPath hij hil (H.capsCups_foreign hx hil
        (by simp [foreignAbove, markCup, turnAbove, splitPointWord, hoff])
        (fun Q hQ => by simp [foreignAbove, markCup, turnAbove, splitPointWord, hQ])
        fun Q hQ hW => by
          by_contra hne
          exact hW (by simp [foreignAbove, markCup, turnAbove, splitPointWord, hQ, hne])) rfl rfl)

variable (k) in
/-- **Slides and steps across the cut in turn** from the start, each free of three stages. -/
def IsForeignChain (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)) :
    ∀ (y : ℕ) {hst' : IsPassState (M.path i).length y false},
      (H.foreignArrow k H.site.passStart q q' g hγ ⟶ H.foreignArrow k hst' q q' g hγ) → Prop
  | 0, _, _ => False
  | 1, _, φ => IsWindowIso (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
      else 2 * M.stepLevel i 0 + 2) 3 3 φ ∧
      IsFreeLift (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 φ
  | y + 2, hst', φ => ∃ (s₁ : IsPassState (M.path i).length (y + 1) false)
      (s₂ : IsPassState (M.path i).length (y + 1) true)
      (ψ : H.foreignArrow k H.site.passStart q q' g hγ ⟶ H.foreignArrow k s₁ q q' g hγ)
      (t : H.foreignArrow k s₁ q q' g hγ ⟶ H.foreignArrow k s₂ q q' g hγ)
      (w : H.foreignArrow k s₂ q q' g hγ ⟶ H.foreignArrow k hst' q q' g hγ),
      IsForeignSite.IsForeignChain hγ (y + 1) ψ ∧
      IsWindowIso (2 * (M.point i).1) 3 3 t ∧ IsFreeLift (2 * (M.point i).1) 3 t ∧
      IsWindowIso (if M.stepLevel i (y + 1) < (M.point i).1 then 2 * M.stepLevel i (y + 1)
        else 2 * M.stepLevel i (y + 1) + 2) 3 3 w ∧
      IsFreeLift (if M.stepLevel i (y + 1) < (M.point i).1 then 2 * M.stepLevel i (y + 1)
        else 2 * M.stepLevel i (y + 1) + 2) 3 w ∧
      φ = ψ ≫ t ≫ w

/-- A chain consists of isomorphisms. -/
theorem IsForeignChain.isIso :
    ∀ {y : ℕ} {hst' : IsPassState (M.path i).length y false}
      {φ : H.foreignArrow k H.site.passStart q q' g hγ ⟶ H.foreignArrow k hst' q q' g hγ},
      H.IsForeignChain k hγ y φ → IsIso φ
  | 0, _, _, hφ => hφ.elim
  | 1, _, _, hφ => hφ.1.isIso
  | y + 2, _, _, ⟨_, _, _, _, _, hψ, ht, _, hw, _, rfl⟩ => by
    have := IsForeignChain.isIso (y := y + 1) hψ
    have := ht.isIso
    have := hw.isIso
    infer_instance

/-- **A composite of the steps of the way is a chain**, between two changes. -/
theorem exists_foreignChain (hc : IsCapsCups H.site.siteWidth (M.ringWord m₁ c b P₀ γ))
    {κ₀ : H.foreignArrow k H.site.passStart q q' g hγ ⟶
      H.site.passArrow k H.site.passStart q q' g hγ} (hκ₀ : H.IsForeignIso κ₀) :
    ∀ {y : ℕ} (_ : y ≤ (M.path i).length) {hst' : IsPassState (M.path i).length y false}
      {φ : H.site.passArrow k H.site.passStart q q' g hγ ⟶ H.site.passArrow k hst' q q' g hγ},
      H.site.IsWayChain q q' hγ y φ →
      ∃ (χ : H.foreignArrow k H.site.passStart q q' g hγ ⟶ H.foreignArrow k hst' q q' g hγ)
        (κ : H.foreignArrow k hst' q q' g hγ ⟶ H.site.passArrow k hst' q q' g hγ),
        H.IsForeignChain k hγ y χ ∧ H.IsForeignIso κ ∧ κ₀ ≫ φ = χ ≫ κ
  | 0, _, _, _, hφ => hφ.elim
  | 1, hy, hst', φ, hφ => by
    have h0 : 0 < (M.path i).length := hy
    obtain ⟨w, κ, hw, hκ, e⟩ := H.exists_foreignSlide h0 H.site.passStart hst' hφ hκ₀
    exact ⟨w, κ, ⟨hw, H.isFreeLift_foreignSlide (hS := H.towerAfter_foreign hst' hγ q q' g) h0 hw⟩,
      hκ, e.symm⟩
  | y + 2, hy, hst', φ, hφ => by
    obtain ⟨s₁, s₂, ψ, τ, χ, hψ, hτ, hχ, rfl⟩ := hφ
    have hlt : y + 1 < (M.path i).length := hy
    obtain ⟨χ₀, κ, hχ₀, hκ, e⟩ := exists_foreignChain hc hκ₀ (y := y + 1) hlt.le hψ
    obtain ⟨κ₁, hκ₁⟩ := H.exists_foreignIso (k := k) (q := q) (q' := q') (g := g) (hγ := hγ) s₂
    obtain ⟨w, κ', hw, hκ', e'⟩ := H.exists_foreignSlide hlt s₂ hst' hχ hκ₁
    have h₁ := IsForeignIso.isWindowIso H hκ₁
    have h₀ := IsForeignIso.isWindowIso H hκ
    have := h₁.isIso
    refine ⟨χ₀ ≫ (κ ≫ τ ≫ inv κ₁) ≫ w, κ',
      ⟨s₁, s₂, χ₀, κ ≫ τ ≫ inv κ₁, w, hχ₀, h₀.comp (hτ.comp h₁.inv), ?_, hw,
        H.isFreeLift_foreignSlide (hS := H.towerAfter_foreign hst' hγ q q' g) hlt hw, rfl⟩, hκ', ?_⟩
    · exact ((H.site.isFreeLift_passTransfer hc (by omega) hlt hτ).comp_iso h₁.inv).iso_comp h₀
    · simp only [Category.assoc, reassoc_of% e]
      rw [e', IsIso.inv_hom_id_assoc]

/-- **The way is a chain**: the chosen family round the component, read beside the cup. -/
theorem exists_wayFamily_eq (hc : IsCapsCups H.site.siteWidth (M.ringWord m₁ c b P₀ γ)) :
    ∃ (κ₀ : H.foreignArrow k H.site.passStart q q' g hγ ⟶
        H.site.passArrow k H.site.passStart q q' g hγ)
      (χ : H.foreignArrow k H.site.passStart q q' g hγ ⟶
        H.foreignArrow k H.site.passEnd q q' g hγ)
      (κ : H.foreignArrow k H.site.passEnd q q' g hγ ⟶
        H.site.passArrow k H.site.passEnd q q' g hγ) (_ : IsIso κ₀),
      H.IsForeignIso κ₀ ∧ H.IsForeignChain k hγ (M.path i).length χ ∧ H.IsForeignIso κ ∧
        H.site.wayFamily k q q' g _ hγ = inv κ₀ ≫ χ ≫ κ := by
  obtain ⟨κ₀, hκ₀⟩ := H.exists_foreignIso (k := k) (q := q) (q' := q') (g := g) (hγ := hγ)
    H.site.passStart
  obtain ⟨χ, κ, hχ, hκ, e⟩ := H.exists_foreignChain hc hκ₀ le_rfl
    (H.site.isWayChain_wayFamily k q q' g _ hγ)
  have := (IsForeignIso.isWindowIso H hκ₀).isIso
  exact ⟨κ₀, χ, κ, this, hκ₀, hχ, hκ, by rw [IsIso.eq_inv_comp]; exact e⟩

end IsForeignSite

end FoamCat.TangleMarking

end
