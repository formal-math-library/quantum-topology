/-
The coarse way of a ring read at the states with the cup at the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledStart
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedCircuits
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FreeWindows

/-!
# Rings at the states with the cup at the mark

A ring goes round the component through the states of the way.  Read at the states with the cup at
the mark it is a shift of the middle stage, a birth in the window of the first segment, and then in
turn a step across the cut and a slide, all maps with free classes of three stages, and a last
map of the three stages at the cut.  These are the maps that a refinement of the states compares
with moves of the finer diagram.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsStraddledChain`: steps and slides in turn.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_straddledChain`: the way is such a chain.
* `FoamCat.TangleMarking.IsBandSite.exists_straddledHead`,
  `FoamCat.TangleMarking.IsBandSite.exists_straddledTail`: a birth and the way, the way back and
  a death.
* `FoamCat.TangleMarking.IsBandSite.exists_straddledBirth`,
  `FoamCat.TangleMarking.IsBandSite.exists_straddledDeath`: **rings**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ x : ℕ}

namespace IsBandSite

/-- The words on the ends of the segments at the window of a slide are caps followed by cups:
caps off the mark, and cups at the mark, which never has a cap ahead of it in such a window. -/
theorem capsCups_straddle (hx₁ : 1 ≤ x) (hx : x < (M.path i).length) {i₀ : ℕ}
    (hi₀ : ((M.path i)[x]).1 = i₀) (hil : i₀ < T.layers.length) {W : ℕ × ℕ → List PlanarPiece}
    (hmark : ∀ p ∈ W (M.point i), ∃ t, p = PlanarPiece.cup t)
    (hcap : ∀ Q, Q ≠ M.point i → ∀ p ∈ W Q, ∃ t, p = PlanarPiece.cap t)
    (hat : ∀ Q, Q ≠ M.point i → W Q ≠ [] → Q = M.pathPoint i x) :
    ∀ τ ∈ layerSegments T.layers[i₀] i₀, ∃ y z, W τ.tail ++ W τ.head = y ++ z ∧
      (∀ p ∈ y, ∃ t, p = PlanarPiece.cap t) ∧ ∀ p ∈ z, ∃ t, p = PlanarPiece.cup t := by
  intro τ hτ
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hτ
  have hne : τ.tail ≠ τ.head := (isEnd_layerSegments ht).2
  have g : segmentAt T.layers (i₀, t) = some τ :=
    segmentAt_eq_some.2 ⟨_, List.getElem?_eq_getElem hil, ht⟩
  by_cases hT : τ.tail = M.point i
  · by_cases hH : W τ.head = []
    · exact ⟨[], W τ.tail, by simp [hH], by simp, hT ▸ hmark⟩
    · have hh := hat _ (fun e => hne (hT.trans e.symm)) hH
      obtain ⟨σ, hσ, -, tσ, dσ⟩ := M.exists_pathSegment i (show 0 < (M.path i).length by omega)
      have e₀ : (i₀, t) = (M.path i)[0] :=
        tail_inj T.isPath g hσ (hT.trans ((M.pathPoint_zero i).symm.trans tσ.symm))
      obtain rfl : τ = σ := Option.some_injective _ (g.symm.trans (e₀ ▸ hσ))
      obtain ⟨-, rfl⟩ := M.pathPoint_inj i hx (M.one_lt_length_path i) (hh.symm.trans dσ)
      exact absurd (hi₀.trans (congrArg Prod.fst e₀)) (M.layer_ne_first (M.one_lt_length_path i))
  · by_cases hH : τ.head = M.point i
    · exact ⟨W τ.tail, W τ.head, rfl, hcap _ hT, hH ▸ hmark⟩
    · refine ⟨W τ.tail ++ W τ.head, [], by simp, fun p hp => ?_, by simp⟩
      rcases List.mem_append.1 hp with hp | hp
      exacts [hcap _ hT p hp, hcap _ hH p hp]

variable (h : M.IsBandSite m i a P₀) {q q' : ℕ → ℤ} {g : ℤ} {β : List PlanarPiece}
  {hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
    (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β}

include h

variable (k) in
/-- The tower of a state with the cup at the mark as an arrow. -/
abbrev straddledArrow {e : Bool} (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ) (g : ℤ)
    {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g)

/-- **A slide with the cup at the mark is free.** -/
theorem isFreeLift_straddleSlide {hst : IsPassState (M.path i).length x true} {S : List TowerStage}
    {hS : towerAfter u.length S = v.length} (hx₁ : 1 ≤ x) (hx : x < (M.path i).length)
    {φ : h.straddledArrow k hst q q' g hβ ⟶
      towerArrow k u.length S hS}
    (hφ : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 φ) :
    IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 φ := by
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment i hx
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hx] at hφ ⊢
  set i₀ := ((M.path i)[x]).1
  set j := (M.point i).1
  have hil : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  have hc := h.isCutConfig_straddle hst
  have hmid := hc.isMiddle rfl T.isPath (γ := (0, g, (M.passRows m i a P₀ x true).middle β))
    (h.planar_straddleMiddle hst hβ).after
  have hoff : M.point i ≠ M.pathPoint i x := fun e => by
    have := (M.pathPoint_inj i hx (y := 0) (by omega)
      (e.symm.trans (M.pathPoint_zero i).symm)).2
    omega
  rcases Nat.lt_or_ge i₀ j with hij | hij
  · rw [if_pos hij] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_below
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.straddleLower m i a x true)
      (Q := M.straddleLower m i a x true) (q := q) (s := q)
      (P' := M.straddleUpper m i a x true) (q' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle β)) h.lt.le hij (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    exact hφ.isFreeLift e (length_flatMap_stateLevel hil.le) rfl
      (hmid.towerAfter_below hij.le) rfl
      (hc.hasFreeHom_lower T.isPath hij hil (capsCups_straddle hx₁ hx rfl hil
        (by simp [straddleBelow, markCup, turnBelow, splitPointWord, hoff])
        (fun Q hQ => by simp [straddleBelow, markCup, turnBelow, splitPointWord, hQ])
        fun Q hQ hW => by
          by_contra hne
          exact hW (by simp [straddleBelow, markCup, turnBelow, splitPointWord, hQ, hne])) rfl rfl)
  · rw [if_neg hij.not_gt] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_above
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.straddleLower m i a x true) (q := q)
      (P' := M.straddleUpper m i a x true) (Q' := M.straddleUpper m i a x true)
      (q' := q') (s' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle β)) hij hil (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    have h₁ : ((List.range' j (i₀ - j)).flatMap (stateLevel T.layers (cableBase m)
        (M.reachedMultiplicity m i x) (M.straddleUpper m i a x true) q')).length =
        2 * (i₀ - j) := by
      have := length_flatMap_stateLevel (μ := M.reachedMultiplicity m i x) (base := cableBase m)
        (P := M.straddleUpper m i a x true) (q := q') hil.le
      rw [List.range_eq_range', show i₀ = j + (i₀ - j) by omega, ← List.range'_append_1,
        List.flatMap_append, List.length_append, ← List.range_eq_range',
        length_flatMap_stateLevel h.lt.le, Nat.zero_add] at this
      omega
    exact hφ.isFreeLift e
      (by simp only [List.length_append, List.length_cons, List.length_nil, h₁,
        length_flatMap_stateLevel (show j ≤ T.layers.length from h.lt.le)]; omega) rfl
      (hmid.towerAfter_above hij hil.le) rfl
      (hc.hasFreeHom_upper T.isPath hij hil (capsCups_straddle hx₁ hx rfl hil
        (by simp [straddleAbove, markCup, turnAbove, splitPointWord, hoff])
        (fun Q hQ => by simp [straddleAbove, markCup, turnAbove, splitPointWord, hQ])
        fun Q hQ hW => by
          by_contra hne
          exact hW (by simp [straddleAbove, markCup, turnAbove, splitPointWord, hQ, hne])) rfl rfl)

omit hβ in
/-- **A step across the cut is free**, if the word leaves no circle. -/
theorem isFreeLift_passTransfer {hst : IsPassState (M.path i).length x false}
    {γ : List PlanarPiece} {hγ : IsPlanarWord h.siteWidth h.siteWidth' γ}
    (hc : IsCapsCups h.siteWidth γ) {S : List TowerStage}
    {hS : towerAfter u.length S = v.length} (hx₁ : 1 ≤ x) (hx : x < (M.path i).length)
    {φ : h.passArrow k hst q q' g hγ ⟶ towerArrow k u.length S hS}
    (hφ : IsWindowIso (2 * (M.point i).1) 3 3 φ) : IsFreeLift (2 * (M.point i).1) 3 φ := by
  obtain ⟨pre, post, hl, eS, hpre, hB⟩ := h.exists_cutWindow q q' hst hγ g
  obtain ⟨hR, eL, eU⟩ := h.valid_passRows (e := false) hx₁ hx
  obtain ⟨p, p'⟩ := hR.planar_rows (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1))
    (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1))
  obtain ⟨-, -, D, hD⟩ := PassRows.exists_smoothings (k := k) hR hγ hc
  have hp : IsPlanarWord (sideBottoms (M.passLower m i a x false (M.point i).1)).sum
      (sideTops (M.passUpper m i a x false (M.point i).1)).sum
      (sideWord (M.passLower m i a x false (M.point i).1) ++
        (M.passRows m i a P₀ x false).middle γ ++
        sideWord (M.passUpper m i a x false (M.point i).1)) := by
    rw [eL, eU]
    exact (p.append (hR.planar_middle hγ)).append p'
  obtain ⟨E, hE⟩ : ∃ E : TemperleyLiebB.Diagram
      (sideBottoms (M.passLower m i a x false (M.point i).1)).sum
      (sideTops (M.passUpper m i a x false (M.point i).1)).sum,
      HasSmoothing k _ (sideWord (M.passLower m i a x false (M.point i).1) ++
        (M.passRows m i a P₀ x false).middle γ ++
        sideWord (M.passUpper m i a x false (M.point i).1)) E 0 := by
    rw [eL, eU]
    exact ⟨D, hD⟩
  exact hφ.isFreeLift eS hl rfl hpre hB (hasFreeHom_planarWindow hB hp hE)

variable (k) in
/-- **Steps across the cut and slides in turn**, from the end of the first slide, each free of
three stages. -/
def IsStraddledChain (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β)
    {hst : IsPassState (M.path i).length 1 false} :
    ∀ (y : ℕ) {hst' : IsPassState (M.path i).length y false},
      (h.straddledArrow k hst q q' g hβ ⟶
        h.straddledArrow k hst' q q' g hβ) → Prop
  | 0, _, _ => False
  | 1, _, φ => φ = 𝟙 _
  | y + 2, hst', φ => ∃ (s₁ : IsPassState (M.path i).length (y + 1) false)
      (s₂ : IsPassState (M.path i).length (y + 1) true)
      (ψ : h.straddledArrow k hst q q' g hβ ⟶
        h.straddledArrow k s₁ q q' g hβ)
      (t : h.straddledArrow k s₁ q q' g hβ ⟶
        h.straddledArrow k s₂ q q' g hβ)
      (w : h.straddledArrow k s₂ q q' g hβ ⟶
        h.straddledArrow k hst' q q' g hβ),
      IsBandSite.IsStraddledChain hβ (y + 1) ψ ∧
      IsWindowIso (2 * (M.point i).1) 3 3 t ∧ IsFreeLift (2 * (M.point i).1) 3 t ∧
      IsWindowIso (if M.stepLevel i (y + 1) < (M.point i).1 then 2 * M.stepLevel i (y + 1)
        else 2 * M.stepLevel i (y + 1) + 2) 3 3 w ∧
      IsFreeLift (if M.stepLevel i (y + 1) < (M.point i).1 then 2 * M.stepLevel i (y + 1)
        else 2 * M.stepLevel i (y + 1) + 2) 3 w ∧
      φ = ψ ≫ t ≫ w

/-- A chain consists of isomorphisms. -/
theorem IsStraddledChain.isIso {hst : IsPassState (M.path i).length 1 false} :
    ∀ {y : ℕ} {hst' : IsPassState (M.path i).length y false}
      {φ : h.straddledArrow k hst q q' g hβ ⟶
        h.straddledArrow k hst' q q' g hβ},
      h.IsStraddledChain k hβ y φ → IsIso φ
  | 0, _, _, hφ => hφ.elim
  | 1, _, _, hφ => by obtain rfl := hφ; infer_instance
  | y + 2, _, _, ⟨_, _, _, _, _, hψ, ht, _, hw, _, rfl⟩ => by
    have := IsStraddledChain.isIso (y := y + 1) hψ
    have := ht.isIso
    have := hw.isIso
    infer_instance

/-- **The way is a chain**: read at the states with the cup at the mark, it is the first slide and
a chain. -/
theorem exists_straddledChain (hc : IsCapsCups h.siteWidth (M.ringWord m i a P₀ β))
    {hst : IsPassState (M.path i).length 1 false}
    {κ₀ : h.straddledArrow k h.passStart q q' g hβ ⟶
      h.passArrow k h.passStart q q' g (h.planar_ringWord hβ)}
    (hκ₀ : M.IsStraddleIso m i a P₀ 0 true q q' g β κ₀) :
    ∀ {y : ℕ} (_ : y ≤ (M.path i).length) {hst' : IsPassState (M.path i).length y false}
      {φ : h.passArrow k h.passStart q q' g (h.planar_ringWord hβ) ⟶
        h.passArrow k hst' q q' g (h.planar_ringWord hβ)},
      h.IsWayChain q q' (h.planar_ringWord hβ) y φ →
      ∃ (w₀ : h.straddledArrow k h.passStart q q' g hβ ⟶
          h.straddledArrow k hst q q' g hβ)
        (χ : h.straddledArrow k hst q q' g hβ ⟶
          h.straddledArrow k hst' q q' g hβ)
        (κ : h.straddledArrow k hst' q q' g hβ ⟶
          h.passArrow k hst' q q' g (h.planar_ringWord hβ)),
        IsWindowIso (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
          else 2 * M.stepLevel i 0 + 2) 3 3 w₀ ∧
        h.IsStraddledChain k hβ y χ ∧ M.IsStraddleIso m i a P₀ y false q q' g β κ ∧
        κ₀ ≫ φ = w₀ ≫ χ ≫ κ
  | 0, _, _, _, hφ => hφ.elim
  | 1, hy, hst', φ, hφ => by
    have h0 : 0 < (M.path i).length := hy
    obtain ⟨w₀, κ, hw₀, hκ, e⟩ := h.exists_straddleSlide (hβ := hβ) h0 h.passStart hst'
      (by rw [M.stepLevel_eq h0]; rfl) hφ hκ₀
    exact ⟨w₀, 𝟙 _, κ, hw₀, rfl, hκ, by simpa using e.symm⟩
  | y + 2, hy, hst', φ, hφ => by
    obtain ⟨s₁, s₂, ψ, τ, χ, hψ, hτ, hχ, rfl⟩ := hφ
    have hlt : y + 1 < (M.path i).length := hy
    obtain ⟨w₀, χ₀, κ, hw₀, hχ₀, hκ, e⟩ :=
      exists_straddledChain hc hκ₀ (y := y + 1) hlt.le hψ
    obtain ⟨κ₁, hκ₁⟩ := h.exists_straddleIso (k := k) s₂ q q' g hβ
    obtain ⟨w, κ', hw, hκ', e'⟩ := h.exists_straddleSlide (hβ := hβ) hlt s₂ hst'
      (by rw [M.stepLevel_eq hlt]; rfl) hχ hκ₁
    have := hκ₁.isWindowIso.isIso
    have hw' := h.isFreeLift_straddleSlide (hst := s₂) (hβ := hβ)
      (hS := h.towerAfter_straddledTower hst' hβ q q' g)
      (by omega) hlt hw
    refine ⟨w₀, χ₀ ≫ (κ ≫ τ ≫ inv κ₁) ≫ w, κ', hw₀,
      ⟨s₁, s₂, χ₀, κ ≫ τ ≫ inv κ₁, w, hχ₀, hκ.isWindowIso.comp (hτ.comp hκ₁.isWindowIso.inv),
        ?_, hw, hw', rfl⟩, hκ', ?_⟩
    · exact ((h.isFreeLift_passTransfer hc (by omega) hlt hτ).comp_iso
        hκ₁.isWindowIso.inv).iso_comp hκ.isWindowIso
    · simp only [Category.assoc, reassoc_of% e]
      rw [e', IsIso.inv_hom_id_assoc]

variable {hn : M.IsSiteWord m i P₀ β} {W : List PlanarPiece}
  {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}
  (hc : IsCapsCups h.siteWidth (M.ringWord m i a P₀ β))
  (lβ : HasLoops k (M.siteStrands m i) (β.map (PlanarPiece.move (M.siteOffset m i P₀))) 0)
  (lβ' : HasLoops k (M.siteStrands m i) ((M.startWord m i a P₀ (M.ringWord m i a P₀ β)).map
    (PlanarPiece.move (M.siteOffset m i P₀))) 1)
  (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
    (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
  (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
    ((M.endWord m i a P₀ (M.ringWord m i a P₀ β)).map
      (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
  {hst : IsPassState (M.path i).length 1 false}
  {hsL : IsPassState (M.path i).length (M.path i).length false}

include hc lβ lβ' in
/-- **A birth and the way, at the states with the cup at the mark**: a shift of the middle stage, a
birth in the window of the first segment, a chain, and the change to the state of the way. -/
theorem exists_straddledHead
    {B₁ : h.siteArrow k q q' g hn ⟶
      h.passArrow k h.passStart q q' (g - 1) (h.planar_ringWord hβ)}
    (hB₁ : IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hn)
      (h.towerAfter_passTower h.passStart (h.planar_ringWord hβ) q q' (g - 1)) B₁) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (σ : h.siteArrow k q q' g hn ⟶
        h.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hn)
      (b : h.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hn ⟶
        h.straddledArrow k hst q q' (g - 1) hβ)
      (χ : h.straddledArrow k hst q q' (g - 1) hβ ⟶
        h.straddledArrow k hsL q q' (g - 1) hβ)
      (κ : h.straddledArrow k hsL q q' (g - 1) hβ ⟶
        h.passArrow k h.passEnd q q' (g - 1) (h.planar_ringWord hβ)),
      IsWindowIso (2 * j) 3 3 σ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 b ∧
      h.IsStraddledChain k hβ (M.path i).length χ ∧ IsWindowIso (2 * j) 3 3 κ ∧
      EqUpToUnit k (B₁ ≫ h.wayFamily k q q' (g - 1) _ (h.planar_ringWord hβ))
        (σ ≫ b ≫ χ ≫ κ) := by
  intro up j
  obtain ⟨Φ, hΦ, -⟩ := h.exists_siteShift (k := k) (q := q) (q' := q')
    (p := startShift (!up) j 1 q) (p' := startShift up j 1 q') (d := -1)
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j by omega)])
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j by omega)])
    (by cases up <;> simp [startShift, j] <;> ring)
  have hσ := hΦ (show g + -1 = g - 1 by ring) hn
  set σ := Φ (show g + -1 = g - 1 by ring) hn
  have := hσ.isIso
  obtain ⟨B, R, hBR, hfreeB, -⟩ := h.exists_straddleBirth (k := k) (q := q) (q' := q')
    (g := g - 1) (δ := 1) (hn := hn) (Or.inl rfl) h.passStart hβ
  obtain ⟨κ₀, hκ₀⟩ := h.exists_straddleIso (k := k) h.passStart q q' (g - 1) hβ
  obtain ⟨w₀, χ, κ, hw₀, hχ, hκ, e⟩ := h.exists_straddledChain (hβ := hβ) hc (hst := hst) hκ₀ le_rfl
    (h.isWayChain_wayFamily k q q' (g - 1) _ (h.planar_ringWord hβ))
  obtain ⟨pre, post, S, S', hl, hlS, hlS', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g - 1) hn (h.planar_ringWord hβ)
  have := hκ₀.isWindowIso.isIso
  have hX := ((hσ.retract.comp hBR).comp hκ₀.isWindowIso.retract).isStageMove_of_source
    (Or.inl ⟨B₁, hB₁⟩)
  have hstart : EqUpToUnit k B₁ ((σ ≫ B) ≫ κ₀) :=
    eqUpToUnit_localMoves hl hlS hlS' hpre ((wordAfter_stagesWord _ _).symm.trans p.after)
      ((wordAfter_stagesWord _ _).symm.trans p'.after) eS eS' p.crossings p'.crossings
      (w.symm ▸ lβ) (w'.symm ▸ lβ') eh (δ := 1) (by omega) (by norm_num) hB₁ hX.1
  refine ⟨σ, B ≫ w₀, χ, κ, hσ, (hfreeB rfl).comp_iso hw₀, hχ, hκ.isWindowIso,
    (hstart.comp_right _).trans (.of_eq ?_)⟩
  simp [e]

include hc lβ lβ' in
/-- **The way back and a death, at the states with the cup at the mark**: the change from the state
of the way, a chain backwards, a death in the window of the first segment and a shift of the middle
stage. -/
theorem exists_straddledTail
    {D₁ : h.passArrow k h.passStart q q' (g + 1) (h.planar_ringWord hβ) ⟶
      h.siteArrow k q q' g hn}
    (hD₁ : IsStageMove (2 * (M.point i).1) _ _
      (h.towerAfter_passTower h.passStart (h.planar_ringWord hβ) q q' (g + 1))
      (h.towerAfter_siteTower q q' g hn) D₁) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (κ : h.straddledArrow k hsL q q' (g + 1) hβ ⟶
        h.passArrow k h.passEnd q q' (g + 1) (h.planar_ringWord hβ))
      (_ : IsIso κ)
      (χ : h.straddledArrow k hst q q' (g + 1) hβ ⟶
        h.straddledArrow k hsL q q' (g + 1) hβ)
      (_ : IsIso χ)
      (d : h.straddledArrow k hst q q' (g + 1) hβ ⟶
        h.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hn)
      (σ : h.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hn ⟶
        h.siteArrow k q q' g hn),
      IsWindowIso (2 * j) 3 3 κ ∧ h.IsStraddledChain k hβ (M.path i).length χ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 d ∧
      IsWindowIso (2 * j) 3 3 σ ∧
      EqUpToUnit k (inv (h.wayFamily k q q' (g + 1) _ (h.planar_ringWord hβ)) ≫ D₁)
        (inv κ ≫ inv χ ≫ d ≫ σ) := by
  intro up j
  obtain ⟨Φ, hΦ, -⟩ := h.exists_siteShift (k := k) (q := q) (q' := q')
    (p := startShift (!up) j (-1) q) (p' := startShift up j (-1) q') (d := 1)
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j by omega)])
    (fun l hl => by cases up <;> simp [startShift, Function.update_of_ne (show l ≠ j by omega)])
    (by cases up <;> simp [startShift, j] <;> ring)
  have hσ := hΦ (show g + 1 = g + 1 from rfl) hn
  set σ := Φ (show g + 1 = g + 1 from rfl) hn
  have := hσ.isIso
  obtain ⟨B, R, hBR, -, hfreeR⟩ := h.exists_straddleBirth (k := k) (q := q) (q' := q')
    (g := g + 1) (δ := -1) (hn := hn) (Or.inr rfl) h.passStart hβ
  obtain ⟨κ₀, hκ₀⟩ := h.exists_straddleIso (k := k) h.passStart q q' (g + 1) hβ
  obtain ⟨w₀, χ, κ, hw₀, hχ, hκ, e⟩ := h.exists_straddledChain (hβ := hβ) hc (hst := hst) hκ₀ le_rfl
    (h.isWayChain_wayFamily k q q' (g + 1) _ (h.planar_ringWord hβ))
  have := hκ₀.isWindowIso.isIso
  have := hκ.isWindowIso.isIso
  have := hw₀.isIso
  have hχi : IsIso χ := IsStraddledChain.isIso h (hβ := hβ) hχ
  obtain ⟨pre, post, S, S', hl, hlS, hlS', hpre, -, w, w', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g + 1) hn (h.planar_ringWord hβ)
  have hX := ((hσ.retract.comp hBR).comp hκ₀.isWindowIso.retract).isStageMove_of_source
    (Or.inr ⟨D₁, hD₁⟩)
  have hstart : EqUpToUnit k D₁ (inv κ₀ ≫ R ≫ inv σ) :=
    eqUpToUnit_localMoves hl hlS' hlS hpre ((wordAfter_stagesWord _ _).symm.trans p'.after)
      ((wordAfter_stagesWord _ _).symm.trans p.after) eS' eS p'.crossings p.crossings
      (w'.symm ▸ lβ') (w.symm ▸ lβ) eh.symm (δ := 1) (by omega) (by norm_num) hD₁ hX.2
  refine ⟨κ, inferInstance, χ, hχi, inv w₀ ≫ R, inv σ, hκ.isWindowIso, hχ,
    (hfreeR rfl).iso_comp hw₀.inv, hσ.inv, (hstart.comp_left _).trans (.of_eq ?_)⟩
  have e' : h.wayFamily k q q' (g + 1) _ (h.planar_ringWord hβ) = inv κ₀ ≫ w₀ ≫ χ ≫ κ := by
    rw [IsIso.eq_inv_comp]
    exact e
  simp [e']

include hc lβ lβ' lW lW'

/-- **A ring born, at the states with the cup at the mark**: a shift of the middle stage, a birth
in the window of the first segment, a chain, and a map at the cut. -/
theorem exists_straddledBirth {f : h.siteArrow k q q' g hn ⟶ h.update.siteArrow k q q' g hW}
    (hf : h.IsRingBirth hn (h.planar_ringWord hβ) hW f) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (σ : h.siteArrow k q q' g hn ⟶
        h.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hn)
      (b : h.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hn ⟶
        h.straddledArrow k hst q q' (g - 1) hβ)
      (χ : h.straddledArrow k hst q q' (g - 1) hβ ⟶
        h.straddledArrow k hsL q q' (g - 1) hβ)
      (e : h.straddledArrow k hsL q q' (g - 1) hβ ⟶
        h.update.siteArrow k q q' g hW),
      IsWindowIso (2 * j) 3 3 σ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 b ∧
      h.IsStraddledChain k hβ (M.path i).length χ ∧ IsFreeLift (2 * j) 3 e ∧
      EqUpToUnit k f (σ ≫ b ≫ χ ≫ e) := by
  intro up j
  obtain ⟨B₁, C, hB₁, hC, rfl⟩ := hf
  obtain ⟨σ, b, χ, κ, hσ, hb, hχ, hκ, e⟩ :=
    h.exists_straddledHead (hst := hst) (hsL := hsL) hc lβ lβ' hB₁
  obtain ⟨pre₁, post₁, E, E', hl₁, hlE, hlE', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g - 1) hW (h.planar_ringWord hβ)
  have hCfree : IsFreeLift (2 * j) 3 C :=
    isFreeLift_planar hl₁ hlE' hlE hpre₁ ((wordAfter_stagesWord _ _).symm.trans p₁'.after)
      ((wordAfter_stagesWord _ _).symm.trans p₁.after) eT' eT p₁'.crossings p₁.crossings
      (v₁'.symm ▸ lW') (v₁.symm ▸ lW) eh₁.symm (δ := -1) (by omega) (by norm_num) hC
  refine ⟨σ, b, χ, κ ≫ C, hσ, hb, hχ, hCfree.iso_comp hκ, ?_⟩
  simpa only [Category.assoc] using e.comp_right C

/-- **A ring dying, at the states with the cup at the mark**: the same backwards. -/
theorem exists_straddledDeath {f : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hn}
    (hf : h.IsRingDeath hn (h.planar_ringWord hβ) hW f) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (e : h.update.siteArrow k q q' g hW ⟶
        h.straddledArrow k hsL q q' (g + 1) hβ)
      (χ : h.straddledArrow k hst q q' (g + 1) hβ ⟶
        h.straddledArrow k hsL q q' (g + 1) hβ)
      (_ : IsIso χ)
      (d : h.straddledArrow k hst q q' (g + 1) hβ ⟶
        h.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hn)
      (σ : h.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hn ⟶
        h.siteArrow k q q' g hn),
      IsFreeLift (2 * j) 3 e ∧ h.IsStraddledChain k hβ (M.path i).length χ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 d ∧
      IsWindowIso (2 * j) 3 3 σ ∧ EqUpToUnit k f (e ≫ inv χ ≫ d ≫ σ) := by
  intro up j
  obtain ⟨C, D₁, hC, hD₁, rfl⟩ := hf
  obtain ⟨κ, hκi, χ, hχi, d, σ, hκ, hχ, hd, hσ, e⟩ :=
    h.exists_straddledTail (hst := hst) (hsL := hsL) hc lβ lβ' hD₁
  obtain ⟨pre₁, post₁, E, E', hl₁, hlE, hlE', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a P₀) q q'
      (h.endWin q q') (g := g) (g₁ := g + 1) hW (h.planar_ringWord hβ)
  have hCfree : IsFreeLift (2 * j) 3 C :=
    isFreeLift_planar hl₁ hlE hlE' hpre₁ ((wordAfter_stagesWord _ _).symm.trans p₁.after)
      ((wordAfter_stagesWord _ _).symm.trans p₁'.after) eT eT' p₁.crossings p₁'.crossings
      (v₁.symm ▸ lW) (v₁'.symm ▸ lW') eh₁ (δ := -1) (by omega) (by norm_num) hC
  exact ⟨C ≫ inv κ, χ, hχi, d, σ, hCfree.comp_iso hκ.inv, hχ, hd, hσ,
    by simpa only [Category.assoc] using e.comp_left C⟩

end IsBandSite

end TangleMarking

end FoamCat

end
