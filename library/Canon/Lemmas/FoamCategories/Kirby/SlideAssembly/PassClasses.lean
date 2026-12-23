/-
Classes of the middle stage in the states of the way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassStates

/-!
# The classes of the middle stage

In every state the maps between the middle stages of two words that are apart are multiples of
one that is not zero, and they lift to the towers.  A family of maps between the towers of two
states is natural if it commutes with the lifts of such maps up to units; composites of natural
families are natural.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.passArrow`: the towers as arrows.
* `FoamCat.TangleMarking.IsBandSite.IsNaturalPass`: natural families.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_middleClass`: the classes.
* `FoamCat.TangleMarking.IsBandSite.IsNaturalPass.comp`: composites.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A lift read with other names for the window. -/
theorem IsLift.exists_congr_window {k : Type} [CommRing k] {n b m c m' c' pos : ℕ}
    {B B' D D' : List TowerStage} {hB : towerAfter m B = c} {hB' : towerAfter m B' = c}
    {hD : towerAfter m' D = c'} {hD' : towerAfter m' D' = c'} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsLift pos g f) (em : m = m')
    (ec : c = c') (eB : B = D) (eB' : B' = D') :
    ∃ g' : towerArrow k m' D hD ⟶ towerArrow k m' D' hD',
      IsLift pos g' f ∧ (g ≠ 0 → g' ≠ 0) := by
  subst em ec eB eB'
  exact ⟨g, h, id⟩

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ x : ℕ} {e : Bool}

variable (h : M.IsBandSite m i a P₀) (k : Type) [Field k]

/-- The strands of the two bundles below the middle stage. -/
abbrev siteWidth (_ : M.IsBandSite m i a P₀) : ℕ :=
  M.siteBelow m i P₀ + M.siteBelow m i (P₀ + 1)

/-- The strands of the two bundles above the middle stage. -/
abbrev siteWidth' (_ : M.IsBandSite m i a P₀) : ℕ :=
  M.siteAbove m i P₀ + M.siteAbove m i (P₀ + 1)

/-- The tower of a state as an arrow. -/
abbrev passArrow (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ) (g : ℤ)
    {β : List PlanarPiece} (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (M.passTower m i a P₀ x e q q' g β) (h.towerAfter_passTower hst hβ q q' g)

/-- The middle stage of a state as an arrow. -/
abbrev middleArrow (hst : IsPassState (M.path i).length x e) (g : ℤ) {β : List PlanarPiece}
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) :
    (⟨(M.midBelow m i x e).sum⟩ : TangleBicat k) ⟶ ⟨(M.midAbove m i x e).sum⟩ :=
  towerArrow k _ [(0, g, (M.passRows m i a P₀ x e).middle β)] (h.planar_passMiddle hst hβ).after

variable {k}

/-- **The classes between the middle stages of two words that are apart** are multiples of one
that is not zero. -/
theorem exists_middleClass (hst : IsPassState (M.path i).length x e) {β β₁ : List PlanarPiece}
    {δ g g₁ : ℤ} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ δ) (hg : g - g₁ = δ) :
    ∃ U : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁, U ≠ 0 ∧
      ∀ U' : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁,
        U' ≠ 0 → EqUpToUnit k U' U := by
  set L := ((M.midBelow m i x e).take P₀).map fun n => (n, ([] : List PlanarPiece))
  set R := ((M.midBelow m i x e).drop (P₀ + 2)).map fun n => (n, ([] : List PlanarPiece))
  let Q : PassRows := ⟨L, R, L, R⟩
  have straight : ∀ l : List ℕ, ∀ p ∈ l.map fun n => (n, ([] : List PlanarPiece)),
      Fits p.1 p.2 ∧ wordCrossings p.2 = 0 ∧ IsCapsCups p.1 p.2 := fun l p hp => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨trivial, rfl, isCapsCups_nil n⟩
  have eq : ∀ l : List ℕ, sideBottoms (l.map fun n => (n, ([] : List PlanarPiece))) =
      sideTops (l.map fun n => (n, ([] : List PlanarPiece))) := fun l => by
    simp [sideBottoms, sideTops, Function.comp_def, wordAfter]
  have st : ∀ l : List ℕ, stackPieces (l.map fun n => (n, ([] : List PlanarPiece)))
      (l.map fun n => (n, ([] : List PlanarPiece))) = l.map fun n => (n, []) := fun l => by
    simp [stackPieces, List.zipWith_self]
  have hQ : Q.Valid := by
    refine ⟨fun p hp => (straight _ p hp).1, fun p hp => (straight _ p hp).1,
      fun p hp => (straight _ p hp).1, fun p hp => (straight _ p hp).1, eq _, eq _,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    iterate 3
      rcases List.mem_append.1 hp with hp | hp <;> simp [(straight _ p hp).2.1, (straight _ p hp).2.2]
    simp only [Q, L, R, st] at hp
    rcases List.mem_append.1 hp with hp | hp <;> exact (straight _ p hp).2.2
  obtain ⟨el, er⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
    (h.getElem?_midBelow hst (Or.inr rfl)))
  have s₂ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midAbove hst (Or.inl rfl))
    (h.getElem?_midAbove hst (Or.inr rfl)))
  simp only [List.sum_append, List.sum_cons] at s₁ s₂
  have e₁ : (sideTops (Q.low (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1)))).sum =
      (M.midBelow m i x e).sum := by
    rw [s₁]
    simp [Q, L, R, PassRows.low, Function.comp_def, wordAfter]
  have e₂ : (sideBottoms (Q.high (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1)))).sum =
      (M.midAbove m i x e).sum := by
    rw [s₂]
    simp [Q, L, R, PassRows.high, Function.comp_def, el, er]
  have em : ∀ γ, Q.middle γ = (M.passRows m i a P₀ x e).middle γ := fun γ => by
    have : (sideTops L).sum = (sideTops (M.passRows m i a P₀ x e).lowLeft).sum := by
      simp only [passRows, sideTops, List.map_take]
      rw [show (M.passLower m i a x e _).map (fun p => wordAfter p.1 p.2) = _ from
        h.tops_passLower hst]
      simp [L, Function.comp_def, wordAfter]
    simp [PassRows.middle, Q, this]
  obtain ⟨⟨D, hD⟩, -⟩ := PassRows.exists_smoothings (k := k) hQ hp.planar hp.capsCups
  obtain ⟨⟨D', hD'⟩, -⟩ := PassRows.exists_smoothings (k := k) hQ hp.planar₁ hp.capsCups₁
  have ha := hp.apart_middle hQ hD hD'
  have key : ∀ {p p' : ℕ} {w w₁ : List PlanarPiece} {E E' : TemperleyLiebB.Diagram p p'}
      (hw : IsPlanarWord p p' w) (hw₁ : IsPlanarWord p p' w₁),
      HasSmoothing k p w E 0 → HasSmoothing k p w₁ E' 0 → IsApart δ E 0 E' 0 →
      ∃ U : towerArrow k p [((0 : ℤ), g, w)] hw.after ⟶ towerArrow k p [((0 : ℤ), g₁, w₁)]
          hw₁.after,
        U ≠ 0 ∧ ∀ U', U' ≠ 0 → EqUpToUnit k U' U := fun hw hw₁ h₁ h₂ h₃ =>
    have ht := isTopPair_planarObj (hp := hw) (hp' := hw₁) h₁ h₂ h₃ hg
    ⟨_, topClass_ne_zero 0 ht, fun _ hU' => eqUpToUnit_topClass 0 ht hU'⟩
  have gen : ∀ {p p' : ℕ} {w w₁ : List PlanarPiece},
      (sideTops (Q.low (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1)))).sum = p →
      (sideBottoms (Q.high (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1)))).sum = p' →
      Q.middle β = w → Q.middle β₁ = w₁ → ∀ (hw : IsPlanarWord p p' w)
      (hw₁ : IsPlanarWord p p' w₁),
      ∃ U : towerArrow k p [((0 : ℤ), g, w)] hw.after ⟶ towerArrow k p [((0 : ℤ), g₁, w₁)]
          hw₁.after,
        U ≠ 0 ∧ ∀ U', U' ≠ 0 → EqUpToUnit k U' U := by
    rintro p p' w w₁ rfl rfl rfl rfl hw hw₁
    exact key hw hw₁ hD hD' ha
  exact gen e₁ e₂ (em β) (em β₁) (h.planar_passMiddle hst hp.planar)
    (h.planar_passMiddle hst hp.planar₁)

/-- **A map of the middle stage lifts.** -/
theorem exists_passLift (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ) {g g₁ : ℤ}
    {β β₁ : List PlanarPiece} (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    (hβ₁ : IsPlanarWord h.siteWidth h.siteWidth' β₁)
    (U : h.middleArrow k hst g hβ ⟶ h.middleArrow k hst g₁ hβ₁) :
    ∃ F : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' g₁ hβ₁,
      IsLift (2 * (M.point i).1 + 1) U F := by
  have key : ∀ {p p' : ℕ} (hγ : towerAfter p [((0 : ℤ), g, (M.passRows m i a P₀ x e).middle β)] = p')
      (hγ₁ : towerAfter p [((0 : ℤ), g₁, (M.passRows m i a P₀ x e).middle β₁)] = p'),
      p = (sideTops (M.passLower m i a x e (M.point i).1)).sum →
      p' = (sideBottoms (M.passUpper m i a x e (M.point i).1)).sum →
      ∀ U : towerArrow k p _ hγ ⟶ towerArrow k p _ hγ₁,
      ∃ F : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' g₁ hβ₁,
        IsLift (2 * (M.point i).1 + 1) U F := by
    rintro p p' hγ hγ₁ rfl rfl U
    exact exists_middleLift ((h.isCutConfig hst).isMiddle rfl T.isPath
      (h.planar_passMiddle hst hβ).after) hγ hγ₁ U _ _
  exact key _ _ (congrArg List.sum (h.tops_passLower hst)).symm
    (congrArg List.sum (h.bottoms_passUpper hst)).symm U

/-- A family of maps between the towers of two states. -/
abbrev PassFamily (k : Type) [Field k] {x' : ℕ} {e' : Bool}
    (hst : IsPassState (M.path i).length x e) (hst' : IsPassState (M.path i).length x' e')
    (q q' : ℕ → ℤ) : Type :=
  ∀ (g : ℤ) (β : List PlanarPiece) (hβ : IsPlanarWord h.siteWidth h.siteWidth' β),
    h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ

variable {x' x'' : ℕ} {e' e'' : Bool} {hst : IsPassState (M.path i).length x e}
  {hst' : IsPassState (M.path i).length x' e'} {hst'' : IsPassState (M.path i).length x'' e''}
  {q q' : ℕ → ℤ}

/-- **The family commutes with the maps of the middle stages** up to units. -/
def IsNaturalPass (φ : h.PassFamily k hst hst' q q') : Prop :=
  ∀ {β β₁ : List PlanarPiece} {δ g g₁ : ℤ} (hp : IsApartPair k h.siteWidth h.siteWidth' β β₁ δ),
    g - g₁ = δ →
    ∀ {U : h.middleArrow k hst g hp.planar ⟶ h.middleArrow k hst g₁ hp.planar₁}
      {U' : h.middleArrow k hst' g hp.planar ⟶ h.middleArrow k hst' g₁ hp.planar₁}
      {F : h.passArrow k hst q q' g hp.planar ⟶ h.passArrow k hst q q' g₁ hp.planar₁}
      {F' : h.passArrow k hst' q q' g hp.planar ⟶ h.passArrow k hst' q q' g₁ hp.planar₁},
      U ≠ 0 → U' ≠ 0 → IsLift (2 * (M.point i).1 + 1) U F →
      IsLift (2 * (M.point i).1 + 1) U' F' →
      EqUpToUnit k (φ g β hp.planar ≫ F') (F ≫ φ g₁ β₁ hp.planar₁)

variable {h}

/-- **Natural families compose.** -/
theorem IsNaturalPass.comp {φ : h.PassFamily k hst hst' q q'} {ψ : h.PassFamily k hst' hst'' q q'}
    (hφ : h.IsNaturalPass φ) (hψ : h.IsNaturalPass ψ) :
    h.IsNaturalPass (fun g β hβ => φ g β hβ ≫ ψ g β hβ) := by
  intro β β₁ δ g g₁ hp hg U U'' F F'' hU hU'' hF hF''
  obtain ⟨U', hU', -⟩ := h.exists_middleClass hst' hp hg
  obtain ⟨F', hF'⟩ := h.exists_passLift hst' q q' hp.planar hp.planar₁ U'
  have e₁ := (hψ hp hg hU' hU'' hF' hF'').comp_left (φ g β hp.planar)
  have e₂ := (hφ hp hg hU hU' hF hF').comp_right (ψ g₁ β₁ hp.planar₁)
  simp only [Category.assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end TangleMarking.IsBandSite

end FoamCat

end
