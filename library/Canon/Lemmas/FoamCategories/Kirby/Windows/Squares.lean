/-
Squares of changes at two windows commute up to units.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleRetraction
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Squares of changes at two windows

A tower is changed at two windows in either order.  In one window the composites agree up to a
unit if its classes of maps are free; windows one above the other commute; windows that share a
junction commute if the changes are carried from the two halves of the junction.

## Main results

* `FoamCat.IsLift.eqUpToUnit_same`: changes in one window.
* `FoamCat.IsLift.eqUpToUnit_far`: windows one above the other.
* `FoamCat.IsLift.exists_exchange`: the commuting square of maps of the halves.
* `FoamCat.lowerConj_bijective`, `FoamCat.upperConj_bijective`: halves of straight strands.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

/-- A map different from zero followed by an isomorphism. -/
theorem comp_isIso_ne_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {X Y Z : C}
    {g : X ⟶ Y} (hg : g ≠ 0) (i : Y ⟶ Z) [IsIso i] : g ≫ i ≠ 0 := fun h =>
  hg ((cancel_mono i).1 (h.trans Limits.zero_comp.symm))

/-- An isomorphism followed by a map different from zero. -/
theorem isIso_comp_ne_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {X Y Z : C}
    (i : X ⟶ Y) [IsIso i] {g : Y ⟶ Z} (hg : g ≠ 0) : i ≫ g ≠ 0 := fun h =>
  hg ((cancel_epi i).1 (h.trans Limits.comp_zero.symm))

variable {k : Type} [CommRing k] {n m c b pos : ℕ}

/-- Where one map of a window has a lift, every map has one. -/
theorem IsLift.exists_lift {B B' S S' : List TowerStage} {hB : towerAfter m B = c}
    {hB' : towerAfter m B' = c} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsLift pos g f)
    (g₂ : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    ∃ f₂ : towerArrow k n S hS ⟶ towerArrow k n S' hS', IsLift pos g₂ f₂ := by
  obtain ⟨pre, post, hpre, hpost, eS, eS', rfl, -⟩ := h
  exact exists_isLift g₂ eS eS' hpre hpost

variable {S S₁ S₂ S' : List TowerStage} {hS : towerAfter n S = b} {hS₁ : towerAfter n S₁ = b}
  {hS₂ : towerAfter n S₂ = b} {hS' : towerAfter n S' = b}
  {f₁ : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁}
  {f₂ : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS'}
  {e₂ : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
  {e₁ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S' hS'}

/-- **Two changes one above the other** commute up to a unit. -/
theorem IsLift.eqUpToUnit_far {pos' m' c' : ℕ} {B B' D D' : List TowerStage}
    {hB : towerAfter m B = c} {hB' : towerAfter m B' = c} {hD : towerAfter m' D = c'}
    {hD' : towerAfter m' D' = c'} {g₁ g₂ : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {u₁ u₂ : towerArrow k m' D hD ⟶ towerArrow k m' D' hD'} (hg : EqUpToUnit k g₁ g₂)
    (hu : EqUpToUnit k u₁ u₂) (h₁ : IsLift pos g₁ f₁) (h₂ : IsLift pos' u₂ f₂)
    (k₂ : IsLift pos' u₁ e₂) (k₁ : IsLift pos g₂ e₁) (hlen : B.length = B'.length)
    (hpos : pos + B.length ≤ pos') : EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) := by
  obtain ⟨F, hF⟩ := h₂.exists_lift u₁
  obtain ⟨E, hE⟩ := k₁.exists_lift g₁
  exact (((h₂.eqUpToUnit hF hu.symm).comp_left f₁).trans
    (.of_eq (h₁.comm hF k₂ hE hlen hpos))).trans ((hE.eqUpToUnit k₁ hg).comp_left e₂)

/-- **Changes of the stages below a junction and its lower half**, if the upper half is straight
strands, are all carried. -/
theorem lowerConj_bijective {p e : ℕ} {P P' Z Z' X X' Y : List TowerStage} {m' : ℕ}
    {hP : towerAfter n P = m} {hP' : towerAfter n P' = m'} {hX : towerAfter m X = p}
    {hX' : towerAfter m' X' = p} {hY : towerAfter p Y = e} {hZ : towerAfter m Z = e}
    {hZ' : towerAfter m' Z' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    (hb : ∀ A A' : (⟨n⟩ : TangleBicat k) ⟶ ⟨p⟩,
      Function.Bijective fun η : A ⟶ A' => η ▷ towerArrow k p Y hY) :
    Function.Bijective (lowerConj hP hP' ζ ζ') := by
  refine ⟨fun g g' h => (hb _ _).1 (by simpa [lowerConj] using h), fun G => ?_⟩
  obtain ⟨g, hg⟩ := (hb _ _).2 ((junctionBelow hP hX hY hZ ζ).inv ≫ G ≫
    (junctionBelow hP' hX' hY hZ' ζ').hom)
  exact ⟨g, by simp only [lowerConj, show g ▷ towerArrow k p Y hY = _ from hg]; simp⟩

/-- **Changes of the upper half of a junction and the stages above**, if the lower half is straight
strands, are all carried. -/
theorem upperConj_bijective {p e c' : ℕ} {Z Z' X Y Y' U U' : List TowerStage}
    {hX : towerAfter m X = p} {hY : towerAfter p Y = c} {hY' : towerAfter p Y' = c'}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'} {hU : towerAfter c U = e}
    {hU' : towerAfter c' U' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    (hb : ∀ A A' : (⟨p⟩ : TangleBicat k) ⟶ ⟨e⟩,
      Function.Bijective fun η : A ⟶ A' => towerArrow k m X hX ◁ η) :
    Function.Bijective (upperConj hU hU' ζ ζ') := by
  refine ⟨fun g g' h => (hb _ _).1 (by simpa [upperConj] using h), fun G => ?_⟩
  obtain ⟨g, hg⟩ := (hb _ _).2 ((junctionAbove hX hY hZ hU ζ).inv ≫ G ≫
    (junctionAbove hX hY' hZ' hU' ζ').hom)
  exact ⟨g, by simp only [upperConj, show towerArrow k m X hX ◁ g = _ from hg]; simp⟩

/-- Carrying the identity below. -/
theorem lowerConj_id {p e : ℕ} {P Z X Y : List TowerStage} {hP : towerAfter n P = m}
    {hX : towerAfter m X = p} {hY : towerAfter p Y = e} {hZ : towerAfter m Z = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    lowerConj hP hP ζ ζ (𝟙 _) = 𝟙 _ := by
  simp [lowerConj]

/-- Carrying the identity above. -/
theorem upperConj_id {p e : ℕ} {Z X Y U : List TowerStage} {hX : towerAfter m X = p}
    {hY : towerAfter p Y = c} {hZ : towerAfter m Z = c} {hU : towerAfter c U = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY) :
    upperConj hU hU ζ ζ (𝟙 _) = 𝟙 _ := by
  simp [upperConj]

/-- Carrying keeps retractions below. -/
theorem lowerConj_retraction {p e m' : ℕ} {P P' Z Z' X X' Y : List TowerStage}
    {hP : towerAfter n P = m} {hP' : towerAfter n P' = m'} {hX : towerAfter m X = p}
    {hX' : towerAfter m' X' = p} {hY : towerAfter p Y = e} {hZ : towerAfter m Z = e}
    {hZ' : towerAfter m' Z' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m' Z' hZ' ≅ towerArrow k m' X' hX' ≫ towerArrow k p Y hY)
    {g : towerArrow k n (P ++ X) (towerAfter_window hP hX) ⟶
      towerArrow k n (P' ++ X') (towerAfter_window hP' hX')}
    {r : towerArrow k n (P' ++ X') (towerAfter_window hP' hX') ⟶
      towerArrow k n (P ++ X) (towerAfter_window hP hX)} (h : g ≫ r = 𝟙 _) :
    lowerConj hP hP' ζ ζ' g ≫ lowerConj hP' hP ζ' ζ r = 𝟙 _ := by
  rw [lowerConj_comp, h, lowerConj_id]

/-- Carrying keeps retractions above. -/
theorem upperConj_retraction {p e c' : ℕ} {Z Z' X Y Y' U U' : List TowerStage}
    {hX : towerAfter m X = p} {hY : towerAfter p Y = c} {hY' : towerAfter p Y' = c'}
    {hZ : towerAfter m Z = c} {hZ' : towerAfter m Z' = c'} {hU : towerAfter c U = e}
    {hU' : towerAfter c' U' = e}
    (ζ : towerArrow k m Z hZ ≅ towerArrow k m X hX ≫ towerArrow k p Y hY)
    (ζ' : towerArrow k m Z' hZ' ≅ towerArrow k m X hX ≫ towerArrow k p Y' hY')
    {g : towerArrow k p (Y ++ U) (towerAfter_window hY hU) ⟶
      towerArrow k p (Y' ++ U') (towerAfter_window hY' hU')}
    {r : towerArrow k p (Y' ++ U') (towerAfter_window hY' hU') ⟶
      towerArrow k p (Y ++ U) (towerAfter_window hY hU)} (h : g ≫ r = 𝟙 _) :
    upperConj hU hU' ζ ζ' g ≫ upperConj hU' hU ζ' ζ r = 𝟙 _ := by
  rw [upperConj_comp, h, upperConj_id]

section Free

variable {k : Type} [Field k] {n b pos : ℕ}
  {S S₁ S₂ S' : List TowerStage} {hS : towerAfter n S = b} {hS₁ : towerAfter n S₁ = b}
  {hS₂ : towerAfter n S₂ = b} {hS' : towerAfter n S' = b}
  {f₁ : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁}
  {f₂ : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS'}
  {e₂ : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
  {e₁ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S' hS'}

/-- **Two changes in one window** commute up to a unit if the classes from the first block to the
last are free and neither composite vanishes. -/
theorem IsLift.eqUpToUnit_same {m c : ℕ} {B B₁ B₂ B' : List TowerStage}
    {hB : towerAfter m B = c} {hB₁ : towerAfter m B₁ = c} {hB₂ : towerAfter m B₂ = c}
    {hB' : towerAfter m B' = c} {g₁ : towerArrow k m B hB ⟶ towerArrow k m B₁ hB₁}
    {g₂ : towerArrow k m B₁ hB₁ ⟶ towerArrow k m B' hB'}
    {u₂ : towerArrow k m B hB ⟶ towerArrow k m B₂ hB₂}
    {u₁ : towerArrow k m B₂ hB₂ ⟶ towerArrow k m B' hB'}
    (hfree : HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B' hB'))
    (hg : g₁ ≫ g₂ ≠ 0) (hu : u₂ ≫ u₁ ≠ 0) (h₁ : IsLift pos g₁ f₁) (h₂ : IsLift pos g₂ f₂)
    (k₂ : IsLift pos u₂ e₂) (k₁ : IsLift pos u₁ e₁) :
    EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) :=
  (h₁.comp h₂).eqUpToUnit (k₂.comp k₁) (hfree.eqUpToUnit hg hu)

end Free

section Carried

variable {n₀ p e m₀ m₁ c₀ c₁ : ℕ} {P₀ P₁ X₀ X₁ Y₀ Y₁ U₀ U₁ Z₀₀ Z₀₁ Z₁₀ Z₁₁ : List TowerStage}
  {hP₀ : towerAfter n₀ P₀ = m₀} {hP₁ : towerAfter n₀ P₁ = m₁} {hX₀ : towerAfter m₀ X₀ = p}
  {hX₁ : towerAfter m₁ X₁ = p} {hY₀ : towerAfter p Y₀ = c₀} {hY₁ : towerAfter p Y₁ = c₁}
  {hU₀ : towerAfter c₀ U₀ = e} {hU₁ : towerAfter c₁ U₁ = e}
  {h₀₀ : towerAfter m₀ Z₀₀ = c₀} {h₀₁ : towerAfter m₀ Z₀₁ = c₁}
  {h₁₀ : towerAfter m₁ Z₁₀ = c₀} {h₁₁ : towerAfter m₁ Z₁₁ = c₁}
  {G₀ : towerArrow k n₀ (P₀ ++ Z₀₀) (towerAfter_window hP₀ h₀₀) ⟶
    towerArrow k n₀ (P₁ ++ Z₁₀) (towerAfter_window hP₁ h₁₀)}
  {G₁ : towerArrow k n₀ (P₀ ++ Z₀₁) (towerAfter_window hP₀ h₀₁) ⟶
    towerArrow k n₀ (P₁ ++ Z₁₁) (towerAfter_window hP₁ h₁₁)}
  {H₀ : towerArrow k m₀ (Z₀₀ ++ U₀) (towerAfter_window h₀₀ hU₀) ⟶
    towerArrow k m₀ (Z₀₁ ++ U₁) (towerAfter_window h₀₁ hU₁)}
  {H₁ : towerArrow k m₁ (Z₁₀ ++ U₀) (towerAfter_window h₁₀ hU₀) ⟶
    towerArrow k m₁ (Z₁₁ ++ U₁) (towerAfter_window h₁₁ hU₁)}

/-- **Maps of the two halves of a shared junction make a commuting square**, wherever the two
windows lie in towers. -/
theorem IsLift.exists_exchange
    (ζ₀₀ : towerArrow k m₀ Z₀₀ h₀₀ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₀ hY₀)
    (ζ₀₁ : towerArrow k m₀ Z₀₁ h₀₁ ≅ towerArrow k m₀ X₀ hX₀ ≫ towerArrow k p Y₁ hY₁)
    (ζ₁₀ : towerArrow k m₁ Z₁₀ h₁₀ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₀ hY₀)
    (ζ₁₁ : towerArrow k m₁ Z₁₁ h₁₁ ≅ towerArrow k m₁ X₁ hX₁ ≫ towerArrow k p Y₁ hY₁)
    (g : towerArrow k n₀ (P₀ ++ X₀) (towerAfter_window hP₀ hX₀) ⟶
      towerArrow k n₀ (P₁ ++ X₁) (towerAfter_window hP₁ hX₁))
    (g' : towerArrow k p (Y₀ ++ U₀) (towerAfter_window hY₀ hU₀) ⟶
      towerArrow k p (Y₁ ++ U₁) (towerAfter_window hY₁ hU₁))
    (l₁ : IsLift pos G₀ f₁) (h₂ : IsLift (pos + P₁.length) H₁ f₂)
    (l₂ : IsLift (pos + P₀.length) H₀ e₂) (k₁ : IsLift pos G₁ e₁) :
    ∃ (F : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁)
      (F₂ : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS')
      (E : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂)
      (E₁ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S' hS'),
      IsLift pos (lowerConj hP₀ hP₁ ζ₀₀ ζ₁₀ g) F ∧
        IsLift (pos + P₁.length) (upperConj hU₀ hU₁ ζ₁₀ ζ₁₁ g') F₂ ∧
        IsLift (pos + P₀.length) (upperConj hU₀ hU₁ ζ₀₀ ζ₀₁ g') E ∧
        IsLift pos (lowerConj hP₀ hP₁ ζ₀₁ ζ₁₁ g) E₁ ∧ F ≫ F₂ = E ≫ E₁ := by
  obtain ⟨F, hF⟩ := l₁.exists_lift (lowerConj hP₀ hP₁ ζ₀₀ ζ₁₀ g)
  obtain ⟨F₂, hF₂⟩ := h₂.exists_lift (upperConj hU₀ hU₁ ζ₁₀ ζ₁₁ g')
  obtain ⟨E, hE⟩ := l₂.exists_lift (upperConj hU₀ hU₁ ζ₀₀ ζ₀₁ g')
  obtain ⟨E₁, hE₁⟩ := k₁.exists_lift (lowerConj hP₀ hP₁ ζ₀₁ ζ₁₁ g)
  exact ⟨F, F₂, E, E₁, hF, hF₂, hE, hE₁, IsLift.exchange ζ₀₀ ζ₀₁ ζ₁₀ ζ₁₁ hF hF₂ hE hE₁⟩

end Carried


end FoamCat

end
