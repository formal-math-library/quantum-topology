/-
A splitting of a window splits the towers around it.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Lift
import Canon.Lemmas.FoamCategories.Kirby.Windows.Splitting

/-!
# Split windows

Lifting respects composition and the linear structure, so the lifts of two births and two deaths
that split a window split the tower.

## Main results

* `FoamCat.IsLift.isSplitting`: a split window splits the tower.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n m c b pos : ℕ} {C C₀ Z : List TowerStage}
  {hC : towerAfter m C = c} {hC₀ : towerAfter m C₀ = c} {hZ : towerAfter m Z = c}
  {S S₀ W : List TowerStage} {hS : towerAfter n S = b} {hS₀ : towerAfter n S₀ = b}
  {hW : towerAfter n W = b}

/-- **A split window splits the tower.** -/
theorem IsLift.isSplitting {θ : k} {a : towerArrow k m C hC ⟶ towerArrow k m Z hZ}
    {d : towerArrow k m C₀ hC₀ ⟶ towerArrow k m Z hZ}
    {e : towerArrow k m Z hZ ⟶ towerArrow k m C hC}
    {u : towerArrow k m Z hZ ⟶ towerArrow k m C₀ hC₀}
    {A : towerArrow k n S hS ⟶ towerArrow k n W hW}
    {D : towerArrow k n S₀ hS₀ ⟶ towerArrow k n W hW}
    {E : towerArrow k n W hW ⟶ towerArrow k n S hS}
    {B : towerArrow k n W hW ⟶ towerArrow k n S₀ hS₀} (hA : IsLift pos a A) (hD : IsLift pos d D)
    (hE : IsLift pos e E) (hB : IsLift pos u B) (h : IsSplitting θ a d e u) :
    IsSplitting θ A D E B := by
  have one : ∀ {P : List TowerStage} {hP : towerAfter m P = c} {Q : List TowerStage}
      {hQ : towerAfter n Q = b} {R : List TowerStage} {hR : towerAfter m R = c}
      {U : List TowerStage} {hU : towerAfter n U = b}
      {g : towerArrow k m P hP ⟶ towerArrow k m R hR}
      {f : towerArrow k n Q hQ ⟶ towerArrow k n U hU}, IsLift pos g f →
      IsLift pos (𝟙 (towerArrow k m P hP)) (𝟙 (towerArrow k n Q hQ)) := fun hf => by
    obtain ⟨pre, post, hpre, hpost, eS, -, rfl, -⟩ := hf
    exact IsLift.id_lift eS hpre hpost
  refine ⟨h.ne_zero, ?_, ?_, ?_, ?_⟩
  · exact (hA.comp hE).eq (h.birth_dot.symm ▸ (one hA).smul θ)
  · exact (hD.comp hB).eq (h.dot_death.symm ▸ (one hD).smul θ)
  · have h₀ := (hA.comp hB).smul (0 : k)
    rw [zero_smul, zero_smul] at h₀
    exact (hA.comp hB).eq (h.birth_death.symm ▸ h₀)
  · exact ((one hE).smul θ).eq (h.split.symm ▸ (hE.comp hA).add (hB.comp hD))

end FoamCat

end
