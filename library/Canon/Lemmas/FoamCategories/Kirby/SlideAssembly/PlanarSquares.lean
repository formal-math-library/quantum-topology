/-
Maps between windows of planar stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.JunctionWindows
import Canon.Lemmas.FoamCategories.Kirby.PlanarLoops
import Canon.Lemmas.FoamCategories.Kirby.SpannedRegions

/-!
# Squares in windows of planar stages

Between windows of planar stages whose words have `l` and `l'` circles the classes of maps in a
degree `δ` are multiples of one as soon as `l + l' ≤ δ + 1`, whatever the stages are.  So squares
there commute up to a scalar, and up to a unit where both sides are not zero.

## Main results

* `FoamCat.exists_spanned_planarStages`: the classes.
* `FoamCat.exists_eq_smul_planarStages`, `FoamCat.eqUpToUnit_planarStages`: two maps.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n c : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = c}
  {hS' : towerAfter n S' = c} {δ : ℤ} {l l' : ℕ}

/-- **The classes between windows of planar stages** in a degree that leaves no room for a dot. -/
theorem exists_spanned_planarStages (hc : wordCrossings (stagesWord S) = 0)
    (hc' : wordCrossings (stagesWord S') = 0) (h : HasLoops k n (stagesWord S) l)
    (h' : HasLoops k n (stagesWord S') l') (eh : stagesHShift S = stagesHShift S')
    (eq : stagesQShift S - stagesQShift S' = δ) (hl : (l : ℤ) + l' ≤ δ + 1) :
    ∃ D : towerArrow k n S hS ⟶ towerArrow k n S' hS', ∀ f, ∃ a : k, f = a • D :=
  hasSpannedHom_stages (isSpannedPair_of_loops h h' (.refl _ _) (.refl _ _) hl) hS hS'
    (by rw [hc, hc', eh]) (by rw [eh]; omega)

/-- A map is a multiple of one that is not zero. -/
theorem exists_eq_smul_planarStages (hc : wordCrossings (stagesWord S) = 0)
    (hc' : wordCrossings (stagesWord S') = 0) (h : HasLoops k n (stagesWord S) l)
    (h' : HasLoops k n (stagesWord S') l') (eh : stagesHShift S = stagesHShift S')
    (eq : stagesQShift S - stagesQShift S' = δ) (hl : (l : ℤ) + l' ≤ δ + 1)
    {g : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hg : g ≠ 0)
    (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : ∃ a : k, f = a • g := by
  obtain ⟨D, hD⟩ := exists_spanned_planarStages (hS := hS) (hS' := hS') hc hc' h h' eh eq hl
  obtain ⟨x, rfl⟩ := hD f
  obtain ⟨y, rfl⟩ := hD g
  have hy : y ≠ 0 := fun e => hg (by rw [e, zero_smul])
  exact ⟨x / y, by rw [smul_smul, div_mul_cancel₀ x hy]⟩

/-- **Two maps that are not zero differ by a unit.** -/
theorem eqUpToUnit_planarStages (hc : wordCrossings (stagesWord S) = 0)
    (hc' : wordCrossings (stagesWord S') = 0) (h : HasLoops k n (stagesWord S) l)
    (h' : HasLoops k n (stagesWord S') l') (eh : stagesHShift S = stagesHShift S')
    (eq : stagesQShift S - stagesQShift S' = δ) (hl : (l : ℤ) + l' ≤ δ + 1)
    {f g : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : f ≠ 0) (hg : g ≠ 0) :
    EqUpToUnit k f g := by
  obtain ⟨a, rfl⟩ := exists_eq_smul_planarStages hc hc' h h' eh eq hl hg f
  exact ⟨Units.mk0 a fun e => hf (by rw [e, zero_smul]), rfl⟩

end FoamCat

end
