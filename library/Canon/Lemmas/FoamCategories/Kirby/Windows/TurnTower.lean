/-
The towers of two turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Towers of turns

Two turns on a cable of colours give a tower, with the shift of each component at its mark; it
ends on the top ends of the tangle.

## Main definitions

* `FoamCat.TangleMarking.turnTower`: the tower.
* `FoamCat.TangleMarking.turnObj`: its complex of the tangle.

## Main results

* `FoamCat.IsConfig.towerAfter_stateTower`: towers of configurations end on the top ends.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- **The tower of a configuration** ends on the top ends. -/
theorem IsConfig.towerAfter_stateTower {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} (h : IsConfig u ls base ν W)
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1) (q : ℕ → ℤ) :
    towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = v.length := by
  have hst := h.isState
  rw [stateTower, List.range_succ, List.flatMap_append, towerAfter_append,
    towerAfter_stateLevels hst hbase le_rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stateLevel,
    List.getElem?_eq_none (le_refl ls.length), Option.elim_none, towerAfter, stateStage]
  rw [(fits_sideWord (hst.fits _ le_rfl)).2, hst.tops_eq _ le_rfl]
  simp [aboveMultiplicities, (levelWord_eq hp).2, Function.comp_def, hbase]

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T)

/-- The tower of two turns on the cable of the multiplicities `m`, with the shift `-τ c` at the
mark of the component `c`. -/
def turnTower (α β : Turn r) (m : Fin r → ℕ) (τ : Fin r → ℤ) : List TowerStage :=
  stateTower T.layers (cableBase m) (M.turnMultiplicity m α β)
    (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β))
    (M.levelShift fun c => -τ c)

variable {α β : Turn r} {m : Fin r → ℕ}

/-- The towers of turns end on the top ends. -/
theorem towerAfter_turnTower (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β) (τ : Fin r → ℤ) :
    towerAfter u.length (M.turnTower α β m τ) = v.length :=
  (M.isConfig_turns hα hβ).towerAfter_stateTower T.isPath rfl _

/-- The complex of two turns on a cable. -/
abbrev turnObj (k : Type) [CommRing k] (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (τ : Fin r → ℤ) : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (M.turnTower α β m τ) (M.towerAfter_turnTower hα hβ τ)

end TangleMarking

end FoamCat

end
