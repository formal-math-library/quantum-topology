import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two ways to look at space

The proofs look at ribbon graphs from the side of large third coordinate, the second coordinate
being the height.  In the official version the first coordinate points to the viewer and the third
is the height.

## Main definitions

* `Published2.Links.RibbonLayers.place`: the change of coordinates.
-/

noncomputable section

namespace Published2.Links.RibbonLayers

/-- The change of coordinates: the proofs look at space from the side of large third coordinate, the
second coordinate being the height; officially these are the first and the third coordinate. -/
def place : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 2, z 0, z 1)
      invFun := fun p => !₂[p.2.1, p.2.2, p.1]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }

/-- The change of coordinates, written out. -/
theorem place_apply (z : EuclideanSpace ℝ (Fin 3)) : place z = (z 2, z 0, z 1) :=
  rfl

/-- Both versions say in the same way whether a ribbon runs upwards. -/
theorem cond_iff_outward_mul_pos (ε : Bool) (x : ℝ) :
    (bif ε then 0 < x else x < 0) ↔ 0 < RibbonGraphB.outward ε * x := by
  cases ε <;> simp [RibbonGraphB.outward]

/-- Strands in one system of coordinates are strands in the other one. -/
theorem exists_place_iff {ι : Type*} {P : (ι → ℝ → ℝ × ℝ × ℝ) → Prop} :
    (∃ γ, P γ) ↔ ∃ γ : ι → ℝ → EuclideanSpace ℝ (Fin 3), P fun i h => place (γ i h) :=
  ⟨fun ⟨γ, h⟩ => ⟨fun i h => place.symm (γ i h), by simpa using h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

end Published2.Links.RibbonLayers
