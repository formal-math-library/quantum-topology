/-
Walls in different places of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic

/-!
# Walls in different places

Two walls are in different places if each of them lies on one side of the other, far from its
middle.

## Main definition

* `FurtherProofs.Orbifold.Wall.AreApart w w' δ δ'`: walls in different places.
-/

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N N' : SliceDatum J} {r δ δ' : ℝ}

/-- **Walls in different places.**  The wall `w'` lies on the side of `w` which the sign `δ` tells,
and `w` lies on the other side of `w'` than the one which the sign `δ'` tells. -/
structure Wall.AreApart (w : Wall F N r) (w' : Wall F N' r) (δ δ' : ℝ) : Prop where
  disjoint_core : Disjoint w.core w'.core
  place_le {x : M} : δ * w.place x ≤ r + 3 → δ' * w'.place x ≤ -(r + 4)
  le_place {x : M} : -(r + 3) ≤ δ' * w'.place x → r + 4 ≤ δ * w.place x
  place_le_of_mem_core {x : M} : x ∈ w.core → δ' * w'.place x ≤ -(r + 4)
  le_place_of_mem_core {x : M} : x ∈ w'.core → r + 4 ≤ δ * w.place x

theorem Wall.AreApart.symm {w : Wall F N r} {w' : Wall F N' r} (h : w.AreApart w' δ δ') :
    w'.AreApart w (-δ') (-δ) where
  disjoint_core := h.disjoint_core.symm
  place_le hx := by linarith [h.le_place (by linarith)]
  le_place hx := by linarith [h.place_le (by linarith)]
  place_le_of_mem_core hx := by linarith [h.le_place_of_mem_core hx]
  le_place_of_mem_core hx := by linarith [h.place_le_of_mem_core hx]

end FurtherProofs.Orbifold
