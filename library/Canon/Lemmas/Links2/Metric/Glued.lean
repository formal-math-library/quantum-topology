/-
First properties of chains and of the distance of a glued space.
-/
import Canon.Published2.Metric.Glued

/-!
# Chains and the distance of a glued space
-/

open scoped ENNReal

namespace Published2.Metric

variable {ι Z : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)] {φ : ∀ i, X i → Z}
  {L L' : ℝ≥0∞} {z w u : Z}

/-- Two chains can be put together. -/
theorem IsChain.trans (h : IsChain φ L z w) (h' : IsChain φ L' w u) : IsChain φ (L + L') z u := by
  induction h with
  | nil z => rwa [zero_add]
  | cons i x y _ ih => exact add_assoc (edist x y) _ _ ▸ .cons i x y (ih h')

/-- Two points of a piece are joined by a chain of one step. -/
theorem IsChain.single (i : ι) (x y : X i) : IsChain φ (edist x y) (φ i x) (φ i y) :=
  add_zero (edist x y) ▸ .cons i x y (.nil _)

/-- A chain can be run through backwards. -/
theorem IsChain.symm (h : IsChain φ L z w) : IsChain φ L w z := by
  induction h with
  | nil z => exact .nil z
  | cons i x y _ ih => exact add_comm (edist x y) _ ▸ ih.trans (edist_comm y x ▸ .single i y x)

/-- The distance of the glued space is at most the length of every chain. -/
theorem IsChain.gluedEDist_le (h : IsChain φ L z w) : gluedEDist φ z w ≤ L :=
  iInf₂_le L h

/-- The maps of the pieces into the glued space do not increase distances. -/
theorem gluedEDist_map_le (i : ι) (x y : X i) : gluedEDist φ (φ i x) (φ i y) ≤ edist x y :=
  (IsChain.single i x y).gluedEDist_le

theorem gluedEDist_self (z : Z) : gluedEDist φ z z = 0 :=
  le_antisymm (IsChain.nil z).gluedEDist_le bot_le

theorem gluedEDist_comm (z w : Z) : gluedEDist φ z w = gluedEDist φ w z :=
  le_antisymm (le_iInf₂ fun _ h => h.symm.gluedEDist_le) (le_iInf₂ fun _ h => h.symm.gluedEDist_le)

theorem gluedEDist_triangle (z w u : Z) :
    gluedEDist φ z u ≤ gluedEDist φ z w + gluedEDist φ w u := by
  simp only [gluedEDist, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun _ h' => le_iInf₂ fun _ h => (h.trans h').gluedEDist_le

end Published2.Metric
