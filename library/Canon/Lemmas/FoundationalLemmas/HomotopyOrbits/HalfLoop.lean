import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# A spectrum whose structure maps tell the direction of the suspension coordinate

Every level is the set of truth values with the indiscrete topology, based at falsity; the
structure map sends `(t, x)` to the truth of `x` together with `0 < t ≤ 1/2`.
-/

open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.HomotopyOrbits

/-- The truth values with the indiscrete topology. -/
def Truth : Type := Prop

/-- The indiscrete topology on the truth values. -/
instance : TopologicalSpace Truth := ⊤

/-- A truth value as a point of `Truth`. -/
def Truth.mk (p : Prop) : Truth := p

/-- The spectrum with all levels the truth values and `(t, x) ↦ x ∧ 0 < t ≤ 1/2`. -/
def halfLoop : SequentialSpectrum.{0} where
  space _ := Truth
  base _ := Truth.mk False
  structMap _ := ⟨fun p => Truth.mk (p.2 ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 / 2),
    continuous_def.2 fun s hs => by
      rcases (TopologicalSpace.isOpen_top_iff s).1 hs with rfl | rfl <;> simp⟩
  structMap_zero _ x := propext ⟨fun h => lt_irrefl (0 : ℝ) h.2.1, False.elim⟩
  structMap_one _ x :=
    propext ⟨fun h => absurd h.2.2 (show ¬((1 : ℝ) ≤ 1 / 2) by norm_num), False.elim⟩
  structMap_base _ t := propext ⟨fun h => h.1, False.elim⟩

end FoundationalLemmas.HomotopyOrbits
