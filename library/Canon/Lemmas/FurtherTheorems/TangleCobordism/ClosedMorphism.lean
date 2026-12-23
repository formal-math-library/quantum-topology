import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMatching
import Canon.Lemmas.FurtherTheorems.TangleCobordism.InsideMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Morphism

/-!
# Morphisms of marked tangle diagrams and of their closures

The maps assigned to a change of the picture of a tangle are morphisms over the end points, and a
morphism over the end points, tensored with the identity outside, is a morphism of the closures.

## Main results

* `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.isChainMap`: the closure of a morphism.
* `FurtherTheorems.TangleCobordism.isMorphism_of_isAssignedMap`: assigned maps are morphisms.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}
  {D₀ D D' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking Y} {c : ClosureDatum D₀ D m}
  {c' : ClosureDatum D₀ D' m'} {p : ZMod 2} {q : ℤ} {f : D.Chain n →ₗ[ℚ] D'.Chain n}

/-- The extension of a morphism by the identity outside is a morphism of the closures. -/
theorem ClosureDatum.Extends.isChainMap {F : m.Chain n →ₗ[ℚ] m'.Chain n} (hF : c.Extends c' f F)
    (hf : IsMorphism p q f) : m.IsChainMap n m' p 0 q F := by
  obtain ⟨h₁, h₂, h₃, k, h₄, h₅, h₆⟩ := hf
  obtain ⟨K, hK⟩ := c.exists_extends c' k h₄
  have hg := map_gradingChain h₂
  have hk := map_gradingChain h₅
  exact ⟨K, hF.hasTridegree h₂, hK.hasTridegree h₅, hF.factorDifferential_of_forall hg h₃,
    hF.edgeDifferential_of_forall (i := 0) hg hK (mod_cast hk) (by simpa using h₆)⟩

/-- A morphism inside a disc is a morphism over the end points. -/
theorem isMorphism_of_isInsideMap {R : D.Mark → D'.Mark → Prop} (hR : IsMarkMatching R)
    (hf : TangleMovie.IsInsideMap R n p q f) :
    IsMorphism (p + D.code.numCrossings + D'.code.numCrossings) q f := by
  obtain ⟨h₁, h₂, h₃, K, h₄, h₅, h₆⟩ := hf
  exact ⟨fun i => h₁.1 _ _ (hR.boundary i), h₂, h₃, K, fun i => h₄.1 _ _ (hR.boundary i), h₅, h₆⟩

/-- The maps assigned to a change of the picture are morphisms. -/
theorem isMorphism_of_isAssignedMap {R : D.Mark → D'.Mark → Prop} (hR : IsMarkMatching R)
    {k : Knot.MoveKind} (hf : TangleMovie.IsAssignedMap R n (some k) f) :
    IsMorphism ((stepEulerCharacteristic k : ZMod 2) + D.code.numCrossings + D'.code.numCrossings)
      ((1 - (n : ℤ)) * stepEulerCharacteristic k) f := by
  refine isMorphism_of_isInsideMap hR ?_
  have d : (1 - (n : ℤ)) * -1 = n - 1 := by ring
  cases k
  all_goals simp only [stepEulerCharacteristic, mul_zero, mul_one, d]
  exacts [hf.1, hf.1, hf.1, hf.1, hf.1]

end FurtherTheorems.TangleCobordism
