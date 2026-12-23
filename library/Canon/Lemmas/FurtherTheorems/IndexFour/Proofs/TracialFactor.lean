import Canon.Lemmas.FurtherTheorems.IndexFour.TracialFactor
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# The trace of a factor of type II₁

## Main results

* `FurtherTheorems.IndexFour.exists_isTracialFactor`: a factor of type II₁ has a trace that all its
  automorphisms preserve.
-/

open Subfactor.JonesAmplification

namespace FurtherTheorems.IndexFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : VonNeumannAlgebra H}

/-- A factor has trivial centre. -/
theorem hasTrivialCentre_of_isFactorB (hP : P.IsFactorB) : HasTrivialCentre P.toStarSubalgebra :=
  fun a ha => by
    obtain ⟨c, hc⟩ := hP a a.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun x hx =>
      congrArg Subtype.val (ha ⟨x, hx⟩).symm)
    exact ⟨c, Subtype.ext hc⟩

/-- The trace of a factor of type II₁. -/
theorem exists_isTracialFactor (hP : P.IsIIOneFactor) :
    ∃ φ : P.toStarSubalgebra →ₗ[ℂ] ℂ, IsTracialFactor φ := by
  obtain ⟨τ, hτ⟩ := hP.2.2
  exact ⟨traceFunctional hτ, hasTrivialCentre_of_isFactorB hP.1, traceFunctional_one hτ,
    traceFunctional_mul_comm hτ, exists_pos_traceFunctional hτ,
    fun θ a => hτ.apply_starAlgEquiv hP.1 hτ θ a⟩

end FurtherTheorems.IndexFour
