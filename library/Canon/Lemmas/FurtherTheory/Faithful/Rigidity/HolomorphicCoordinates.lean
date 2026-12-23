/-
The holomorphic functions that holomorphic coordinates give.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates

/-!
# Holomorphic functions from holomorphic coordinates

When the complex structures of the points of Teichmüller space have holomorphic coordinates, the
differentials of holomorphic functions separate the tangent vectors of the irreducible locus.

## Main result

* `FurtherTheory.Faithful.HasHolomorphicCoordinates.hasHolomorphicFunctionsAt`
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- Holomorphic coordinates separate the tangent vectors. -/
theorem HasHolomorphicCoordinates.hasHolomorphicFunctionsAt {g n : ℕ} {d : ZMod n}
    {Q : QuantumModuli g n d} (hQ : letI := Q.charted; HasHolomorphicCoordinates g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) :
    letI := Q.charted
    HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m := by
  let := Q.charted
  intro v hv
  obtain ⟨N, ζ, hζ, hbij, hζJ⟩ := hQ h hh (fun m => (Q.complexStructureData h hh m).1)
    (fun m => (Q.complexStructureData h hh m).2) m
  obtain ⟨a, ha⟩ := Function.ne_iff.1 fun h0 => hv (hbij.1 (h0.trans (map_zero _).symm))
  have hd : ∀ x, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ∞ ζ x → ∀ w,
      dComplex (𝓡 (moduliDim g n)) (fun y => ζ y a) x w =
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ x w a := fun x hx w =>
    congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ => L w)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a).hasMFDerivAt.comp x
        (hx.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)
  refine ⟨fun y => ζ y a, ?_, ?_⟩
  · filter_upwards [hζ, hζJ] with x hx hxJ
    refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a).contMDiff.contMDiffAt.comp
      x hx, fun w => ?_⟩
    rw [hd x hx, hd x hx]
    exact congrFun (hxJ w) a
  · rw [hd m hζ.self_of_nhds]
    exact ha

end FurtherTheory.Faithful

end
