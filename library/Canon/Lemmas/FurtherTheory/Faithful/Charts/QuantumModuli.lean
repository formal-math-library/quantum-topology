/-
Every prequantised moduli space carries the complex structures and holomorphic line bundles of
quantisation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame

/-!
# The complex structures and holomorphic line bundles of a prequantised moduli space

The complex structures of the points of Teichmüller space have holomorphic coordinates, so the line
bundle of a prequantised moduli space has holomorphic frames: the space is part of a
`QuantumRep.SUn.QuantumModuli`.

## Main results

* `FurtherTheory.Faithful.HasHolomorphicCoordinates`
* `FurtherTheory.Faithful.exists_quantumModuli`
-/

open Filter Function FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The complex structures of the points of Teichmüller space have **holomorphic coordinates** near
every point of the irreducible locus. -/
def HasHolomorphicCoordinates (g n : ℕ) (d : ZMod n)
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] : Prop :=
  ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (J : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n))),
    (∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) → ∀ m₀ : irreducibleModuli g n d,
      ∃ (N : ℕ) (ζ : irreducibleModuli g n d → Fin N → ℂ),
        (∀ᶠ m in 𝓝 m₀, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ∞ ζ m) ∧
        Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ m₀) ∧
        ∀ᶠ m in 𝓝 m₀, ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ m (J m v) =
          Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ m v

/-- **Every prequantised moduli space is a quantised one**: its line bundle is holomorphic for the
complex structure of every point of Teichmüller space. -/
theorem exists_quantumModuli {g n : ℕ} {d : ZMod n} (P : PrequantumModuli g n d) :
    ∃ Q : QuantumModuli g n d, Q.toPrequantumModuli = P := by
  refine ⟨{ toPrequantumModuli := P, exists_holomorphic_frame := fun h hh p => ?_ }, rfl⟩
  obtain ⟨J, -, hJ, -, hζ⟩ := moduliComplexStructure P.two_le_genus h hh
  have key : letI := P.charted
      ∃ (r : ℕ) (ζ : irreducibleModuli g n d → Fin r → ℂ),
        Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ ⟨P.proj p.1, p.2⟩) ∧
          ∀ᶠ m in 𝓝 ⟨P.proj p.1, p.2⟩, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ∞ ζ m ∧
            ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m (J m v) =
              Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) ζ m v := by
    rw [P.charted_eq]
    exact hζ _
  let := P.charted
  have := P.isManifold
  obtain ⟨r, ζ, hbij, hζ⟩ := key
  exact hasHolomorphicFrameAt P p (hζ.mono fun m hm => hm.1) hbij (hζ.mono fun m hm => hm.2)
    (.of_forall fun m v w => ((P.symplecticForm_apply m _ _).trans (congrArg _ (hJ m v w))).trans
      (P.symplecticForm_apply m v w).symm)

end FurtherTheory.Faithful
