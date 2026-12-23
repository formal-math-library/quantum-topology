/-
Holomorphic coordinates of the moduli space for a smooth family of points of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Families
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicChart

/-!
# Holomorphic coordinates in families

Functions on the moduli space that are holomorphic for a smooth family of complex structures, and
whose derivatives separate the tangent vectors at a point, become coordinates after a linear map.

## Main results

* `FurtherTheory.Faithful.hasHolomorphicFamilies`: for an atlas of the moduli space.
* `FurtherTheory.Faithful.hasHolomorphicFamilies_charted`: for a prequantised moduli space.
-/

open Function FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- **Holomorphic coordinates in families**: the complex structures of a smooth family of points of
Teichmüller space have holomorphic coordinates that are smooth in the parameter and the point
together. -/
theorem hasHolomorphicFamilies {g n : ℕ} {d : ZMod n}
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 2 ≤ g) : HasHolomorphicFamilies g n d := by
  intro r c hc hcs J hJ t₀ m₀
  obtain ⟨N, ζ, hζ, h0⟩ := exists_holomorphicFamily hA hg (.of_forall hc)
    (.of_forall fun q x i j => (hcs x i j).contDiffAt) (q₀ := t₀) m₀
  obtain ⟨k, L, hL⟩ := exists_bijective_comp
    (D := (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (t₀, m)) m₀).toLinearMap)
    ((injective_iff_map_eq_zero _).2 h0) (hζ.self_of_nhds.2 (hc t₀) (J t₀ m₀) (hJ t₀ m₀))
  let L' : (Fin N → ℂ) →L[ℝ] Fin k → ℂ := L.toContinuousLinearMap.restrictScalars ℝ
  have h1 : ∀ x : EuclideanSpace ℝ (Fin r) × irreducibleModuli g n d,
      ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin r)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin N → ℂ) ∞ ζ x →
        ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin k → ℂ) (fun m => L (ζ (x.1, m))) x.2 v =
          L (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (x.1, m)) x.2 v) := by
    intro x hx v
    have h2 : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ∞ (fun m => ζ (x.1, m)) x.2 :=
      hx.comp x.2 (contMDiffAt_const.prodMk contMDiffAt_id)
    exact congrArg (fun T : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] Fin k → ℂ => T v)
      (L'.hasMFDerivAt.comp x.2 (h2.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine ⟨k, fun t m => L (ζ (t, m)), hζ.mono fun x hx => ?_, ?_, hζ.mono fun x hx v => ?_⟩
  · exact L'.contMDiff.contMDiffAt.comp x hx.1
  · rwa [funext (h1 (t₀, m₀) hζ.self_of_nhds.1)]
  · rw [h1 x hx.1, h1 x hx.1, hx.2 (hc x.1) (J x.1 x.2) (hJ x.1 x.2), map_smul]

/-- A prequantised moduli space has holomorphic coordinates in families. -/
theorem hasHolomorphicFamilies_charted {g n : ℕ} {d : ZMod n} (P : PrequantumModuli g n d) :
    letI := P.charted; HasHolomorphicFamilies g n d :=
  letI := P.charted
  haveI := P.isManifold
  hasHolomorphicFamilies P.smooth_iff P.two_le_genus

end FurtherTheory.Faithful
