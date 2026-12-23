/-
Densities on the moduli space with a multiple of the prequantum curvature as Levi form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerDensity
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm

/-!
# Densities over a prequantised moduli space

A function `Φ` on the irreducible locus of a prequantised moduli space for which `exp Φ ω ^ m / m!`
has a multiple of the curvature as Levi form gives a smooth measure on the base of the positive line
bundle, with a multiple of the Levi form of its potentials.

## Main result

* `FurtherTheory.Faithful.IsPrequantumLine.exists_density`
-/

open FlatConnection QuantumRep.SUn MeasureTheory Filter Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The Levi form depends on the germ of the function. -/
theorem levi_congr {m : ℕ} {φ ψ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    levi φ z = levi ψ z := by
  ext a c
  refine wirtinger_congr ?_
  filter_upwards [h.eventuallyEq_nhds] with w hw
  exact wirtinger_congr (hw.mono fun y hy => congrArg Complex.ofReal hy)

/-- The inverse of a holomorphic chart is a holomorphic parametrisation. -/
theorem IsHolomorphicChart.isHolomorphicParam {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {J : M → E → E} {m : ℕ}
    {z : OpenPartialHomeomorph M (Fin m → ℂ)} (hz : IsHolomorphicChart 𝓘(ℝ, E) J z)
    {c : Fin m → ℂ} (hc : c ∈ z.target) : IsHolomorphicParam 𝓘(ℝ, E) J z.symm c where
  contMDiffAt := by
    filter_upwards [z.open_target.mem_nhds hc] with w hw
    exact hz.contMDiffOn_symm.contMDiffAt (z.open_target.mem_nhds hw)
  bijective := (hz.mdifferentiable.symm.mfderiv hc).bijective
  map_smul_I := by
    filter_upwards [z.open_target.mem_nhds hc] with w hw v using hz.rawDeriv_symm_I_smul hw v

variable {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- **Densities** with a multiple of the curvature as Levi form. -/
theorem IsPrequantumLine.exists_density [MeasurableSpace (irreducibleModuli g n d)]
    [BorelSpace (irreducibleModuli g n d)] [T2Space (irreducibleModuli g n d)]
    [SigmaCompactSpace (irreducibleModuli g n d)] {L : letI := Q.charted
      PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q)}
    (hL : IsPrequantumLine Q h hh L) {Φ : irreducibleModuli g n d → ℝ} (hΦ : Q.IsSmoothFunction Φ)
    {b : ℝ} (hb : letI := Q.charted
      ∀ (τ : (Fin m → ℂ) → irreducibleModuli g n d) (z : Fin m → ℂ),
        IsHolomorphicParam (𝓡 (moduliDim g n)) (Q.complexStructure h hh) τ z →
          levi (logDensity (𝓡 (moduliDim g n)) Q.form Φ τ) z =
            (b : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ z) :
    letI := Q.charted
    ∃ ν : L.Density, ∀ x, ∀ z ∈ (L.chart x).target,
      levi (ν.log x) z = (b : ℂ) • levi (L.weight x) z := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨ν, hν⟩ := L.exists_kahler_density hΦ
  refine ⟨ν, fun x z hz => ?_⟩
  rw [hL.levi_weight hz, ← hb _ _ ((PositiveLine.IsLineOf.chart hL x).isHolomorphicParam hz)]
  refine levi_congr ?_
  filter_upwards [(L.chart x).open_target.mem_nhds hz] with w hw
  rw [hν x w hw, hL.levi_weight hw]
  rfl

end FurtherTheory.Faithful
