/-
Representations of the groups of small surgeries on knots, from the count of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.SlopeZero

/-!
# Small surgeries

If a number counts solutions and odd fibres are visible for it, the group of every surgery of slope
`p / q` with `|p / q| ≤ 2` on a non-trivial knot has a representation in `SU(2)` whose image is
not commutative.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_su2_nonabelian`
* `FurtherProofs.PropertyP.CountsSolutions.exists_su2_nonabelian_unit`: the slopes `1` and `-1`.
-/

open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {c : TwistedSpace → ℝ} {α : ℝ}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Every surgery on a non-trivial knot is one along a tube for which the representations of the
group meet all odd curves. -/
theorem CountsSolutions.exists_tube (hn : CountsSolutions n c) (hi : IsInvariant n) (hα : 0 < α)
    (hV : IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {p q : ℤ} (hM : DehnSurgery.IsKnotFilling T p q M) :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Knot.Tube L),
      DehnSurgery.IsKnotFilling T' p q M ∧ ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Odd f →
        Function.Periodic f (2 * Real.pi) →
          ∃ (ρ : FundamentalGroup L.complement (T'.basePoint 0) →*
            Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ)
            (s : ℝ), u * ρ (T'.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp s) ∧
              u * ρ (T'.parallelClass 0) * u⁻¹ = torusSU2 (Circle.exp (Real.pi + f s)) := by
  obtain ⟨k, F, τ, E, φ, L, T', g, hX, hT', hg, hF, hpos, hM'⟩ :=
    exists_isSurfaceExterior_isKnotFilling hK hM
  obtain ⟨o, -⟩ := exists_orientation T' (Manifold.sphereOrientation 3)
  exact ⟨L, T', hM', fun f hf hf' hf'' => exists_of_forall_trigonometric
    (hn.exists_representation T' hi hα hV o hX hT' hg hF hpos
      (parallelClass_mem_commutator hM'.1)) hf.continuous hf' hf''⟩

/-- **Small surgeries.** -/
theorem CountsSolutions.exists_su2_nonabelian (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hα : 0 < α)
    (hV : IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {p q : ℤ} (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2)
    (hM : DehnSurgery.IsKnotFilling T p q M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact hn.exists_su2_nonabelian_zero hi hα hV hK hM x
  · obtain ⟨L, T', hM', H⟩ := hn.exists_tube hi hα hV hK hM
    exact LowDimensionalTopology.exists_su2_nonabelian_of_forall_curve hM' hp hq hr H x

/-- **Surgeries of slope `1` and `-1`.** -/
theorem CountsSolutions.exists_su2_nonabelian_unit (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hα : 0 < α)
    (hV : IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hM : DehnSurgery.IsKnotFilling T 1 ε M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨L, T', hM', H⟩ := hn.exists_tube hi hα hV hK hM
  exact LowDimensionalTopology.exists_su2_nonabelian_unit_of_forall_curve hε hM' H x

end FurtherProofs.PropertyP
