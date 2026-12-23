/-
The regular part of a hyperbolic orbifold with singular axes of order two.
-/
import Canon.Lemmas.Hyperbolic.ConeOrbifold
import Canon.Lemmas.Hyperbolic.LinkStructure.ConeMeridian
import Canon.Lemmas.Hyperbolic.LinkStructure.PathMetric
import Canon.Lemmas.Hyperbolic.LinkStructure.RegularPart

/-!
# The regular part of a hyperbolic orbifold

A complete connected cone manifold `N` of finite volume has an incomplete hyperbolic manifold as its
regular part, with rotations as meridians.  An example is the orbit space of a group of isometries
of hyperbolic space in which only rotations through `π` have fixed points.

## Main results

* `Hyperbolic.Picard.exists_isConeManifold_pi`.
* `Hyperbolic.Picard.exists_regularPart`.
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic.Picard

/-- A complete cone manifold of finite volume with the cone angle `π`. -/
theorem exists_isConeManifold_pi : ∃ (N : Type) (_ : MetricSpace N) (L : Set N),
    CompleteSpace N ∧ SecondCountableTopology N ∧ ConnectedSpace N ∧ L.Nonempty ∧ IsClosed L ∧
      IsConeManifold N L (fun _ => π) ∧ hausdorffVolume 3 N < ⊤ := by
  obtain ⟨m, h1, h2, -, h4, h5, hne, h7⟩ := exists_metricSpace_orbit_isomGammaRot
  have : ContinuousConstSMul isomGammaRot UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  refine ⟨_, m, ConeModel.fixedOrbits isomGammaRot, h2, ?_, ?_, hne, ?_,
    ⟨h4, fun y hy => ⟨pi_pos, h5 y hy⟩⟩, h7⟩
  · rw [h1]
    exact ContinuousConstSMul.secondCountableTopology
  · rw [h1]
    infer_instance
  · exact ConeModel.isClosed_of_charts (fun _ _ => pi_pos) (fun _ _ h => by linarith [pi_pos]) h4 h5

/-- **An incomplete hyperbolic manifold with rotations through `π` as meridians.** -/
theorem exists_regularPart : ∃ (N : Type) (_ : TopologicalSpace N) (L : Set N)
    (m : MetricSpace ↥Lᶜ), T2Space N ∧ SecondCountableTopology N ∧ L.Nonempty ∧
    m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
    (letI := m; IsConeManifold ↥Lᶜ ∅ 0 ∧ ∀ x y : ↥Lᶜ, edist x y =
      ⨅ γ : @Path _ m.toUniformSpace.toTopologicalSpace x y, eVariationOn γ univ) ∧
    (∀ K : Set N, K = ∅ → ∃ m' : MetricSpace ↥Kᶜ,
      m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace _ m'.toUniformSpace ∧
      ∀ (x x' : ↥Kᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
        m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
    @hausdorffVolume 3 _ m.toEMetricSpace < ⊤ ∧
    ∀ y ∈ L, ∃ (φ : OpenPartialHomeomorph N (ℂ × ℝ)) (dev : ℂ × ℝ → UpperHalfSpace)
      (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      y ∈ φ.source ∧ φ.target = univ ∧ (∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) ∧
      (∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, ∀ x x' : ↥Lᶜ,
        φ.symm (Complex.exp q.1, q.2) = x → φ.symm (Complex.exp q'.1, q'.2) = x' →
          dist (dev q) (dev q') = m.dist x x') ∧
      g 1 0 = 0 ∧ g 0 0 = Complex.exp (π * (1 / 2 : ℝ) * Complex.I) ∧
      (∀ w s, dev (w + 2 * π * Complex.I, s) = moebius g (dev (w, s))) ∧
      ∃ ζ : ℂ × ℝ → ℂ, Continuous ζ ∧ (∀ p, (dev p).z = Complex.exp (ζ p)) ∧
        ∀ w s, ζ (w + 2 * π * Complex.I, s) = ζ (w, s) + 2 * π * (1 / 2 : ℝ) * Complex.I := by
  obtain ⟨N, _, L, _, hsc, _, hne, hL, hcone, hv⟩ := exists_isConeManifold_pi
  have := isPathConnected_iff_pathConnectedSpace.1 (hcone.isPathConnected_compl hL)
  let e : ↥(∅ : Set N)ᶜ ≃ₜ N := (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ N)
  have he : e '' {u | (u : N) ∈ L} = L := by
    ext x
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx => ⟨⟨x, notMem_empty x⟩, hx, rfl⟩⟩
  obtain ⟨m, k1, k2, k3, k4, k5⟩ := Branched.exists_pathMetric hL (empty_subset L) e
    (α := fun _ => π) (by rw [he]; exact hcone)
  refine ⟨N, inferInstance, L, m, inferInstance, hsc, hne, k1, k2, by rintro K rfl; exact k3,
    k4.trans_lt hv, fun y hy => ?_⟩
  exact ConeModel.HasConeChart.exists_meridian isClosed_empty e k5 ⟨y, notMem_empty y⟩ hy
    (by norm_num) (by
      rw [he, show 2 * π * (1 / 2 : ℝ) = π by ring]
      exact (hcone.2 y hy).2)

end Hyperbolic.Picard
