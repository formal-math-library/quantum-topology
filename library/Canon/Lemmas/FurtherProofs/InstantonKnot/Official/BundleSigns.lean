/-
The framings which define the signs of trajectories, on one marked bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ReferenceTrajectories

/-!
# Signs of trajectories on one marked bundle

The framings which define the sign of a trajectory belong to operators on the bundle of the
representative of its start.  If all representatives are connections on one marked bundle, these are
operators on that bundle.

## Main results

* `FurtherProofs.InstantonKnot.Official.isFrameSign_of_rep_eq`: the sign of a frame from framings
  on the given bundle.
* `FurtherProofs.InstantonKnot.Official.IsOnBundle.isFraming`: the framings of generators.
* `FurtherProofs.InstantonKnot.Official.IsOnBundle.isEnd`: the ends of trajectories.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : InstantonFloer.Admissible.FloerData o w}
  {d : OrientationData a} {x y : a.CriticalClass} {τ : FrameZeroForm a.atlas}
  {β : FrameOneForm a.atlas} {b f g e : Border (FramePairPath a.atlas) (FramePairPath a.atlas)}
  {c : MarkedConnection a.atlas univ w} {ξ : UnitField a.metric}

/-- The framing of a generator with a given representative. -/
private theorem isFraming_of_rep_eq (hc : d.rep x = c) (hξ : d.field = ξ)
    (hf : (d.orientation x).IsGivenBy f) : InstantonFloer.Admissible.IsFraming c.bundle
      (endOperator ξ a.perturbation c.spin c.form) f := by
  subst hc hξ
  exact hf.1

/-- **The sign of a frame** of a moduli space of trajectories from a given representative. -/
theorem isFrameSign_of_rep_eq {B : ℝ → FrameOneForm a.atlas} {k : ℕ}
    {v : Fin k → FramePairPath a.atlas} {σ : ℤ} (hc : d.rep x = c) (hξ : d.field = ξ)
    (hσ : IsUnit σ) (hτ : d.IsEnd x y τ β)
    (hB : IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B)
    (hv : ∀ j, v j ∈ cylinderSections c.bundle ∧
      pathOperator ξ a.perturbation c.spin B (fun _ => 0) (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (Submodule.Quotient.mk (v j) : SectionClass a.atlas) ∈ sobolevSpace c.bundle ε 1 ∧
          InstantonFloer.Admissible.extend c.bundle ε
            (pathOperator ξ a.perturbation c.spin B fun _ => 0) (Submodule.Quotient.mk (v j)) = 0)
    (hb : InstantonFloer.Admissible.IsFraming c.bundle
      (pathOperator ξ a.perturbation c.spin B fun _ => 0) b) (hm : b.m = 0)
    (hd : ∃ h : b.n = k, 0 < (Matrix.of fun i j => b.Q (v j) (Fin.cast h.symm i)).det)
    (hf : (d.orientation x).IsGivenBy f) (hg : (d.orientation y).IsGivenBy g)
    (he : IsComplexFraming c.bundle (pathOperator ξ a.perturbation c.spin B fun _ => 1)
      (fun u t => ξ.pairI (u t)) e)
    (hs : IsTransportSign c.bundle
      (fun T r => pathOperator ξ a.perturbation c.spin
        (fun t => B (InstantonFloer.Admissible.switchTime T r t))
          fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (fun T => (b.transport (shift T) (shift (-T))).append
        (f.transport (shift (-T)) (shift T)))
      (fun T => (e.transport (shift (-T)) (shift T)).append
        ((g.transport (conjugate τ) (conjugate fun i r => star (τ i r))).transport
          (shift T) (shift (-T)))) σ) : d.IsFrameSign x y B v σ := by
  subst hc hξ
  exact ⟨Quot.mk _ ⟨b, hb⟩, ⟨hv, b, ⟨hb, rfl⟩, hm, hd⟩, hσ, τ, β, hτ, hB, b, f, g, e, ⟨hb, rfl⟩,
    hm ▸ Even.zero, hf, hg, he, hs⟩

namespace IsOnBundle

variable (hd : IsOnBundle d c)

include hd

/-- The representative of a generator and its framings. -/
theorem isFraming (hξ : d.field = ξ) (hf : (d.orientation x).IsGivenBy f) :
    c.bundle.IsConnection (d.rep x).form ∧ InstantonFloer.Admissible.IsFraming c.bundle
      (endOperator ξ a.perturbation c.spin (d.rep x).form) f := by
  obtain ⟨α, hα, hx⟩ := hd x
  have h := isFraming_of_rep_eq hx hξ hf
  rw [hx]
  exact ⟨hα, h⟩

/-- The ends of trajectories are carried along by automorphisms of the marked bundle. -/
theorem isEnd (h : d.IsEnd x y τ β) : c.bundle.IsConnection (d.rep y).form ∧
    c.bundle.IsConnection β ∧ c.bundle.IsBundleIso c.bundle τ ∧ Carries τ (d.rep y).form β ∧
      c.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ := by
  obtain ⟨α, hα, hx⟩ := hd x
  obtain ⟨α', hα', hy⟩ := hd y
  obtain ⟨h1, h2⟩ := (OrientationData.isEnd_iff_of_rep_eq hx hy).1 h
  rw [hy]
  exact ⟨hα', h1, h2⟩

end IsOnBundle

end FurtherProofs.InstantonKnot.Official
