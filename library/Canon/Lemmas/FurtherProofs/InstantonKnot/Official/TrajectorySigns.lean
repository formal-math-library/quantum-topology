/-
The orientations along a trajectory differ by the product of their signs.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.InstantonFloer.Admissible.CarriedFramings
import Canon.Lemmas.InstantonFloer.Admissible.Irreducible
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DeterminantLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TimeChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Transport

/-!
# The signs of the orientations along a trajectory

The isomorphism `Λ(x, y) = Λ(x) Λ(y)` gives a sign to the orientations of the determinant line of
the linearised operator along a trajectory from `x` to `y`.  The framings of two orientations have
the product of their signs as relative sign.  So the sign of an orientation does not depend on the
framings, on the isomorphism at the end of the trajectory and on the weight that define it.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingFamily_top`: the linearised operator along
  a trajectory.
* `FurtherProofs.InstantonKnot.Official.hasRelSign_of_gluesWithSign`: **two orientations** differ
  by the product of their signs.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : InstantonFloer.Admissible.FloerData o w}
  {d : OrientationData a} {x y : a.CriticalClass} {B : ℝ → FrameOneForm a.atlas}

/-- The linearised operator along a trajectory is one of the operators that move a switch. -/
theorem exists_isSlidingFamily_top [T2Space M] [CompactSpace M] {β : FrameOneForm a.atlas}
    (hβ : (d.rep x).bundle.IsConnection β)
    (hB : IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B) :
    ∃ K D, IsSlidingFamily (I := I) a.metric a.isOriented (fun i => (a.isPositive i).1)
      (d.rep x).isConnection K D ∧
        D ⊤ 0 = pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 0 :=
  have ⟨⟨K, hK⟩, _⟩ := exists_isSlidingFamily_of_isFlowLine a.isOriented _ d.field _ hβ hB
  ⟨K, _, hK, switchedOperator_top_zero ..⟩

/-- Two framings that give the orientation of a generator have the relative sign one. -/
theorem hasRelSign_of_isGivenBy {f f' : Border (FramePairPath a.atlas) (FramePairPath a.atlas)}
    (hf : (d.orientation x).IsGivenBy f) (hf' : (d.orientation x).IsGivenBy f') :
    HasRelSign (d.rep x).bundle
      (endOperator d.field a.perturbation (d.rep x).spin (d.rep x).form) f f' 1 := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have h := (exists_isSlidingFamily (I := I) a.isOriented (fun i => (a.isPositive i).1) d.field
    a.perturbation (d.rep x).spin (d.rep x).isConnection).choose_spec.eventually_isLinearOn 0 0
  rw [switchedOperator_zero_zero] at h
  exact ((DetOrientation.isGivenBy_iff h hf).1 hf').2

/-- **Two orientations along a trajectory** differ by the product of their signs. -/
theorem hasRelSign_of_gluesWithSign {p p' : d.PathOrientation x B} {σ σ' : ℤ}
    (h : d.GluesWithSign x y p σ) (h' : d.GluesWithSign x y p' σ')
    {b b' : Border (FramePairPath a.atlas) (FramePairPath a.atlas)} (hb : p.IsGivenBy b)
    (hb' : p'.IsGivenBy b') : HasRelSign (d.rep x).bundle
      (pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 0) b b' (σ * σ') := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA i := (a.isPositive i).1
  obtain ⟨-, τ, β, hτ, hB, e, f, g, c, he, hm, hf, hg, hc, hs⟩ := h
  obtain ⟨-, τ', β', hτ', hB', e', f', g', c', he', hm', hf', hg', hc', hs'⟩ := h'
  obtain ⟨-, rfl⟩ := ends_unique_of_isFlowLine (d.rep x).isConnection hτ.1 (d.rep x).isConnection
    hτ'.1 hB hB'
  obtain ⟨R, hR, -⟩ := a.isAdmissible
  have h₀ := transport_conjugate_congr (τ := τ) (τ' := τ') hg'.1.1 fun i r hr => eq_of_isIso a hR
    (c' := ⟨(d.rep x).bundle, β, hτ.1, (d.rep x).spin, (d.rep x).isMarking⟩)
      (d.representative y).1.2 hτ'.2 hτ.2 hr
  obtain ⟨h₁, h₂, h₃⟩ := hasRelSign_transport_conjugate a.isOriented hA d.field a.perturbation
    (d.rep y).isConnection hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2 hg.1 hg'.1 (hasRelSign_of_isGivenBy hg hg')
  rw [h₀] at h₂ h₃
  obtain ⟨⟨K, hK⟩, hJ⟩ := exists_isSlidingFamily_of_isFlowLine (I := I) a.isOriented hA d.field
    (d.rep x).isConnection hτ.1 hB
  set C := closedPath (d.rep x).form β B
  set D := switchedOperator d.field a.perturbation (d.rep x).spin C
  have e₁ : D ⊤ 0 = pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 0 :=
    switchedOperator_top_zero ..
  have e₂ : D ⊥ 0 = pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 1 :=
    switchedOperator_bot_zero ..
  have e₃ : D 0 ⊥ = endOperator d.field a.perturbation (d.rep x).spin (d.rep x).form :=
    switchedOperator_zero_bot ..
  have e₄ : D 0 ⊤ = endOperator d.field a.perturbation (d.rep x).spin β :=
    switchedOperator_zero_top ..
  obtain ⟨r, -, h₄⟩ := hK.exists_hasRelSign ⊤ 0 (e₁ ▸ he.1) (e₁ ▸ he'.1)
  have h₅ := hK.isTransportSign_mul (e₁ ▸ he.1) (e₁ ▸ he'.1) h₄ (e₃ ▸ hf.1) (e₃ ▸ hf'.1)
    (e₃ ▸ hasRelSign_of_isGivenBy hf hf') (e₂ ▸ hc.isFraming.1) (e₂ ▸ hc'.isFraming.1)
    (hK.hasRelSign_of_isComplexFraming d.field hJ (e₂ ▸ hc) (e₂ ▸ hc')) (e₄ ▸ h₁) (e₄ ▸ h₂)
    (e₄ ▸ h₃) hm hm' hc.isFraming.2.1 hc.isFraming.2.2 hc'.isFraming.2.1 hc'.isFraming.2.2
    ((isTransportSign_switchTime_iff (C := C) he.1.1 hc.1 hf.1.1 h₁.1).1 hs)
    ((isTransportSign_switchTime_iff (C := C) he'.1.1 hc'.1 hf'.1.1 h₂.1).1 hs')
  have hl := e₁ ▸ hK.eventually_isLinearOn ⊤ 0
  have h₆ := ((DetOrientation.isGivenBy_iff hl hb).1 he).2.mul hl hb.1 he.1 he'.1 (e₁ ▸ h₄)
  simpa [h₅] using h₆.mul hl hb.1 he'.1 hb'.1 ((DetOrientation.isGivenBy_iff hl he').1 hb').2

end FurtherProofs.InstantonKnot.Official
