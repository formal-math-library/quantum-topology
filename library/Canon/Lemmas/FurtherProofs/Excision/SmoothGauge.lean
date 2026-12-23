/-
Gauge transformations between smooth connections and isomorphisms of marked connections.
-/
import Canon.Lemmas.Supplements.StrongMarking.Extension
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge
import Canon.Lemmas.FurtherProofs.LaszloRoute.LinearSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GaugeIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Gauge transformations between smooth connections

A gauge transformation of class `C¹` which carries a smooth connection to a smooth connection is
smooth.  So two connections on a bundle which is marked everywhere are isomorphic exactly if a gauge
transformation of determinant one carries one to the other.

## Main results

* `FarTopology.Excision.contDiffOn_of_pderiv_eq`: linear systems with smooth coefficients.
* `FarTopology.Excision.exists_isUnitSection_of_isCompatible`: the automorphisms which extend to the
  marking are gauge transformations.
* `FarTopology.Excision.IsGaugeTransformation.isUnitSection`: smoothness.
* `FarTopology.Excision.exists_isIso_iff`: **isomorphic connections.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn quaternionTurn_of_lifts)
open FurtherProofs.Orbifold.Official (IsUnitSection)

noncomputable section

namespace FarTopology.Excision

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  {S w : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}

/-- Solutions of class `C¹` of a linear system with smooth coefficients are smooth. -/
theorem contDiffOn_of_pderiv_eq {n : ℕ} {V : Type*} [NormedRing V] [NormedAlgebra ℝ V]
    {O : Set (Coord n)} (hO : IsOpen O) {f : Coord n → V} (hf : DifferentiableOn ℝ f O)
    {b c : Coord n → Fin n → V} (hb : ∀ μ, ContDiffOn ℝ ∞ (fun x => b x μ) O)
    (hc : ∀ μ, ContDiffOn ℝ ∞ (fun x => c x μ) O)
    (h : ∀ x ∈ O, ∀ μ, c x μ * f x = f x * b x μ - pderiv μ f x) : ContDiffOn ℝ ∞ f O := by
  refine LaszloRoute.contDiffOn_of_linear_lineDeriv hO (A := fun v x => ∑ μ, v μ •
    ((ContinuousLinearMap.mul ℝ V).flip (b x μ) - ContinuousLinearMap.mul ℝ V (c x μ)))
      (fun v => ContDiffOn.sum fun μ _ => ContDiffOn.const_smul _
        (((ContinuousLinearMap.mul ℝ V).flip.contDiff.comp_contDiffOn (hb μ)).sub
          ((ContinuousLinearMap.mul ℝ V).contDiff.comp_contDiffOn (hc μ)))) fun v x hx => ?_
  have h1 : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  convert ((hf x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v using 1
  conv_rhs => rw [h1, map_sum]
  simp [h x hx, pderiv]

/-- **A gauge transformation between smooth connections is smooth.** -/
theorem IsGaugeTransformation.isUnitSection {P : BifoldBundle A} {q : A.Index → Coord 4 → ℍ[ℝ]}
    (hq : IsGaugeTransformation P q) {C C' : FrameOneForm A} (hC : P.IsConnection C)
    (hC' : P.IsConnection C') (h : Carries (fun i x => conjTurn (q i x)) C C') :
    IsUnitSection P q := by
  refine ⟨fun i x hx => ?_, hq.norm_eq, hq.turn_eq⟩
  have h1 : ContDiffOn ℝ ∞ (fun x => conjTurn (q i x)) (A.domain i) :=
    contDiffOn_of_pderiv_eq (A.isOpen_domain i) ((contDiff_conjTurn.of_le (by simp)).comp_contDiffOn
      (hq.contDiffOn i)).differentiableOn_one (hC.1 i) (hC'.1 i) (h i)
  have hA := (A.isOpen_domain i).mem_nhds hx
  exact (GaugeAnalysis.contDiffAt_of_liftsRotation ((hq.contDiffOn i).continuousOn.continuousAt hA)
    (h1.contDiffAt hA) (eventually_of_mem hA fun y hy =>
      liftsRotation_conjTurn (hq.norm_eq hy))).contDiffWithinAt

variable [IsManifold (𝓡 4) ∞ W]

/-- **Automorphisms which extend to the marking** are gauge transformations of determinant one, if
everything is marked. -/
theorem exists_isUnitSection_of_isCompatible {c : MarkedConnection A univ w} {τ : FrameZeroForm A}
    (hτ : c.bundle.IsBundleIso c.bundle τ) (hc : c.spin.IsCompatible c.spin (univ \ (S ∪ w)) τ) :
    ∃ q, IsUnitSection c.bundle q ∧ ∀ i, ∀ x ∈ A.domain i, conjTurn (q i x) = τ i x := by
  obtain ⟨q, hq, hqτ, hqP⟩ := Supplements.StrongMarking.exists_quaternion hτ hc isOpen_univ
    subset_rfl
  have hA {i : A.Index} {x : Coord 4} (hx : x ∈ A.domain i) := (A.isOpen_domain i).mem_nhds hx
  refine ⟨q, ⟨fun i x hx => ?_, fun hx => (hqτ _ _ hx trivial).1, fun hx hy e => ?_⟩,
    fun i x hx => eq_of_lifts (liftsRotation_conjTurn (hqτ i x hx trivial).1) (hqτ i x hx trivial)⟩
  · exact (GaugeAnalysis.contDiffAt_of_liftsRotation
      (((hq i).mono fun y hy => ⟨hy, trivial⟩).continuousAt (hA hx))
        ((hτ.1 i).contDiffAt (hA hx)) (eventually_of_mem (hA hx) fun y hy =>
          hqτ i y hy trivial)).contDiffWithinAt
  · have h1 := c.bundle.isRotation _ _ _ _ hx hy e
    obtain ⟨p, hp⟩ := exists_lifts h1
    rw [hqP _ _ _ _ hx hy e trivial, quaternionTurn_of_lifts h1 hp,
      GaugeAnalysis.StrongMarking.turn_eq hp]

/-- **Isomorphic connections**: two connections on a marked bundle are isomorphic as marked
connections exactly if a gauge transformation of determinant one carries one to the other. -/
theorem exists_isIso_iff {c : MarkedConnection A univ w} {C C' : {C // c.bundle.IsConnection C}} :
    (∃ τ, (c.withForm C).IsIso (c.withForm C') τ) ↔
      ∃ q, IsGaugeTransformation c.bundle q ∧ Carries (fun i x => conjTurn (q i x)) C.1 C'.1 := by
  refine ⟨fun ⟨τ, hτ, hτC, hc⟩ => ?_, fun ⟨q, hq, h⟩ => ?_⟩
  · obtain ⟨q, hq, hqτ⟩ := exists_isUnitSection_of_isCompatible hτ hc
    refine ⟨q, ⟨fun i => (hq.contDiffOn i).of_le (by simp), hq.norm_eq, hq.turn_eq⟩,
      fun i x hx μ => ?_⟩
    have h1 : (fun x => conjTurn (q i x)) =ᶠ[𝓝 x] τ i :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (hqτ i)
    have h2 := hτC i x hx μ
    rwa [pderiv, ← h1.fderiv_eq, ← hqτ i x hx] at h2
  · have h1 := hq.isUnitSection C.2 C'.2 h
    exact ⟨_, h1.isBundleIso, h, h1.isCompatible _ _⟩

end FarTopology.Excision
