/-
Official operators and trajectories under isomorphisms of marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathBetween

/-!
# Trajectories and isomorphisms of marked bundles

An isomorphism of marked bundles carries connections to connections.  It conjugates the operators
along paths of connections, and it carries trajectories to trajectories of the same index.

## Main results

* `FurtherProofs.InstantonKnot.Official.pathOperator_conjugate`: the operators.
* `FurtherProofs.InstantonKnot.Official.isFlowLine_carriedForm`: the trajectories.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.BifoldConnection
open InstantonFloer.Admissible
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}

/-- The velocity of a carried path. -/
theorem IsPathBetween.deriv_carriedForm (h : IsPathBetween P α β B) (τ : FrameZeroForm A) (t : ℝ)
    (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    deriv (fun s => Marking.carriedForm τ (B s) i x μ) t =
      τ i x * deriv (fun s => B s i x μ) t * star (τ i x) := by
  by_cases hx : x ∈ A.domain i
  · have h1 : DifferentiableAt ℝ (fun s => B s i x μ) t :=
      (((h.contDiffOn i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
        (mk_mem_prod (mem_univ t) hx))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    simp only [Marking.carriedForm, if_pos hx]
    exact (((h1.hasDerivAt.const_mul _).sub_const _).mul_const _).deriv
  · simp [Marking.carriedForm, hx, (h.isConnection _).2.1 i x hx]

variable [IsManifold I ∞ M] [T2Space M] {g : BifoldMetric A} {w : Set M}
  (π : InstantonWeb.Perturbation A univ w) {L : SpinLift P (univ \ (∅ ∪ w))}
  {L' : SpinLift Q (univ \ (∅ ∪ w))}

/-- **The operators along a path commute with isomorphisms.** -/
theorem pathOperator_conjugate (hA : A.IsOriented) (ξ : UnitField g) (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) (hB : ∀ t, P.IsConnection (B t)) (s : ℝ → ℝ)
    {p : FramePairPath A} (hp : p ∈ weightedSections P) :
    pathOperator ξ π L' (fun t => carriedForm τ (B t)) s (conjugate τ p) =
      conjugate τ (pathOperator ξ π L B s p) :=
  pathOperator_conjugate_of_carries π hA ξ hτ hL hB (fun t => isConnection_carriedForm hτ (hB t))
    (fun _ => carries_carriedForm hτ) s hp

/-- **Trajectories and their indices** under isomorphisms. -/
theorem isFlowLine_carriedForm (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsFlowLine g π L α β B) :
    IsFlowLine g π L' (carriedForm τ α) (carriedForm τ β) (fun t => carriedForm τ (B t)) ∧
      ∀ k, HasIndex g π L B k → HasIndex g π L' (fun t => carriedForm τ (B t)) k := by
  have h0 := isPathBetween_of_isFlowLine h
  obtain ⟨hB', h1, h2, h3⟩ := h0.carriedForm hα hβ hτ
  obtain ⟨hB, -, hd, -, -⟩ := h
  have hc (t : ℝ) : Carries τ (B t) (carriedForm τ (B t)) := carries_carriedForm hτ
  refine ⟨⟨hB', h1, fun t i μ x hx => ?_, h2, h3⟩, fun k hk =>
    hasIndex_of_carries hτ hL hB hB' hc hk⟩
  have h4 (κ η : Fin 3) : curvature (carriedForm τ (B t)) i x κ η =
      τ i x * curvature (B t) i x κ η * star (τ i x) := by
    rw [← curvature_mul_of_carries hτ.1 (hB t).1 (hB' t).1 (hc t) hx κ η, mul_assoc,
      mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
  have h5 := hd t i μ x hx
  rw [vectorField, Pi.add_apply, Pi.add_apply, Pi.add_apply] at h5 ⊢
  rw [h0.deriv_carriedForm, starTwo_conj g h4 μ,
    gradient_eq_conjForm π g hτ (hc t) (hB t) (hB' t) hL, conjForm, ← add_mul, ← add_mul,
    ← mul_add, ← mul_add, h5, mul_zero, zero_mul]

end FurtherProofs.InstantonKnot.Official
