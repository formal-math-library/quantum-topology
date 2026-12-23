/-
The operators which orient connections under isomorphisms of marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Restriction
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedPath

/-!
# Orienting operators and isomorphisms

The operators which orient critical connections and trajectories use the complex structure of a unit
vector field on pairs of forms.  Isomorphisms of marked bundles which keep the perturbation carry
these operators into each other.

## Main results

* `FurtherProofs.Orbifold.Official.isForms_pairI`: the complex structure preserves pairs of forms.
* `FurtherProofs.Orbifold.Official.Keeps.pathOperator_conjugateBy`: the operators.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FarTopology.Excision
open GaugeAnalysis.TwistedOrientation

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A} {g : BifoldMetric A} (ξ : OrbifoldField g)

/-- The components of a field in another chart. -/
private theorem field_lift {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (ν : Fin 3) :
    ξ.toFun j (ψ r) ν = ∑ μ, ξ.toFun i r μ * jacobian ψ r ν μ := by
  have e : ∑ μ, ξ.toFun i r μ • EuclideanSpace.single μ (1 : ℝ) = ξ.toFun i r := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ξ.toFun i r)
  rw [← ξ.fderiv_lift i j U ψ hl r hr]
  conv_lhs => rw [← e, map_sum]
  simp [jacobian]

/-- The components of the dual form of a field in another chart. -/
private theorem flat_lift {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (μ : Fin 3) :
    ξ.flat i r μ = ∑ ν, jacobian ψ r ν μ * ξ.flat j (ψ r) ν := by
  simp only [OrbifoldField.flat, ← g.gram_lift i j U ψ hl r hr, field_lift ξ hl hr,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- **The complex structure of a field** preserves pairs of forms on an oriented atlas. -/
theorem isForms_pairI (hA : A.IsOriented) {u : FramePair A} (h0 : P.IsZeroForm u.1)
    (h1 : P.IsOneForm u.2) : P.IsZeroForm (ξ.pairI u).1 ∧ P.IsOneForm (ξ.pairI u).2 := by
  classical
  obtain ⟨a1, a2, a3, a4⟩ := h0
  obtain ⟨b1, b2, b3, b4⟩ := h1
  have ht (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.toFun i x μ) (A.domain i) :=
    contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) μ
  have hf (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) :=
    .sum fun ν _ => (g.contDiffOn_gram i μ ν).mul (ht i ν)
  have h1 : P.IsZeroForm (ξ.pairI u).1 := by
    refine ⟨fun i => (ContDiffOn.sum fun μ _ => (ht i μ).smul (b1 i μ)).neg,
      fun i x hx => by simp [OrbifoldField.pairI, b2 i x hx, smul_zero_end],
      fun i x => by simp [OrbifoldField.pairI, star_neg_end3, star_sum_end3, b3],
      fun i j U ψ hl r hr hfree => ?_⟩
    have hb := b4 i j U ψ hl r hr hfree
    simp only [OrbifoldField.pairI, field_lift ξ hl hr, Fin.sum_univ_three, neg_mul_end3,
      mul_neg_end3, add_mul, mul_add, smul_mul_end3, mul_smul_end3] at hb ⊢
    rw [← hb 0, ← hb 1, ← hb 2]
    module
  have h2 : P.IsOneForm fun i x μ => ξ.flat i x μ • u.1 i x := by
    refine ⟨fun i μ => (hf i μ).smul (a1 i), fun i x hx =>
      funext fun μ => by simp [a2 i x hx, smul_zero_end],
      fun i x μ => by simp [a3], fun i j U ψ hl r hr hfree μ => ?_⟩
    simp only [flat_lift ξ hl hr μ, Fin.sum_univ_three, add_mul, smul_mul_end3, mul_smul_end3,
      ← a4 i j U ψ hl r hr hfree]
    module
  set β : FrameTwoForm A := fun i x α κ =>
    ξ.flat i x α • u.2 i x κ - ξ.flat i x κ • u.2 i x α
  have hβ : P.IsTwoForm β := by
    refine ⟨fun i α κ => ((hf i α).smul (b1 i κ)).sub ((hf i κ).smul (b1 i α)),
      fun i x hx => funext fun α => funext fun κ => by simp [β, b2 i x hx, smul_zero_end],
      fun i x α κ => ?_, fun i x α κ => by simp [β], fun i j U ψ hl r hr hfree α κ => ?_⟩
    · simp only [β, star_sub_end3, star_smul_end3, b3]
      module
    · have hb := b4 i j U ψ hl r hr hfree
      simp only [β, mul_sub, mul_smul_end3, ← hb, flat_lift ξ hl hr, Fin.sum_univ_three,
        add_mul, sub_mul, smul_mul_end3]
      module
  have h3 : (fun i => (A.domain i).indicator (starTwo g β i)) = starTwo g β := by
    funext i x
    by_cases hx : x ∈ A.domain i
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      funext μ
      simp [starTwo, β, b2 i x hx, smul_zero_end]
  exact ⟨h1, GaugeAnalysis.isOneForm_add h2 (h3 ▸ isOneForm_starTwo g hA hβ)⟩

variable [IsManifold I ∞ M] [T2Space M] {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (S ∪ w))} {L' : SpinLift Q (univ \ (S ∪ w))}

/-- **The orienting operators** commute with isomorphisms which keep the perturbation. -/
theorem Keeps.pathOperator_conjugateBy (h : Keeps π L L' τ) (hτ : P.IsBundleIso Q τ)
    (hA : A.IsOriented) {B B' : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hB' : ∀ t, Q.IsConnection (B' t)) (hc : ∀ t, Carries τ (B t) (B' t)) (s : ℝ → ℝ)
    {u : PairPaths A} (hu : u ∈ orientingSections P) :
    pathOperator ξ π L' B' s (conjugateBy τ u) = conjugateBy τ (pathOperator ξ π L B s u) := by
  funext t
  have hlin (a b : ℝ) (u v r : FramePair A) : conjPair τ (r + (a • u - b • v)) =
      conjPair τ r + (a • conjPair τ u - b • conjPair τ v) := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [conjPair, mul_add, add_mul, mul_sub, sub_mul, mul_smul_end3, smul_mul_end3]
  have hH {v : FramePair A} (hv : P.IsZeroForm v.1 ∧ P.IsOneForm v.2) :
      restrictToCharts (extendedHessian g π L' (B' t) (conjPair τ v)) =
        conjPair τ (restrictToCharts (extendedHessian g π L (B t) v)) := by
    rw [← restrictToCharts_conjPair]
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp only [restrictToCharts] <;> split_ifs with hx <;> try rfl
    · exact (h.extendedHessian_eq hτ (hB t) (hB' t) (hc t) hv.1 hv.2 hx).1
    · exact (h.extendedHessian_eq hτ (hB t) (hB' t) (hc t) hv.1 hv.2 hx).2 μ
  simp only [conjugateBy_apply, pathOperator, homotopyHessian, restrictToCharts_add,
    restrictToCharts_sub, restrictToCharts_smul, ← pairI_restrictToCharts,
    restrict_timeDerivative_conjugateBy τ hu, pairI_conjPair, hH (hu.1 t),
    hH (isForms_pairI ξ hA (hu.1 t).1 (hu.1 t).2), hlin]

end FurtherProofs.Orbifold.Official
