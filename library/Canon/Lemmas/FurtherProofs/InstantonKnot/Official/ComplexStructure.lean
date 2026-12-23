/-
The complex structure of a unit vector field on the pairs of forms of an oriented atlas.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian

/-!
# The complex structure on pairs of forms

A unit vector field makes the pairs of a section and a one-form at each point a complex vector
space: the complex structure takes the contraction with the field in the first place, and the
product with the dual form and the dual of the wedge product in the second.  On an oriented atlas
the result is again a pair of a section and a one-form of the bundle.

## Main result

* `FurtherProofs.InstantonKnot.Official.pairI_mem_pairForms`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open InstantonWeb.FlatModel (smul_zero_end)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A}

/-- The components of a field in another chart. -/
private theorem field_lift (ξ : UnitField g) {i j : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (ν : Fin 3) :
    ξ.toFun j (ψ r) ν = ∑ μ, ξ.toFun i r μ * jacobian ψ r ν μ := by
  have e : ∑ μ, ξ.toFun i r μ • EuclideanSpace.single μ (1 : ℝ) = ξ.toFun i r := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ξ.toFun i r)
  rw [← ξ.fderiv_lift i j U ψ hl r hr]
  conv_lhs => rw [← e, map_sum]
  simp [jacobian]

/-- The components of the dual form of a field in another chart. -/
private theorem flat_lift (ξ : UnitField g) {i j : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (μ : Fin 3) :
    ξ.flat i r μ = ∑ ν, jacobian ψ r ν μ * ξ.flat j (ψ r) ν := by
  simp only [UnitField.flat, ← g.gram_lift i j U ψ hl r hr, field_lift ξ hl hr,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- **The complex structure of a field** preserves pairs of forms on an oriented atlas. -/
theorem pairI_mem_pairForms (hA : A.IsOriented) (ξ : UnitField g) {u : FramePair A}
    (hu : u ∈ pairForms P) : ξ.pairI u ∈ pairForms P := by
  classical
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hu
  have ht (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.toFun i x μ) (A.domain i) :=
    contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) μ
  have hf (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) :=
    .sum fun ν _ => (g.contDiffOn_gram i μ ν).mul (ht i ν)
  have h1 : P.IsZeroForm (ξ.pairI u).1 := by
    refine ⟨fun i => (ContDiffOn.sum fun μ _ => (ht i μ).smul (b1 i μ)).neg,
      fun i x hx => by simp [UnitField.pairI, b2 i x hx, smul_zero_end],
      fun i x => by simp [UnitField.pairI, star_neg_end3, star_sum_end3, b3],
      fun i j U ψ hl r hr hfree => ?_⟩
    have hb := b4 i j U ψ hl r hr hfree
    simp only [UnitField.pairI, field_lift ξ hl hr, Fin.sum_univ_three, neg_mul_end3,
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
  exact ⟨h1, isOneForm_add h2 (h3 ▸ isOneForm_starTwo g hA hβ)⟩

end FurtherProofs.InstantonKnot.Official
