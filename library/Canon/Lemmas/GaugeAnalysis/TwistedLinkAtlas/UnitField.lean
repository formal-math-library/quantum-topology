/-
Unit fields of a bifold from fields without zeros.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.BifoldCone

/-!
# Normalising a field on a bifold

Changes of charts are isometries, so the length of an invariant field is invariant, and a field
without zeros divided by its length is an `FarTopology.Excision.OrbifoldField`.

## Main definitions

* `GaugeAnalysis.TwistedLinkAtlas.normalisedField`: the field divided by its length.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}

/-- The squared length of a vector, as a product of matrices. -/
theorem sum_gram_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Coord 3) :
    ∑ μ, ∑ ν, G μ ν * v μ * v ν = ⇑v ⬝ᵥ G *ᵥ ⇑v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- Isometries keep the lengths of vectors. -/
theorem sum_gram_fderiv {G G' : Matrix (Fin 3) (Fin 3) ℝ} {ψ : Coord 3 → Coord 3} {r : Coord 3}
    (h : (jacobian ψ r)ᵀ * G' * jacobian ψ r = G) (v : Coord 3) :
    ∑ μ, ∑ ν, G' μ ν * fderiv ℝ ψ r v μ * fderiv ℝ ψ r v ν = ∑ μ, ∑ ν, G μ ν * v μ * v ν := by
  rw [sum_gram_eq, sum_gram_eq, ← h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ (jacobian ψ r)ᵀ, Matrix.vecMul_transpose,
    BifoldCone.jacobian_mulVec]

/-- A vector that is not zero has positive length. -/
theorem sum_gram_pos (g : BifoldMetric A) {i : A.Index} {x v : Coord 3} (hx : x ∈ A.domain i)
    (hv : v ≠ 0) : 0 < ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.1 (g.posDef_gram i x hx)).2
    (x := ⇑v) fun h => hv (by ext k; exact congrFun h k)
  rwa [star_trivial, ← sum_gram_eq] at h

/-- A smooth invariant field without zeros, divided by its length. -/
def normalisedField (g : BifoldMetric A) (ξ : A.Index → Coord 3 → Coord 3)
    (hξ : ∀ i, ContDiffOn ℝ ∞ (ξ i) (A.domain i)) (hne : ∀ i, ∀ x ∈ A.domain i, ξ i x ≠ 0)
    (hlift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, fderiv ℝ ψ r (ξ i r) = ξ j (ψ r)) :
    OrbifoldField g where
  toFun i x := (√(∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν))⁻¹ • ξ i x
  contDiffOn_toFun i := by
    have hcoord : ∀ k, ContDiffOn ℝ ∞ (fun x => ξ i x k) (A.domain i) :=
      contDiffOn_euclidean.1 (hξ i)
    have hqs : ContDiffOn ℝ ∞ (fun x => ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν)
        (A.domain i) := ContDiffOn.sum fun μ _ =>
      ContDiffOn.sum fun ν _ => ((g.contDiffOn_gram i μ ν).mul (hcoord μ)).mul (hcoord ν)
    exact ((hqs.sqrt fun x hx => (sum_gram_pos g hx (hne i x hx)).ne').inv
      fun x hx => (Real.sqrt_pos.2 (sum_gram_pos g hx (hne i x hx))).ne').smul (hξ i)
  unit i x hx := by
    have hpos := sum_gram_pos g hx (hne i x hx)
    set q := ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν with hq
    calc _ = (√q)⁻¹ ^ 2 * q := by
          simp only [hq, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = 1 := by rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  fderiv_lift i j U ψ h r hr := by
    have key := sum_gram_fderiv (g.gram_lift i j U ψ h r hr) (ξ i r)
    rw [hlift i j U ψ h r hr] at key
    rw [map_smul, hlift i j U ψ h r hr, key]

/-- A smooth invariant field without zeros gives a field of length one for every metric. -/
theorem nonempty_orbifoldField_of_ne_zero (ξ : A.Index → Coord 3 → Coord 3)
    (hξ : ∀ i, ContDiffOn ℝ ∞ (ξ i) (A.domain i)) (hne : ∀ i, ∀ x ∈ A.domain i, ξ i x ≠ 0)
    (hlift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, fderiv ℝ ψ r (ξ i r) = ξ j (ψ r))
    (g : BifoldMetric A) : Nonempty (OrbifoldField g) :=
  ⟨normalisedField g ξ hξ hne hlift⟩

end GaugeAnalysis.TwistedLinkAtlas

end
