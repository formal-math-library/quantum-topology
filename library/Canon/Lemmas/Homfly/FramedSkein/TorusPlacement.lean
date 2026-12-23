/-
Embeddings of the thickened annulus in the thickened torus along slopes.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Skein.SurfaceChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Embeddings along slopes

A matrix `γ ∈ SL₂(ℤ)` acts on the thickened torus, and carries the standard annulus around the
first axis to an annulus around the curve of class `γ (1, 0)`.

## Main definitions

* `Homfly.TorusPlacement.thickMatrix γ`: the diffeomorphism times the identity.
* `Homfly.TorusPlacement.slopeEmbedding γ`: the embedding of the thickened annulus.
-/

noncomputable section

namespace Homfly.TorusPlacement

open scoped Manifold ContDiff
open Matrix Skein

/-- The diffeomorphism of the torus given by a matrix, times the identity of the line. -/
def thickMatrix (γ : SpecialLinearGroup (Fin 2) ℤ) (p : (Circle × Circle) × ℝ) :
    (Circle × Circle) × ℝ :=
  ((p.1.1 ^ γ 0 0 * p.1.2 ^ γ 0 1, p.1.1 ^ γ 1 0 * p.1.2 ^ γ 1 1), p.2)

/-- The map in terms of `Torus.slDiffeo`. -/
theorem thickMatrix_eq (γ : SpecialLinearGroup (Fin 2) ℤ) :
    thickMatrix γ = Prod.map
      (Torus.slDiffeo Surface.torusOrientation γ : Circle × Circle ≃ₜ Circle × Circle)
      (id : ℝ → ℝ) :=
  rfl

/-- The diffeomorphism times the identity is smooth. -/
theorem contMDiff_thickMatrix (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (thickMatrix γ) := by
  rw [thickMatrix_eq]
  exact (Torus.slDiffeo Surface.torusOrientation γ).2.1.1.1.prodMap contMDiff_id

/-- The diffeomorphism times the identity is injective. -/
theorem injective_thickMatrix (γ : SpecialLinearGroup (Fin 2) ℤ) :
    Function.Injective (thickMatrix γ) := by
  rw [thickMatrix_eq]
  exact (Homeomorph.injective _).prodMap Function.injective_id

/-- The diffeomorphism times the identity preserves the orientation. -/
theorem preserves_thickMatrix (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) (thickMatrix γ) := by
  rw [thickMatrix_eq]
  exact preserves_prodMap_realLine (Torus.slDiffeo Surface.torusOrientation γ).2.1.1.2.2
    ((Torus.slDiffeo Surface.torusOrientation γ).2.1.1.1.mdifferentiable (by simp))

/-- The standard annulus around the first axis of the torus. -/
def axisAnnulus : Circle × ℝ → Circle × Circle :=
  Prod.map id fun y => Circle.exp (Real.arctan y)

/-- The standard annulus is smooth. -/
theorem contMDiff_axisAnnulus :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ axisAnnulus :=
  contMDiff_id.prodMap (contMDiff_circleExp.comp Real.contDiff_arctan.contMDiff)

/-- The standard annulus is embedded. -/
theorem injective_axisAnnulus : Function.Injective axisAnnulus := by
  refine Function.injective_id.prodMap fun y y' h => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  have h3 := Real.neg_pi_div_two_lt_arctan y'
  have h4 := Real.arctan_lt_pi_div_two y'
  have hπ := Real.pi_pos
  have hm0 : m = 0 := by
    have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> nlinarith
    obtain ⟨ha, hb⟩ := this
    have ha' : -1 < m := by exact_mod_cast ha
    have hb' : m < 1 := by exact_mod_cast hb
    omega
  exact Real.arctan_injective (by simpa [hm0] using hm)

/-- The standard annulus preserves orientation. -/
theorem preserves_axisAnnulus :
    annulusOrientation.Preserves Surface.torusOrientation axisAnnulus := by
  refine Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.preservesAt_id Surface.circleOrientation x) ?_
    mdifferentiable_id ((contMDiff_circleExp (m := ∞)).comp
      Real.contDiff_arctan.contMDiff |>.mdifferentiable (by simp))
  have h2 : Manifold3.realLine.Preserves Manifold3.realLine Real.arctan :=
    Height.preserves_ofModel_real _ fun t => by
      rw [Real.deriv_arctan]; positivity
  have h1 : Manifold3.realLine.Preserves Surface.circleOrientation Circle.exp :=
    Surface.preserves_circleExp
  exact fun y => Manifold.Orientation.PreservesAt.comp (h1 (Real.arctan y)) (h2 y)
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
    Real.differentiable_arctan.mdifferentiable.mdifferentiableAt

/-- The embedding of the thickened annulus around the curve of class `γ (1, 0)`. -/
def slopeEmbedding (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (Circle × ℝ) × ℝ → (Circle × Circle) × ℝ :=
  thickMatrix γ ∘ Prod.map axisAnnulus id

/-- The embedding along a slope is smooth. -/
theorem contMDiff_slopeEmbedding (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (slopeEmbedding γ) :=
  (contMDiff_thickMatrix γ).comp (contMDiff_axisAnnulus.prodMap contMDiff_id)

/-- The embedding along a slope is injective. -/
theorem injective_slopeEmbedding (γ : SpecialLinearGroup (Fin 2) ℤ) :
    Function.Injective (slopeEmbedding γ) :=
  (injective_thickMatrix γ).comp (injective_axisAnnulus.prodMap Function.injective_id)

/-- The embedding along a slope preserves orientation. -/
theorem preserves_slopeEmbedding (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (thickenedOrientation annulusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) (slopeEmbedding γ) := fun x =>
  Manifold.Orientation.PreservesAt.comp (preserves_thickMatrix γ (Prod.map axisAnnulus id x))
    ((Manifold.Orientation.Preserves.prodMap preserves_axisAnnulus
      (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t)
      (contMDiff_axisAnnulus.mdifferentiable (by simp)) mdifferentiable_id :) x)
    ((contMDiff_thickMatrix γ).mdifferentiableAt (by simp))
    ((contMDiff_axisAnnulus.prodMap contMDiff_id).mdifferentiableAt (by simp))

end Homfly.TorusPlacement
