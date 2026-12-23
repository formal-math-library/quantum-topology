/-
Continuous volume forms on complex manifolds.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Volume forms

## Main definitions

* `FurtherTheory.SkeinFloer.IsVolumeForm`: continuous volume forms.
* `FurtherTheory.SkeinFloer.restrictVolume`: the restriction of a field of forms.
* `FurtherTheory.LagrangianFloer.coordVolume n`: the form `dz₁ ∧ … ∧ dzₙ` on `ℂⁿ`.

## Main results

* `FurtherTheory.SkeinFloer.isVolumeForm_restrictVolume`
* `FurtherTheory.LagrangianFloer.isVolumeForm_coordVolume`
-/

open Bundle Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace SkeinFloer

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Fin n → ℂ) L]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω L]

/-- A continuous field of forms of top degree without zeros. -/
structure IsVolumeForm (η : ∀ x : L, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin n]→L[ℂ] ℂ) : Prop where
  ne_zero : ∀ x, η x ≠ 0
  continuous : Continuous fun p : {p : L × (Fin n → TangentBundle 𝓘(ℂ, Fin n → ℂ) L) //
    ∀ i, (p.2 i).proj = p.1} => η p.1.1 fun i => (p.1.2 i).snd

/-- The values of a volume form multiplied by a continuous function of the elements of the trivial
line bundle. -/
theorem IsVolumeForm.continuous_mul
    {η : ∀ x : L, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin n]→L[ℂ] ℂ} (h : IsVolumeForm η)
    {q : ℂ → ℂ} (hq : Continuous q) :
    Continuous fun p : {p : TotalSpace ℂ (Bundle.Trivial L ℂ) ×
      (Fin n → TangentBundle 𝓘(ℂ, Fin n → ℂ) L) // ∀ i, (p.2 i).proj = p.1.proj} =>
      q p.1.1.snd * η p.1.1.proj fun i => (p.1.2 i).snd := by
  have h₁ : Continuous fun p : TotalSpace ℂ (Bundle.Trivial L ℂ) => p.proj :=
    FiberBundle.continuous_proj ℂ _
  have h₂ : Continuous fun p : TotalSpace ℂ (Bundle.Trivial L ℂ) => p.2 :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd L ℂ).continuous
  exact (hq.comp (h₂.comp (continuous_fst.comp continuous_subtype_val))).mul
    (h.continuous.comp (((h₁.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk fun p => p.2))

/-- Two forms of top degree are proportional. -/
theorem alternating_mul_comm (α β : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (u v : Fin n → Fin n → ℂ) :
    α u * β v = α v * β u := by
  have h (γ : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (w : Fin n → Fin n → ℂ) :
      γ w = γ (Pi.basisFun ℂ (Fin n)) * (Pi.basisFun ℂ (Fin n)).det w :=
    congrArg (fun f : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ => f w)
      (γ.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin n)))
  rw [h α u, h α v, h β u, h β v]
  ring

/-- A nonzero form of top degree does not vanish on a basis. -/
theorem alternating_basis_ne_zero {β : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ} (hβ : β ≠ 0)
    (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) : β v ≠ 0 := fun h =>
  hβ (ContinuousAlternatingMap.toAlternatingMap_injective
    ((β.toAlternatingMap.eq_smul_basis_det v).trans
      ((congrArg (· • v.det) h).trans (zero_smul ℂ _))))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {η : V → V [⋀^Fin n]→ₗ[ℂ] ℂ}
  {Λ : Set V}

/-- The restriction of a field of forms to a complex manifold mapped to the space. -/
def restrictVolume (hη : ContinuousOn (fun p : V × (Fin n → V) => η p.1 p.2) (Λ ×ˢ univ))
    {j : L → V} (hj : ∀ x, j x ∈ Λ) (x : L) :
    TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin n]→L[ℂ] ℂ :=
  { (η (j x)).compLinearMap
      (show TangentSpace 𝓘(ℂ, Fin n → ℂ) x →L[ℂ] V from
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j x).toLinearMap with
    cont := hη.comp_continuous
      (f := fun v : Fin n → TangentSpace 𝓘(ℂ, Fin n → ℂ) x => (j x, fun i =>
        (show TangentSpace 𝓘(ℂ, Fin n → ℂ) x →L[ℂ] V from
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j x) (v i))) (by fun_prop) fun _ => ⟨hj x, trivial⟩ }

/-- The restriction is a continuous volume form when it does not vanish anywhere. -/
theorem isVolumeForm_restrictVolume
    (hη : ContinuousOn (fun p : V × (Fin n → V) => η p.1 p.2) (Λ ×ˢ univ))
    {j : L → V} (hj : ∀ x, j x ∈ Λ) (hjc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) ω j)
    (h0 : ∀ x, ∃ v : Fin n → TangentSpace 𝓘(ℂ, Fin n → ℂ) x,
      η (j x) (fun i => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j x (v i)) ≠ 0) :
    IsVolumeForm (restrictVolume hη hj) where
  ne_zero x h := by
    obtain ⟨v, hv⟩ := h0 x
    exact hv (congrArg (fun f : TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin n]→L[ℂ] ℂ => f v) h)
  continuous := by
    have hT : Continuous fun v : TangentBundle 𝓘(ℂ, Fin n → ℂ) L =>
        ((tangentMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j v).2 : V) :=
      (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℂ, V) (n := 0)).continuous.comp
        (hjc.continuous_tangentMap (by simp))
    have hv : ∀ (x : L) (v : TangentBundle 𝓘(ℂ, Fin n → ℂ) L), v.proj = x →
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j x v.2 : V) =
          (tangentMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j v).2 := by
      rintro x v rfl
      rfl
    refine (hη.comp_continuous (f := fun p : {p : L × (Fin n → TangentBundle 𝓘(ℂ, Fin n → ℂ) L) //
      ∀ i, (p.2 i).proj = p.1} => (j p.1.1, fun i => (tangentMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, V) j
        (p.1.2 i)).2)) ?_ fun p => ⟨hj _, trivial⟩).congr fun p => ?_
    · exact (hjc.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_pi fun i => hT.comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_subtype_val)))
    · exact congrArg (η (j p.1.1)) (funext fun i => (hv _ _ (p.2 i)).symm)

end SkeinFloer

namespace LagrangianFloer

/-- The form `dz₁ ∧ … ∧ dzₙ` on `ℂⁿ`. -/
def coordVolume (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  { (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) with
    cont := Continuous.matrix_det (by fun_prop) }

/-- The value of the form is a determinant. -/
theorem coordVolume_apply {n : ℕ} (v : Fin n → Fin n → ℂ) :
    coordVolume n v = (Matrix.of v).det := rfl

/-- The coordinate vectors have determinant one. -/
theorem det_coordVectors (n : ℕ) : (Matrix.of fun i => (Pi.single i 1 : Fin n → ℂ)).det = 1 := by
  rw [← Matrix.det_one (n := Fin n)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The form is a volume form. -/
theorem isVolumeForm_coordVolume (n : ℕ) :
    SkeinFloer.IsVolumeForm (L := Fin n → ℂ) fun _ => coordVolume n where
  ne_zero _ h := by
    exact one_ne_zero ((det_coordVectors n).symm.trans
      (congrArg (fun α : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ => α fun i => Pi.single i 1) h))
  continuous := by
    have hs : Continuous fun v : TangentBundle 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) => (v.2 : Fin n → ℂ) :=
      (contMDiff_snd_tangentBundle_modelSpace (Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (n := 0)).continuous
    exact (coordVolume n).cont.comp (continuous_pi fun i => hs.comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_subtype_val)))

end LagrangianFloer

end FurtherTheory

end
