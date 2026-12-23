/-
The equivariant kernel with given values along two sections.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension

/-!
# The equivariant extension of a kernel given along sections

A family of two-forms on pairs of points of the base with values in bilinear forms on the Lie
algebra, read along two sections of the bundle, one at each point, is the reading of exactly one
kernel that is equivariant in both points.

## Main definitions

* `Gauge.AxelrodSinger.equivariantKernel`: the kernel.

## Main results

* `Gauge.AxelrodSinger.equivariantKernel_apply`: its values;
* `Gauge.AxelrodSinger.equivariantKernel_equivariant`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}

/-- Precomposition of a bilinear form in its two arguments, as a linear map of bilinear forms. -/
def bilinearPrecomp (A A' : E →L[ℝ] E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F' := E →L[ℝ] E →L[ℝ] ℝ)
    { toFun := fun T => ContinuousLinearMap.bilinearComp T A A'
      map_add' := fun T T' => by ext; simp
      map_smul' := fun r T => by ext; simp }

open Classical in
/-- The element of the group that carries the section to the point. -/
def sectionTranslation (σ : M → P.E) (p : P.E) : G :=
  if h : ∃ a : G, op a • σ (P.proj p) = p then h.choose else 1

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- The translation of a translate of the section. -/
theorem sectionTranslation_smul {σ : M → P.E} (hσ : ∀ x, P.proj (σ x) = x) (x : M) (a : G) :
    sectionTranslation σ (op a • σ x) = a := by
  have hp : P.proj (op a • σ x) = x := (P.proj_smul _ _).trans (hσ x)
  have h : ∃ b : G, op b • σ (P.proj (op a • σ x)) = op a • σ x := ⟨a, by rw [hp]⟩
  rw [sectionTranslation, dif_pos h]
  have hb := h.choose_spec
  generalize h.choose = c at hb ⊢
  rw [hp] at hb
  refine mul_inv_eq_one.1 (P.eq_one_of_smul_eq (p := σ x) (g := c * a⁻¹) ?_)
  rw [op_mul, mul_smul, hb, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

variable (I) in
/-- The equivariant kernel whose value at a point of the one section and a point of the other is
the given one. -/
def equivariantKernel (σ σ' : M → P.E)
    (Λ : M → M → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (p q : P.E) : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  (bilinearPrecomp (adjointMap I (sectionTranslation σ p))
    (adjointMap I (sectionTranslation σ' q))).compContinuousAlternatingMap
      (Λ (P.proj p) (P.proj q))

variable {σ σ' : M → P.E} (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ x, P.proj (σ' x) = x)
  (Λ : M → M → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ))

include hσ hσ'

/-- **The values of the kernel.** -/
theorem equivariantKernel_apply (x y : M) (a b : G)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    equivariantKernel I σ σ' Λ (op a • σ x) (op b • σ' y) v ξ ζ =
      Λ x y v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) := by
  simp only [equivariantKernel, sectionTranslation_smul hσ, sectionTranslation_smul hσ',
    P.proj_smul, hσ, hσ']
  rfl

/-- **The kernel is equivariant.** -/
theorem equivariantKernel_equivariant (a b : G) (p q : P.E)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    equivariantKernel I σ σ' Λ (op a • p) (op b • q) v ξ ζ =
      equivariantKernel I σ σ' Λ p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) := by
  obtain ⟨a₀, ha⟩ := P.exists_smul_eq (hσ (P.proj p) : P.proj (σ (P.proj p)) = P.proj p)
  obtain ⟨b₀, hb⟩ := P.exists_smul_eq (hσ' (P.proj q) : P.proj (σ' (P.proj q)) = P.proj q)
  rw [← ha, ← hb, smul_smul, smul_smul, ← op_mul, ← op_mul, equivariantKernel_apply hσ hσ']
  refine Eq.trans ?_ (equivariantKernel_apply hσ hσ' Λ (P.proj p) (P.proj q) a₀ b₀ v _ _).symm
  exact congrArg₂ (fun s t => Λ (P.proj p) (P.proj q) v s t)
    (LieGroup.adjoint_mul_apply I a₀ a ξ) (LieGroup.adjoint_mul_apply I b₀ b ζ)

end Gauge.AxelrodSinger

end
