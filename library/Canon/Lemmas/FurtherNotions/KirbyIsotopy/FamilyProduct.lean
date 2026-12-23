/-
A smooth family of diffeomorphisms is a diffeomorphism of the product with the line of times.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Families of diffeomorphisms as diffeomorphisms of a product

## Main results

* `FurtherNotions.KirbyIsotopy.exists_diffeomorph_prod`: a smooth family of diffeomorphisms of a
  manifold without boundary is a diffeomorphism of the product of the line of times with the
  manifold.
-/

open scoped Manifold ContDiff

open Set Manifold

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A smooth family of diffeomorphisms of a manifold without boundary is a diffeomorphism of the
product of the line of times with the manifold. -/
theorem exists_diffeomorph_prod (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2) :
    ∃ Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M), ∀ p, Φ p = (p.1, ψ p.1 p.2) :=
  ⟨{ toFun := fun p => (p.1, ψ p.1 p.2)
     invFun := fun p => (p.1, (ψ p.1).symm p.2)
     left_inv := fun p => by simp
     right_inv := fun p => by simp
     contMDiff_toFun := contMDiff_fst.prodMk hψ
     contMDiff_invFun := contMDiff_fst.prodMk fun _ =>
       contMDiffAt_symm_family hψ BoundarylessManifold.isInteriorPoint }, fun _ => rfl⟩

end FurtherNotions.KirbyIsotopy
