/-
Meyer's signature of two symplectic matrices is minus a signature of surface bundles.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Formula

/-!
# Meyer's signature of matrices and surface bundles

Meyer introduced the signature `Matrix.meyerSignature A B` of two symplectic matrices as the
contribution of a pair of pants to the signature of a surface bundle.  This file states his formula
for the matrices themselves.

## Main results

* `FurtherNotions.PantsBundle.IsPantsBundle.isSignature_meyerSignature`: a surface bundle over the pair
  of pants whose monodromies act by `A` and `B` on the first homology of the fibre has the signature
  `-τ(A, B)`.
-/

open scoped Manifold ContDiff

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [Nonempty F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
  {oF : Manifold.Orientation (𝓡 2) F} {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants} {g : ℕ}

/-- **Meyer's signature of two symplectic matrices is minus the signature of surface bundles over
the pair of pants**: those whose monodromies act by these matrices on the first homology of the
fibre, in a symplectic basis. -/
theorem IsPantsBundle.isSignature_meyerSignature
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hb : Surface.IsSymplecticBasis oF b) {f h : Surface.homeoGroup oF (∅ : Set F)}
    (H : IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F)) {A B : Matrix.symplecticGroup (Fin g) ℝ}
    (hA : (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      Surface.realHomologyMatrix oF b (Surface.HomeoMod.mk f))
    (hB : (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      Surface.realHomologyMatrix oF b (Surface.HomeoMod.mk h)) :
    Manifold.IsSignature 1 oE (-Matrix.meyerSignature A B) := by
  have h1 := IsPantsBundle.isSignature f h H hb
  have h2 : Surface.HomeoMod.homologySignature oF b (Surface.HomeoMod.mk f, Surface.HomeoMod.mk h) =
      Matrix.meyerSignature A B := by
    rw [Surface.HomeoMod.homologySignature, dif_pos ⟨hA ▸ A.2, hB ▸ B.2⟩]
    congr 1 <;> exact Subtype.ext (Eq.symm ‹_›)
  rwa [h2] at h1

end FurtherNotions.PantsBundle
