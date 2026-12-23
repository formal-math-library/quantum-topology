import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bases and spans of `R^κ` under a ring homomorphism

A ring homomorphism `φ : R →+* S`, applied to the coordinates of vectors, takes a basis of `R^κ` to
a basis of `S^κ`, and the submodule that is spanned by the image of a span is spanned by the image
of the generators. It takes a matrix that maps one submodule into another to a matrix with this
property for the submodules that the images span.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R S : Type*} [CommRing R] [CommRing S] {κ : Type*} (φ : R →+* S)

/-- A basis of `R^κ`, taken entry by entry along a ring homomorphism `R →+* S`, is a basis of
`S^κ`. -/
theorem exists_basis_comp {ι : Type*} [Finite ι] [Finite κ] (b : Module.Basis ι R (κ → R)) :
    ∃ b' : Module.Basis ι S (κ → S), ∀ j, b' j = φ ∘ b j := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let P := (Pi.basisFun R κ).toMatrix b
  let Q := b.toMatrix (Pi.basisFun R κ)
  have hPQ : P.map φ * Q.map φ = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]; simp
  have hQP : Q.map φ * P.map φ = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]; simp
  refine ⟨Module.Basis.ofEquivFun (Matrix.toLin'OfInv hPQ hQP), fun j => funext fun a => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  simp [Matrix.toLin'OfInv, P, Module.Basis.toMatrix_apply]

/-- The image of a span and the image of its generators span the same submodule of `S^κ`. -/
theorem span_comp_image_span (s : Set (κ → R)) :
    Submodule.span S ((φ ∘ ·) '' (Submodule.span R s : Set (κ → R))) =
      Submodule.span S ((φ ∘ ·) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨v, hv, rfl⟩
  change φ ∘ v ∈ _
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
  | zero => rw [show φ ∘ (0 : κ → R) = 0 from funext fun _ => map_zero φ]; exact zero_mem _
  | add v w _ _ hv hw =>
    rw [show φ ∘ (v + w) = φ ∘ v + φ ∘ w from funext fun _ => map_add φ _ _]
    exact add_mem hv hw
  | smul c v _ hv =>
    rw [show φ ∘ (c • v) = φ c • φ ∘ v from funext fun _ => map_mul φ _ _]
    exact Submodule.smul_mem _ _ hv

/-- If a matrix maps one submodule into another, then its image under a ring homomorphism does so
with the submodules that are spanned by the images. -/
theorem mulVec_mem_span_comp_image {ι : Type*} [Fintype ι] {A : Matrix κ ι R}
    {P : Submodule R (ι → R)} {Q : Submodule R (κ → R)} (h : ∀ v ∈ P, A.mulVec v ∈ Q) {v : ι → S}
    (hv : v ∈ Submodule.span S ((φ ∘ ·) '' (P : Set (ι → R)))) :
    (A.map φ).mulVec v ∈ Submodule.span S ((φ ∘ ·) '' (Q : Set (κ → R))) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    exact Submodule.subset_span ⟨_, h v hv, funext (RingHom.map_mulVec φ _ _)⟩
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact add_mem hv hw
  | smul c v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hv

end ComparisonTheorems.GeometricCanonicalBasis
