/-
The state space of the prism over a triangulated manifold for two families of bases.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.BasisChange
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Bases on the prism over a triangulated manifold

The prism over a triangulation of class `C¹` of a compact oriented three-manifold has at most two
4-simplices on each tetrahedron, so the dimension of the Crane–Yetter state space on it is the
same for all bases of the fusion spaces.

* `LatticeConjectures.finrank_stateSpace_prism_eq_of_bases`
-/

open CategoryTheory MonoidalCategory TensorCat TriangulationB
open scoped Manifold

namespace LatticeConjectures

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a premodular category over `ℂ` the simple objects have the scalars as endomorphisms. -/
theorem finrank_end_of_isPremodular (hC : IsPremodular ℂ θ) (X : C) [Simple X] :
    Module.finrank ℂ (X ⟶ X) = 1 := by
  have := hC.1
  have := IsLocallyFinite.hasKernels ℂ C
  have := hC.1.finite_hom X X
  exact finrank_endomorphism_simple_eq_one ℂ X

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]

/-- **Bases on the prism.** On the prism over a triangulation of class `C¹` of a compact oriented
three-manifold the dimension of the state space does not depend on the bases. -/
theorem finrank_stateSpace_prism_eq_of_bases (hC : IsPremodular ℂ θ) {τ : TriangulationB Y}
    (hτ : τ.IsOfClass (𝓡 3) 1) (o : Manifold.Orientation (𝓡 3) Y) {I : Type*} [Finite I]
    {S : I → C} (hl : CraneYetter.IsSimpleLabelling ℂ θ S) {ι ι' : I → I → I → I →
        Type*} [∀ a b c d, Finite (ι a b c d)]
    [∀ a b c d, Finite (ι' a b c d)]
    (B : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    {oτ : τ.Orientation 3} (ε : τ.prism.Orientation oτ) :
    Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl B τ.prism ε) =
      Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl B' τ.prism ε) :=
  finrank_stateSpace_eq_of_bases hC (finrank_end_of_isPremodular hC) B B' τ.prism ε
    (natCard_cofaces_prism_le_two τ (fun _ hs => card_le_of_chartedSpace τ hs)
      (natCard_cofaces_le_two_of_isOfClass hτ o)) hl

end LatticeConjectures
