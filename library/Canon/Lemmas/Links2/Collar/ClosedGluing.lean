/-
The closed oriented manifold glued from the interiors of two compact oriented manifolds.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Links2.Collar.GluedSpace
import Canon.Published2.Collar.BoundaryCollar

/-!
# Gluing two compact manifolds to a closed manifold

The interiors of two compact oriented manifolds, with collars of their boundaries `F` and `G`, are
glued by an orientation-reversing diffeomorphism of `F` onto `G` to a closed oriented manifold.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Collar

variable {E₁ H₁ E₂ H₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J₂ ∞ G]
  {oF : Manifold.Orientation J₁ F} {oG : Manifold.Orientation J₂ G}

/-- **Gluing to a closed manifold.**  Two compact oriented manifolds, given by their interiors and
collars of their boundaries, are glued by an orientation-reversing diffeomorphism of the boundaries
to a closed oriented manifold. -/
theorem exists_isOrientedGluing {n : ℕ} {A B : Type} [TopologicalSpace A] [T2Space A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A] [TopologicalSpace B]
    [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    {oA : Manifold.Orientation (𝓡 n) A} {oB : Manifold.Orientation (𝓡 n) B} {a : F × ℝ → A}
    {b : G × ℝ → B} (ha : IsBoundaryCollar oF oA a) (hb : IsBoundaryCollar oG oB b)
    {φ : F ≃ₘ^∞⟮J₁, J₂⟯ G} (hφ : oF.Reverses oG φ) :
    ∃ (M : BordismB.ClosedOrientedManifold n) (i : A → M.carrier) (j : B → M.carrier),
      IsOrientedGluing oA oB M.orientation a b φ i j := by
  obtain ⟨cs, hm, h⟩ := exists_isGluing (isCollarOfEnd_iff.1 ha.1).1 (isCollarOfEnd_iff.1 hb.1).1 φ
  obtain ⟨oM, hM, -⟩ := h.existsUnique_orientation (isCollarOfEnd_iff.1 ha.1).2
    (isCollarOfEnd_iff.1 hb.1).2 hφ
  have ht := h.t2Space
  have hc := h.compactSpace_iff.2 ⟨ha.2, hb.2⟩
  exact ⟨⟨_, oM⟩, _, _, hM⟩

end Published2.Collar
