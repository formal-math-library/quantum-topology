import Canon.Lemmas.FurtherNotions.FilledBordism.Faces
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabSignature

/-!
# The 4-manifold between two slices of a slab
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory}
  {C : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌}
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ} {u : N → Fin r → ℝ} {a b s t : ℝ}

/-- The part of a slab between two heights is a compact manifold with corners of signature zero. -/
theorem IsSlab.exists_isWhole
    (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) C = p) (h : IsSlab (n := 3) φ (p.1.2 0) o u a b)
    (hac : a < height p 0 s) (hcd : height p 0 s < height p (Fin.last _) t)
    (hdb : height p (Fin.last _) t < b) :
    ∃ (W : Bordism.CornerPiece) (j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)),
      IsWhole (positiveFrames hφ C s t) W j ∧ Manifold.IsSignature 1 W.orientation 0 := by
  subst hC
  obtain ⟨W, j, hW, hj, hinj, hrange, hframe, hsign⟩ := h.exists_cornerPiece hac hcd hdb
  have hval : ∀ x y, Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) = y →
      extend (j x) = (y.1, y.2.1) := fun x y h =>
    congrArg (fun y : TotalInf 4 0 => (y.1, y.2.1)) h
  refine ⟨W, j, ⟨hW, hj, hinj, Subset.antisymm ?_ ?_, fun x => ?_⟩, hsign 1 rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨e, hW, -, q, hq⟩ := hframe x
    exact ⟨(extend (j x), _), ⟨(hrange.subset ⟨x, rfl⟩).2, q, hq⟩, rfl⟩
  · rintro _ ⟨w, ⟨hw, q, hq⟩, rfl⟩
    obtain ⟨x, hx⟩ := hrange.ge ⟨⟨_, hq 0, rfl⟩, hw⟩
    exact ⟨x, hval x _ hx⟩
  · obtain ⟨e, hW, he, q, hq⟩ := hframe x
    exact ⟨e, hW, he, (hrange.subset ⟨x, rfl⟩).2, q, hq⟩

end FurtherNotions
