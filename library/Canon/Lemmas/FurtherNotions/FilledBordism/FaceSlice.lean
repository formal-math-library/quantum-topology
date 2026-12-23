import Canon.Lemmas.FurtherNotions.FilledBordism.Faces
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceEdge

/-!
# The slice of a closed cell as the half of a slice of a bordism

## Main results

* `FurtherNotions.IsFace.isHalfSlice`: a 3-manifold that is the slice of a closed cell is the half of a
  slice of the bordism beneath.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace BordismB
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
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {H : Type} [TopologicalSpace H] [ChartedSpace (EuclideanHalfSpace 3) H] [IsManifold (𝓡∂ 3) ∞ H]
  {o : Manifold.Orientation (𝓡∂ 3) H}
  {C : ((filledBord E).obj (1 : ℕ)).Obj}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- A 3-manifold that is the slice of a closed cell is the half of a slice of the bordism whose part
in the half-space is the cell. -/
theorem IsFace.isHalfSlice {r : ℕ} {j : H → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)}
    (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1)).app (op ⦋0⦌) C = p)
    (h : IsFace (positiveFrames hφ C (1 / 2) (1 / 2)) univ (fun v => v.2 3) o j)
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1) 4 4
      (fun i => (loopIndex 3 (zeroIndex 1) i).len) 0}
    (hσ : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0) :
    IsHalfSlice (m := 3) φ σ (height p 0 (1 / 2)) o j := by
  obtain ⟨hj, hinj, hr, hf⟩ := h
  have hF {w : Ambient × (Fin 4 → Ambient)} (hw : w ∈ positiveFrames hφ C (1 / 2) (1 / 2)) :
      w.1.2 3 = height p 0 (1 / 2) ∧ ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := by
    obtain ⟨h₁, h₂⟩ := (mem_positiveFrames_iff hC).1 hw
    exact ⟨le_antisymm h₁.2 h₁.1, h₂⟩
  have hpt {y : (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)} {x : HigherBord.Total (r + 1) 4 0}
      (h : x.toInf = ((extend y).1, (extend y).2, ExtSimplex.vertex 0)) :
      x = (y.1, y.2, ExtSimplex.vertex 0) := Total.toInf_injective h
  refine ⟨hj, hinj, Set.ext fun y => ⟨?_, ?_⟩, fun x => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨-, w, hw, hwx⟩ := hr.subset ⟨x, rfl⟩
    obtain ⟨h3, q, hq⟩ := hF hw
    rw [hwx] at h3 hq
    obtain ⟨⟨⟨⟨y, v⟩, hy, hv⟩, h1⟩, hpos⟩ := hσ.subset (hq 0)
    obtain rfl := hpt (congrArg (fun z => z.1.1) h1)
    exact ⟨⟨hy, h3⟩, hpos.trans_eq (firstCoord_apply (j x).1).symm⟩
  · rintro ⟨⟨hy, hy3⟩, hy0⟩
    obtain ⟨y₀, V, T, hT⟩ := σ.exists_linearEquiv_graphInf
      ⟨_, ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ := hφ.1.surjective y₀
    obtain rfl : (φ q).proj = y₀ := (hφ.2.2.2.1 q).trans hq
    obtain ⟨x, hx⟩ := hr.ge (show extend y ∈ univ ∩ _ from ⟨trivial,
      (extend y, fun i => (T.symm ((φ q).basis i)).1), (mem_positiveFrames_iff hC).2
        ⟨⟨hy3.ge, hy3.le⟩, q, fun i => hσ.ge ⟨(hT _ _).2 ⟨(T.symm ((φ q).basis i)).2,
          congrArg (TotalSpace.mk _) (T.apply_symm_apply _).symm⟩,
            hy0.trans_eq (firstCoord_apply y.1)⟩⟩, rfl⟩)
    exact ⟨x, extendZeroProd_injective _ _ hx⟩
  · obtain ⟨b, ν, hb, hν, hF'⟩ := hf x
    obtain ⟨-, q, hq⟩ := hF hF'
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), ν, q, ?_, hν, fun i => ?_⟩
    · refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)) hb
      simp
    · refine Eq.mp ?_ (hσ.subset (hq i)).1
      simp only [Basis.reindex_apply]
      rfl

end FurtherNotions
