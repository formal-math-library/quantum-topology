import Canon.Lemmas.FurtherNotions.FilledBordism.Boundary
import Canon.Lemmas.FurtherNotions.FilledBordism.Proofs.EveryArrow
import Canon.Lemmas.FurtherNotions.FilledBordism.Segal
import Canon.Lemmas.FurtherNotions.FilledBordism.Triangle

/-!
# Filled cobordisms glue

Two filled cobordisms that meet at a filled surface can be put behind each other.  The union of
their 4-manifolds is the 4-manifold of a filled cobordism, and its class is the composite.

Two arrows between fillings that meet at an object are the short sides of exactly one triangle
(`FurtherNotions.existsUnique_triangle`), and the long side is the union.

## Main results

* `FurtherNotions.FilledCobordism.exists_positiveFrames_eq_union`: **filled cobordisms glue.**
-/

open Bundle CategoryTheory Opposite Limits HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace AdditionalLemmas.PBordSegal
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {N₀ N₁ N₂ : FilledSurface hφ} {f : N₀ ⟶ N₁} {g : N₁ ⟶ N₂}

/-- An arrow without points between two fillings is a filled cobordism, if there are a filled
cobordism without points that starts at the first filling and one that ends at the second. -/
theorem exists_filledCobordism_of_eq_empty (F : FilledCobordism f) (G : FilledCobordism g)
    {c : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₀.cell)
    (ht : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₂.cell)
    (hF : positiveFrames hφ F.cell (1 / 2) (1 / 2) = ∅)
    (hG : positiveFrames hφ G.cell (1 / 2) (1 / 2) = ∅)
    (hc : positiveFrames hφ c (1 / 2) (1 / 2) = ∅) :
    ∃ K : FilledCobordism (N₀ := N₀) (N₁ := N₂) (hoCat.homOfEdge c hs ht), K.cell = c := by
  have empty {N N' : FilledSurface hφ} {h : N ⟶ N'} (H : FilledCobordism h)
      (hH : positiveFrames hφ H.cell (1 / 2) (1 / 2) = ∅) : IsEmpty H.bordism.carrier := by
    refine ⟨fun x => ?_⟩
    have h1 := H.isFace.2.2.1.le ⟨x, rfl⟩
    rw [hH, Set.image_empty] at h1
    exact h1.2
  have := empty F hF
  have := empty G hG
  have : IsEmpty N₀.surface.carrier := ⟨fun x => isEmptyElim (F.bordism.inEnd x)⟩
  have : IsEmpty N₂.surface.carrier := ⟨fun x => isEmptyElim (G.bordism.outEnd x)⟩
  exact ⟨{
    bordism :=
      { carrier := F.bordism.carrier
        orientation := F.bordism.orientation
        inCollar := F.bordism.inCollar
        outCollar := fun x => isEmptyElim x.2
        isLocalDiffeomorph_inCollar := F.bordism.isLocalDiffeomorph_inCollar
        injective_inCollar := F.bordism.injective_inCollar
        preserves_inCollar := F.bordism.preserves_inCollar
        isLocalDiffeomorph_outCollar := fun x => isEmptyElim x.2
        injective_outCollar := fun x => isEmptyElim x.2
        reverses_outCollar := fun x => isEmptyElim x.2
        disjoint_range := Set.disjoint_left.2 fun x => isEmptyElim x
        boundary_eq := Set.ext fun x => isEmptyElim x }
    bounding := F.bounding
    signature := F.signature
    isSignature := F.isSignature
    cell := c
    source := hs
    target := ht
    homOfEdge_eq := rfl
    dim := F.dim
    boundingEmbedding := F.boundingEmbedding
    isWhole := (hF.trans hc.symm) ▸ F.isWhole
    embedding := F.embedding
    isFace := (hF.trans hc.symm) ▸ F.isFace
    embedding_inEnd := isEmptyElim
    embedding_outEnd := isEmptyElim }, rfl⟩

/-- If the two heights of a filled cobordism agree, it has no points. -/
theorem FilledCobordism.positiveFrames_eq_empty (F : FilledCobordism f)
    {q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (hq : (@closedCells.toCell 1 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) F.cell = q)
    (h : height q (Fin.last _) (1 / 2) ≤ height q 0 (1 / 2)) :
    positiveFrames hφ F.cell (1 / 2) (1 / 2) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨w, -⟩ := F.isWhole.2.2.2.1.ge ⟨z, hz, rfl⟩
  exact (IsWhole.height_lt hq F.isWhole (by norm_num) (by norm_num) w).not_ge h

/-- The long side of a triangle is a filled cobordism if its short sides are. -/
theorem exists_filledCobordism_of_triangle (F : FilledCobordism f) (G : FilledCobordism g)
    {T : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌}
    (hF : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 2).op).app (op ⦋0⦌) T =
      F.cell)
    (hG : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) T =
      G.cell) {c : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    (hc : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) T = c)
    (hs : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₀.cell)
    (ht : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₂.cell) :
    ∃ K : FilledCobordism (N₀ := N₀) (N₁ := N₂) (hoCat.homOfEdge c hs ht), K.cell = c := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))).app (op ⦋0⦌) T = p := ⟨_, rfl⟩
  have side (i : Fin 3) {b : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
      (hb : (((filledBord E).obj (1 : ℕ)).zeroSlice.map
        (SimplexCategory.δ i).op).app (op ⦋0⦌) T = b) : ∃ q,
      (@closedCells.toCell 1 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) b = q ∧
      ∀ v : Fin 2, height q v (1 / 2) = height p (i.succAbove v) (1 / 2) := by
    subst hb
    obtain ⟨q, hq⟩ : ∃ q, (closedCells.toCell 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
          ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ i).op).app (op ⦋0⦌) T) =
            q := ⟨_, rfl⟩
    refine ⟨q, hq, fun v => ?_⟩
    have h := (mem_side_iff hp i hq).1 v
    unfold height
    rw [h.1, h.2]
  obtain ⟨q, hq, hqv⟩ := side 1 hc
  by_cases hlt : height q 0 (1 / 2) < height q (Fin.last _) (1 / 2)
  · exact exists_filledCobordism_cell_eq hq hs ht hlt
  -- otherwise all heights agree, and there are no points
  have hle {i j : Fin 3} (h : i ≤ j) : height p i (1 / 2) ≤ height p j (1 / 2) := by
    have ha := (p.1.1 3).a_mono i j h (ExtSimplex.vertex 0)
    have hb := (p.1.1 3).b_mono i j h (ExtSimplex.vertex 0)
    unfold height
    linarith
  have h20 : height p 2 (1 / 2) ≤ height p 0 (1 / 2) :=
    (hqv 1).symm.trans_le ((not_lt.1 hlt).trans_eq (hqv 0))
  obtain ⟨q₁, hq₁, hv₁⟩ := side 2 hF
  obtain ⟨q₂, hq₂, hv₂⟩ := side 0 hG
  have h1 := F.positiveFrames_eq_empty hq₁ ((hv₁ 1).trans_le
    (((hle (Fin.le_last _)).trans h20).trans_eq (hv₁ 0).symm))
  have h2 := G.positiveFrames_eq_empty hq₂ ((hv₂ 1).trans_le
    ((h20.trans (hle (Fin.zero_le _))).trans_eq (hv₂ 0).symm))
  refine exists_filledCobordism_of_eq_empty F G hs ht h1 h2 ?_
  have h3 := positiveFrames_map_δ_one (hφ := hφ) T
  rw [hc, hF, hG] at h3
  exact h3.trans (by rw [h1, h2, Set.empty_union])

/-- **Filled cobordisms glue.**  Let `F` and `G` be filled cobordisms that meet at a filled surface.
The union of their 4-manifolds is the 4-manifold of a filled cobordism, and its class is the
composite of their classes. -/
theorem FilledCobordism.exists_positiveFrames_eq_union (F : FilledCobordism f)
    (G : FilledCobordism g) : ∃ K : FilledCobordism (f ≫ g),
      positiveFrames hφ K.cell (1 / 2) (1 / 2) =
        positiveFrames hφ F.cell (1 / 2) (1 / 2) ∪ positiveFrames hφ G.cell (1 / 2) (1 / 2) := by
  obtain ⟨T, ⟨hF, hG⟩, -⟩ := existsUnique_triangle (F.target.trans G.source.symm)
  obtain ⟨c, hc⟩ : ∃ c, (((filledBord E).obj (1 : ℕ)).zeroSlice.map
    (SimplexCategory.δ 1).op).app (op ⦋0⦌) T = c := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := exists_filledCobordism_of_triangle F G hF hG hc
    ((congrArg (edgeSource _) hc).symm.trans ((edgeSource_δ _ T 1).trans
      ((edgeSource_δ _ T 2).symm.trans ((congrArg (edgeSource _) hF).trans F.source))))
    ((congrArg (edgeTarget _) hc).symm.trans ((edgeTarget_δ _ T 1).trans
      ((edgeTarget_δ _ T 0).symm.trans ((congrArg (edgeTarget _) hG).trans G.target))))
  obtain ⟨e, hU⟩ := FilledCobordism.comp_eq_of_triangle F G K T hF hG (hc.trans hK.symm)
  exact e ▸ ⟨K, hU⟩

end FurtherNotions
