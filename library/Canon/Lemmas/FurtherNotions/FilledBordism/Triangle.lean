import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.FurtherNotions.FilledBordism.ArrowFillings

/-!
# Composition of filled cobordisms is gluing

The relations between the morphisms of filled surfaces come from triangles.  A triangle is a
4-manifold with coloured boundary that is cut at three heights: its long side is the whole, its
short sides are the parts below and above the height in the middle.

## Main results

* `FurtherNotions.positiveFrames_map_δ_one`: the 4-manifold of the long side of a triangle is the union
  of those of its short sides.
* `FurtherNotions.FilledCobordism.comp_eq_of_triangle`: **the class of a filled cobordism that is cut in
  two is the composite of the classes of the parts.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Sides

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {T : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice _⦋2⦌) _⦋0⦌}
  {p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋2⦌))) _⦋0⦌}
  {q : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}

/-- A side of a triangle is the part of the triangle over two of the intervals. -/
theorem mem_side_iff
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))).app (op ⦋0⦌) T = p) (i : Fin 3)
    (hq : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
        (((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice.map
          (SimplexCategory.δ i).op).app (op ⦋0⦌) T) = q) :
    (∀ v : Fin 2, (q.1.1 3).a v = (p.1.1 3).a (i.succAbove v) ∧
      (q.1.1 3).b v = (p.1.1 3).b (i.succAbove v)) ∧
    ∀ z, z ∈ q.1.2 0 ↔ z ∈ p.1.2 0 ∧ z.1.1.2.1 3 ∈
      Ioo ((p.1.1 3).a (i.succAbove 0) (ExtSimplex.vertex 0))
        ((p.1.1 3).b (i.succAbove 1) (ExtSimplex.vertex 0)) := by
  have h : StableBdryTuple.reindex (fun j =>
      (ClosedCells.indexMap 3 (SimplexCategory.δ i) j).toOrderHom) p = q :=
    (map_indexMap_toCell hp (SimplexCategory.δ i)).trans hq
  clear hp hq
  subst h
  refine ⟨fun v => ⟨rfl, rfl⟩, fun z => ?_⟩
  rw [Subsingleton.elim (ExtSimplex.vertex 0) z.1.1.2.2]
  refine and_congr_right fun hz => ⟨fun h => h 3, fun h j => ?_⟩
  have hb := p.subset_box 0 hz
  fin_cases j
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · exact h

end Sides

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- **A triangle is a gluing**: the oriented 4-manifold of its long side is the union of those of
its short sides. -/
theorem positiveFrames_map_δ_one (T : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌) :
    positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) T)
        (1 / 2) (1 / 2) =
      positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
          ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 2).op).app (op ⦋0⦌) T)
          (1 / 2) (1 / 2) ∪
        positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
          ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) T)
          (1 / 2) (1 / 2) := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))).app (op ⦋0⦌) T = p := ⟨_, rfl⟩
  have key (i : Fin 3) (w : Ambient × (Fin 4 → Ambient)) :
      w ∈ positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ i).op).app (op ⦋0⦌) T)
        (1 / 2) (1 / 2) ↔
      w.1.2 3 ∈ Icc (height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p (i.succAbove 0) (1 / 2))
        (height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p (i.succAbove 1) (1 / 2)) ∧
      ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := by
    obtain ⟨q, hq⟩ : ∃ q, (closedCells.toCell 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
          ((((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ i).op).app (op ⦋0⦌) T) =
            q := ⟨_, rfl⟩
    obtain ⟨hab, hmem⟩ := mem_side_iff hp i hq
    have hh (v : Fin 2) : height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q v (1 / 2) =
        height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p (i.succAbove v) (1 / 2) := by
      unfold height
      rw [(hab v).1, (hab v).2]
    have h0 := (p.1.1 3).lt (i.succAbove 0) (ExtSimplex.vertex 0)
    have h1 := (p.1.1 3).lt (i.succAbove 1) (ExtSimplex.vertex 0)
    have hI : Icc (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q 0 (1 / 2))
        (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q (Fin.last _) (1 / 2)) =
          Icc (height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p (i.succAbove 0) (1 / 2))
            (height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p (i.succAbove 1) (1 / 2)) :=
      congrArg₂ Icc (hh 0) (hh 1)
    rw [mem_positiveFrames_iff hq, hI]
    refine and_congr_right fun hw => exists_congr fun r => forall_congr' fun j =>
      (hmem _).trans (and_iff_left ?_)
    unfold height at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hle {i j : Fin 3} (h : i ≤ j) :
      height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p i (1 / 2) ≤
        height (K := (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) p j (1 / 2) := by
    have ha := (p.1.1 3).a_mono i j h (ExtSimplex.vertex 0)
    have hb := (p.1.1 3).b_mono i j h (ExtSimplex.vertex 0)
    unfold height
    linarith
  refine Set.ext fun w => (key 1 w).trans (Iff.trans ?_ (or_congr (key 2 w) (key 0 w)).symm)
  refine Iff.trans (and_congr_left' ?_) or_and_right
  exact (Set.ext_iff.1 (Icc_union_Icc_eq_Icc (hle (by decide)) (hle (by decide))) _).symm

variable {N₀ N₁ N₂ : FilledSurface hφ} {f : N₀ ⟶ N₁} {g : N₁ ⟶ N₂} {h : N₀ ⟶ N₂}

/-- **Composition is gluing.**  If a filled cobordism is cut into two at a height, its class is the
composite of the classes of the parts, and its 4-manifold is the union of theirs. -/
theorem FilledCobordism.comp_eq_of_triangle (F : FilledCobordism f) (G : FilledCobordism g)
    (K : FilledCobordism h) (T : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌)
    (hF : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 2).op).app (op ⦋0⦌) T =
      F.cell)
    (hG : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) T =
      G.cell)
    (hK : (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) T =
      K.cell) :
    f ≫ g = h ∧ positiveFrames hφ K.cell (1 / 2) (1 / 2) =
      positiveFrames hφ F.cell (1 / 2) (1 / 2) ∪ positiveFrames hφ G.cell (1 / 2) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · have hx : triangleVertex ((filledBord E).obj (1 : ℕ)).zeroSlice T 0 =
        ((filledBord E).obj (1 : ℕ)).objZero N₀.cell :=
      (edgeSource_δ _ T 2).symm.trans ((congrArg (edgeSource _) hF).trans F.source)
    have hy : triangleVertex ((filledBord E).obj (1 : ℕ)).zeroSlice T 1 =
        ((filledBord E).obj (1 : ℕ)).objZero N₁.cell :=
      (edgeTarget_δ _ T 2).symm.trans ((congrArg (edgeTarget _) hF).trans F.target)
    have hz : triangleVertex ((filledBord E).obj (1 : ℕ)).zeroSlice T 2 =
        ((filledBord E).obj (1 : ℕ)).objZero N₂.cell :=
      (edgeTarget_δ _ T 0).symm.trans ((congrArg (edgeTarget _) hG).trans G.target)
    refine Eq.trans ?_ ((hoCat.homOfEdge_comp_of_triangle _ T hx hy hz).trans
      ((hoCat.homOfEdge_congr _ hK _ _ K.source K.target).trans K.homOfEdge_eq))
    exact (congrArg₂ (CategoryStruct.comp (obj := hoCat ((filledBord E).obj (1 : ℕ))))
      ((hoCat.homOfEdge_congr _ hF _ _ F.source F.target).trans F.homOfEdge_eq)
      ((hoCat.homOfEdge_congr _ hG _ _ G.source G.target).trans G.homOfEdge_eq)).symm
  · rw [← hF, ← hG, ← hK]
    exact positiveFrames_map_δ_one T

end FurtherNotions
