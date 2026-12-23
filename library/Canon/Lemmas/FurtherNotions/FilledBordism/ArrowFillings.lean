import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.ArrowEnds
import Canon.Lemmas.FurtherNotions.FilledBordism.Faces

/-!
# The fillings at the ends of an arrow

An arrow between closed 3-morphisms starts at one filled surface and ends at another.  The fillings
of these are faces of the 4-manifold of the arrow.

## Main results

* `FurtherNotions.mem_end_iff`: an end of an arrow is the part of the arrow over an interval.
* `FurtherNotions.FilledSurface.isFace_end`: **the fillings are faces of the 4-manifold of an arrow.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- The cell under an object of closed cells, as a point of level `0`. -/
theorem toCell_objZero {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)}
    (x : (closedCells k (n := 1) A).Obj) :
    (closedCells.toCell k (n := 1) A ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌)
        ((closedCells k (n := 1) A).objZero x) =
      ((A.obj (1 : ℕ)).map (loopIndexMap k (toZero
        ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op).app (op ⦋0⦌)
          ((closedCells.toCell k (n := 1) A (zeroIndex 1)).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x) (BraidedDualizability.FFT.relLooping_toCell_naturality k
    (n := 1) (A.map (SegalGamma.unitHom (1 : ℕ))) (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))

section Ends

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {c : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice _⦋1⦌) _⦋0⦌}
  {p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
  {x : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj}
  {p₀ : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- An end of an arrow between closed 3-morphisms is the part of the arrow over an interval. -/
theorem mem_end_iff
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p)
    (hp₀ : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4) (zeroIndex 1)).app (op ⦋0⦌)
      x = p₀) (v : Fin 2)
    (hv : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) c =
        (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x) :
    ((p₀.1.1 3).a 0 = (p.1.1 3).a v ∧ (p₀.1.1 3).b 0 = (p.1.1 3).b v) ∧
      ∀ z, z ∈ p₀.1.2 0 ↔ z ∈ p.1.2 0 ∧ z.1.1.2.1 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
        ((p.1.1 3).b v (ExtSimplex.vertex 0)) := by
  subst hp₀
  have h := (map_indexMap_toCell hp _).trans ((congrArg ((closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma F E n 4) ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌)) hv).trans
      (toCell_objZero x))
  generalize (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4) (zeroIndex 1)).app (op ⦋0⦌)
    x = p₀ at h ⊢
  have h' : StableBdryTuple.reindex (fun i => (ClosedCells.indexMap 3
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) i).toOrderHom) p = StableBdryTuple.reindex (fun i =>
        (loopIndexMap 3 (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) i).toOrderHom) p₀ := h
  refine ⟨⟨(congrArg (fun q => (q.1.1 3).a 0) h').symm,
    (congrArg (fun q => (q.1.1 3).b 0) h').symm⟩, fun z => ?_⟩
  have hG := Set.ext_iff.1 (congrArg (fun q => q.1.2 0) h') z
  rw [Subsingleton.elim (ExtSimplex.vertex 0) z.1.1.2.2]
  constructor
  · intro hz
    have hb := p₀.subset_box 0 hz
    have h1 := hG.2 ⟨hz, fun i => by
      fin_cases i
      · exact hb 0
      · exact hb 1
      · exact hb 2
      · exact hb 3⟩
    exact ⟨h1.1, h1.2 3⟩
  · rintro ⟨hz, hz3⟩
    refine (hG.1 ⟨hz, fun i => ?_⟩).1
    have hb := p.subset_box 0 hz
    fin_cases i
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · exact hz3

end Ends

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {c : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}

/-- The slice at an end of an arrow is a slice of the arrow. -/
theorem mem_positiveFrames_end_iff
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p) (v : Fin 2)
    {x : ((filledBord E).obj (1 : ℕ)).Obj} (hv : (((filledBord E).obj (1 : ℕ)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) c =
        ((filledBord E).obj (1 : ℕ)).objZero x) {w : Ambient × (Fin 4 → Ambient)} :
    w ∈ positiveFrames hφ x (1 / 2) (1 / 2) ↔
      w ∈ positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) c (1 / 2) (1 / 2) ∧
        w.1.2 3 = height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p v (1 / 2) := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1)).app (op ⦋0⦌) x = p₀ :=
      ⟨_, rfl⟩
  obtain ⟨⟨ha, hb⟩, hmem⟩ := mem_end_iff hp hp₀ v hv
  have hh : height p₀ 0 (1 / 2) =
      height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p v (1 / 2) := by
    unfold height
    rw [ha, hb]
  have h1 := (p.1.1 3).a_mono 0 v (Fin.zero_le (n := 2) v) (ExtSimplex.vertex 0)
  have h2 := (p.1.1 3).b_mono 0 v (Fin.zero_le (n := 2) v) (ExtSimplex.vertex 0)
  have h3 := (p.1.1 3).a_mono v (Fin.last _) (Fin.le_last (n := 1) v) (ExtSimplex.vertex 0)
  have h4 := (p.1.1 3).b_mono v (Fin.last _) (Fin.le_last (n := 1) v) (ExtSimplex.vertex 0)
  have hlt := (p.1.1 3).lt v (ExtSimplex.vertex 0)
  rw [mem_positiveFrames_iff hp₀, mem_positiveFrames_iff hp]
  constructor
  · rintro ⟨hw, q, hq⟩
    have hw' := (le_antisymm hw.2 hw.1).trans hh
    have hm {a a' b b' : ℝ} (h : a ≤ a') (h' : b ≤ b') :
        (1 - 1 / 2) * a + 1 / 2 * b ≤ (1 - 1 / 2) * a' + 1 / 2 * b' := by linarith
    exact ⟨⟨hw' ▸ ⟨hm h1 h2, hm h3 h4⟩, q, fun i => ((hmem _).1 (hq i)).1⟩, hw'⟩
  · rintro ⟨⟨-, q, hq⟩, hw⟩
    have h3 : w.1.2 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
        ((p.1.1 3).b v (ExtSimplex.vertex 0)) := by
      rw [hw]
      unfold height
      constructor <;> linarith
    exact ⟨⟨(hw.trans hh.symm).ge, (hw.trans hh.symm).le⟩, q, fun i => (hmem _).2 ⟨hq i, h3⟩⟩

/-- **The filling at an end of an arrow is a face of the 4-manifold of the arrow.** -/
theorem FilledSurface.isFace_end (N : FilledSurface hφ)
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p) (v : Fin 2)
    (hv : (((filledBord E).obj (1 : ℕ)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) c =
        ((filledBord E).obj (1 : ℕ)).objZero N.cell) :
    IsFace (positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) c (1 / 2) (1 / 2))
      {y | y.2 3 = height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p v (1 / 2)}
        (fun v => v.2 3) N.filling.orientation N.embedding := by
  obtain ⟨hj, hinj, hr, hf⟩ := N.isFace
  refine ⟨hj, hinj, hr.trans (Set.ext fun y => ⟨?_, ?_⟩), fun x => ?_⟩
  · rintro ⟨-, w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_positiveFrames_end_iff hp v hv).1 hw
    exact ⟨h2, w, h1, rfl⟩
  · rintro ⟨hy, w, hw, rfl⟩
    exact ⟨trivial, w, (mem_positiveFrames_end_iff hp v hv).2 ⟨hw, hy⟩, rfl⟩
  · obtain ⟨b, ν, hb, hν, hF⟩ := hf x
    exact ⟨b, ν, hb, hν, ((mem_positiveFrames_end_iff hp v hv).1 hF).1⟩

end FurtherNotions
