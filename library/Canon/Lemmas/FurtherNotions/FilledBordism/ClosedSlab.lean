import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.FurtherNotions.ClosedCells
import Canon.Lemmas.FurtherNotions.FilledBordism.Intervals
import Canon.Lemmas.FurtherNotions.FilledBordism.Slab

/-!
# Slabs as closed cells

A compact 3-manifold with boundary times an interval is a closed cell of the bordisms with coloured
boundary, with any number of cuts in the last direction.

## Main results

* `FurtherNotions.exists_isSlab_slabIntervals`: the cell exists.
* `FurtherNotions.IsSlab.hasUnitFaces`: it is closed.
* `FurtherNotions.IsSlab.map`: its faces are the parts of the slab between two cuts.
* `FurtherNotions.ClosedCells.map_const_cell`: the ends of an arrow given by a closed cell.
-/

open Bundle Module Set Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

section Cells

universe w

variable {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}

/-- An end of the arrow given by a closed cell is the object given by the face there. -/
theorem ClosedCells.map_const_cell {q : ((A.obj (1 : ℕ)).obj (op (index k ⦋1⦌))) _⦋0⦌}
    (h : IsClosed k A q) (ψ : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :
    ((space k A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((ψ 0).toOrderHom 0)).op).app (op ⦋0⦌)
        (cell h) =
      (closedCells k (n := 1) A).objZero (obj (hasUnitFaces_map ψ h)) := by
  rw [objZero_obj, map_cell]
  refine cell_congr _ _ ?_
  have e : (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ ((ψ 0).toOrderHom 0),
      𝟙 (zeroIndex 0)) : ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex 0)) = toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ ψ := by
    funext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl
  have h1 := congrArg (fun f => ((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌) q)
    ((congrArg (loopIndexMap k) e).trans (loopIndexMap_comp k _ _))
  exact h1.trans (congrArg (fun t => t.app (op ⦋0⦌) q) ((A.obj (1 : ℕ)).map_comp
    (loopIndexMap k ψ).op (loopIndexMap k (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op))

end Cells

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {o : Manifold.Orientation (𝓡∂ 3) W} {r : ℕ} {u : W → Fin r → ℝ}
  {φ : Q → OrthonormalFrameB 4 E} {a b : ℝ}

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E] in
/-- A slab that lies strictly between its intervals in the first three directions has no points on
its faces there. -/
theorem IsSlab.face_eq_empty {k k' : Fin 4 → ℕ}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0)} (h : IsSlab (n := 3) φ G o u a b)
    {I : ∀ i, IntSimplex (k i) 0}
    (hcut : ∀ (i : Fin 3) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {i : Fin 4} (hi : (i : ℕ) < 3)
    (hg : ∀ s t, g i s = g i t) :
    G ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)} = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨y, -, hy⟩ := h.support_eq.subset ⟨z, hz.1, rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i' : Fin 3, i'.castSucc = i := ⟨⟨i, hi⟩, rfl⟩
  have hbox := hz.2 i.castSucc
  have h0 : z.1.1.2.1 i.castSucc = 0 :=
    (congrArg (fun y : TotalInf 4 0 => y.2.1 i.castSucc) hy).symm.trans
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Fin.castSucc_lt_last i).ne y.1)
  have hs : z.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  rw [h0, hs] at hbox
  refine hcut i (g i.castSucc 0) hbox.1.le (hbox.2.le.trans_eq ?_)
  exact congrArg (fun t => (I i.castSucc).b t (ExtSimplex.vertex 0)) (hg _ _)

/-- Such a slab is a closed cell. -/
theorem IsSlab.hasUnitFaces {K : Fin 1 → SimplexCategory}
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K))) _⦋0⦌} (h : IsSlab (n := 3) φ (p.1.2 0) o u a b)
    (hcut : ∀ (i : Fin 3) t, (p.1.1 i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (p.1.1 i.castSucc).b t (ExtSimplex.vertex 0)) :
    closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) K
      p :=
  closedCells.hasUnitFaces_of_haveSameFaces 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) K p _
    (PBordStrBdryGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 4)) E 4 3 K p
      fun _ ψ _ hi hψ => h.face_eq_empty hcut (fun i => (ψ i).toOrderHom) hi hψ)

/-- The image of a slab under a map in the last direction is the part over the intervals that the
map selects. -/
theorem IsSlab.map {K K' : Fin 1 → SimplexCategory} (ψ : K ⟶ K')
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K'))) _⦋0⦌} (h : IsSlab (n := 3) φ (p.1.2 0) o u a b)
    (hI : ∀ i : Fin 3, (p.1.1 i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (p.1.1 i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (ha : a ≤ (p.1.1 3).a ((ψ 0).toOrderHom 0) (ExtSimplex.vertex 0))
    (hb : (p.1.1 3).b ((ψ 0).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0) ≤ b) :
    IsSlab (n := 3) φ (((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
      (loopIndexMap 3 ψ).op).app (op ⦋0⦌) p).1.2 0) o u
        ((p.1.1 3).a ((ψ 0).toOrderHom 0) (ExtSimplex.vertex 0))
        ((p.1.1 3).b ((ψ 0).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0)) := by
  refine h.mono ha hb inter_subset_left fun z hz => ?_
  obtain ⟨y, -, hy⟩ := h.support_eq.subset ⟨z, hz, rfl⟩
  have h0 : ∀ i : Fin 3, z.1.1.2.1 i.castSucc = 0 := fun i =>
    (congrArg (fun y : TotalInf 4 0 => y.2.1 i.castSucc) hy).symm.trans
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Fin.castSucc_lt_last i).ne y.1)
  have hs : z.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  constructor
  · intro hz'
    have h3 := hz'.2 3
    rw [hs] at h3
    exact h3
  · intro ht
    refine ⟨hz, fun i => ?_⟩
    rw [hs]
    induction i using Fin.lastCases with
    | last => exact ht
    | cast i =>
      rw [h0]
      fin_cases i <;> exact hI _

/-- Every compact oriented 3-manifold with boundary times an interval is a closed cell of
multi-index `(1, 1, 1, K)`. -/
theorem exists_isSlab_slabIntervals [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 4) Q]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
    {ψ : Q → (orthonormalFrameBundle 4 E).TotalSpace} [T2Space W] [CompactSpace W]
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr ψ)
    (o : Manifold.Orientation (𝓡∂ 3) W) (K : Fin 1 → SimplexCategory) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (loopIndex 3 K))) _⦋0⦌) (r : ℕ) (u : W → Fin r → ℝ),
      p.1.1 = slabIntervals (fun i => (loopIndex 3 K i).len) ∧
        IsSlab (n := 3) ψ (p.1.2 0) o u 0 1 ∧
          closedCells.HasUnitFaces 3 (n := 1)
            (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) K p := by
  have hcut := fun (i : Fin 3) t =>
    slabIntervals_not_le (k := fun i => (loopIndex 3 K i).len) i t (ExtSimplex.vertex 0)
  obtain ⟨p, r, u, hp, h⟩ := exists_isSlab (n := 3) (K := loopIndex 3 K) hψ o
    (slabIntervals fun i => (loopIndex 3 K i).len)
    (fun i => slabIntervals_lt_zero i (by fin_cases i <;> exact one_ne_zero) _) hcut
    (fun s => (slabIntervals_last_ends s).1) fun s => (slabIntervals_last_ends s).2
  exact ⟨p, r, u, hp, h, h.hasUnitFaces fun i t => hp ▸ hcut i t⟩

end FurtherNotions
