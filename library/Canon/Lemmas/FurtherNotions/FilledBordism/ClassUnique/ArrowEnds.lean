import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellMonodromy
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.ArrowPathData

/-!
# The ends and the bordism of an arrow between closed 3-morphisms

An arrow between closed 3-morphisms consists of a bordism and of paths from its faces to empty
bordisms.  The bordism is itself closed, so it also gives an arrow with constant paths.  Whether two
arrows with the same ends have the same class can be seen on these.

## Main results

* `FurtherNotions.isClosed_of_toCell_eq`: the bordism of an arrow is closed.
* `FurtherNotions.eq_of_same_ends`: the bordisms of arrows with the same ends agree near these ends.
* `FurtherNotions.homOfEdge_eq_of_hom_eq`: **the class of an arrow between given objects depends only on
  the class of its bordism.**
-/

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat Set FusionFieldTheory
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {c c' : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice _⦋1⦌) _⦋0⦌}
  {p p' : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}

/-- The bordism under an arrow between closed 3-morphisms is closed. -/
theorem isClosed_of_toCell_eq
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p) :
    ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p := by
  refine (hasUnitFaceFamily_const_iff 3 (PBordStrBdryGamma F E n 4) _ p).1 ?_
  have h := hasUnitFaceFamily_of_notMem_Ioo (k := 3) (m := 1) p fun z hz i hi t =>
    PBordStrBdryGamma.not_mem_interval_of_closedCells c hp hz hi t
  have e : SSet.yonedaEquiv.symm p = SSet.const p :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const _).symm)
  exact e ▸ h

/-- A face of a cell of closed 3-morphisms, as a bordism. -/
theorem map_indexMap_toCell {m l : ℕ}
    {c : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice _⦋l⦌) _⦋0⦌}
    {p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋l⦌))) _⦋0⦌}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋l⦌, zeroIndex 0))).app (op ⦋0⦌) c = p) (u : ⦋m⦌ ⟶ ⦋l⦌) :
    (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map (ClosedCells.indexMap 3 u).op).app (op ⦋0⦌) p =
      (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))).app (op ⦋0⦌)
          (((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice.map u.op).app
            (op ⦋0⦌) c) := by
  subst hp
  exact (congrArg (fun t => t.app (op ⦋0⦌) c)
    (BraidedDualizability.FFT.relLooping_toCell_naturality 3 (n := 1)
      ((PBordStrBdryGamma F E n 4).map (SegalGamma.unitHom (1 : ℕ)))
      ((consFunctor 0).map ((u, 𝟙 (zeroIndex 0)) :
        (⦋m⦌, zeroIndex 0) ⟶ (⦋l⦌, zeroIndex 0))))).symm

/-- Arrows with the same ends have the same intervals, and over these the same points. -/
theorem eq_of_same_ends
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p)
    (hp' : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c' = p')
    (hs : edgeSource (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c' =
      edgeSource (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c)
    (ht : edgeTarget (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c' =
      edgeTarget (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c) :
    p'.1.1 = p.1.1 ∧ ∀ (v : Fin 2) (z : GraphInf F E 4 0),
      z.1.1.2.1 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
        ((p.1.1 3).b v (ExtSimplex.vertex 0)) → (z ∈ p'.1.2 0 ↔ z ∈ p.1.2 0) := by
  have h : ∀ v : Fin 2, (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
      (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op).app (op ⦋0⦌) p' =
        (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
      (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op).app (op ⦋0⦌) p := by
    intro v
    refine (map_indexMap_toCell hp' _).trans (Eq.trans (congrArg _ ?_)
      (map_indexMap_toCell hp _).symm)
    revert v
    exact Fin.forall_fin_two.2 ⟨hs, ht⟩
  have hI : p'.1.1 = p.1.1 := by
    funext i
    fin_cases i
    · exact congrArg (fun q => q.1.1 0) (h 0)
    · exact congrArg (fun q => q.1.1 1) (h 0)
    · exact congrArg (fun q => q.1.1 2) (h 0)
    · exact IntSimplex.ext (funext fun v => congrArg (fun q => (q.1.1 3).a 0) (h v))
        (funext fun v => congrArg (fun q => (q.1.1 3).b 0) (h v))
  refine ⟨hI, fun v z hz => ?_⟩
  have hbox (hb : z.1.1.2 ∈ boxFamily p'.1.1) : z ∈ p'.1.2 0 ↔ z ∈ p.1.2 0 := by
    refine (reindex_eq_iff hI _).1 (h v) z fun i => ?_
    fin_cases i
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · rw [← hI, Subsingleton.elim (ExtSimplex.vertex 0) z.1.1.2.2] at hz
      exact hz
  exact ⟨fun hm => (hbox (p'.subset_box 0 hm)).1 hm,
    fun hm => (hbox (hI ▸ p.subset_box 0 hm)).2 hm⟩

/-- **The class of an arrow between given objects depends only on its bordism**: two such arrows
have the same class if their bordisms, as arrows with constant paths, have. -/
theorem homOfEdge_eq_of_hom_eq {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p)
    (hp' : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c' = p')
    (h : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p)
    (h' : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p')
    (H : ∀ {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj} (hs ht hs' ht'),
      ClosedCells.hom (x := x) (y := y) h hs ht = ClosedCells.hom h' hs' ht')
    (hs : edgeSource (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x)
    (ht : edgeTarget (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero y)
    (hs' : edgeSource (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c' =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x)
    (ht' : edgeTarget (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice c' =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero y) :
    hoCat.homOfEdge c hs ht = hoCat.homOfEdge c' hs' ht' := by
  -- the arrows with constant paths have the same ends
  have hend : ∀ v : Fin 2, ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) (ClosedCells.cell h') =
        ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) (ClosedCells.cell h) := by
    intro v
    refine (ClosedCells.map_cell _ h').trans (Eq.trans ?_ (ClosedCells.map_cell _ h).symm)
    refine ClosedCells.cell_congr _ _ ((map_indexMap_toCell hp' _).trans (Eq.trans
      (congrArg _ ?_) (map_indexMap_toCell hp _).symm))
    revert v
    exact Fin.forall_fin_two.2 ⟨hs'.trans hs.symm, ht'.trans ht.symm⟩
  obtain ⟨x₀, hx⟩ := (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).bijective_objZero.2
    (edgeSource (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice (ClosedCells.cell h))
  obtain ⟨y₀, hy⟩ := (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).bijective_objZero.2
    (edgeTarget (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice (ClosedCells.cell h))
  have hto := fun {p} (h : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p) =>
    closedCells.toCell_ofCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p h
  exact homOfEdge_eq_of_toCell_eq hs ht hs' ht' hx.symm hy.symm ((hend 0).trans hx.symm)
    ((hend 1).trans hy.symm) (hp.trans (hto h).symm) (hp'.trans (hto h').symm) (H _ _ _ _)

end FurtherNotions
