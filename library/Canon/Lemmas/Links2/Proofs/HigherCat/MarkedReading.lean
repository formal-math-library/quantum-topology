import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.Links2.Proofs.HigherCat.ReadingFunctor
import Canon.Lemmas.Links2.Proofs.HigherCat.SimplexMaps
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointVertex

/-!
# Homotopy 2-categories and marked spaces

Let the 1- and 2-morphisms of an n-fold Segal space `X` be mapped by a levelwise equivalence to a
bisimplicial space whose objects carry marks. Then the homotopy 2-category of `X` is biequivalent to
the bicategory of edges between marks, naturally in maps of both spaces.

## Main definitions and statements

* `Published2.Links.HigherCat.markedComparison`: the pseudofunctor.
* `Published2.Links.HigherCat.surjective_obj_markedComparison`,
  `Published2.Links.HigherCat.isEquivalence_mapFunctor_markedComparison`: it is a biequivalence.
* `Published2.Links.HigherCat.homotopyBicategoryMap_comp_markedComparison`: it is natural.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory
open CobordismLurie CobordismLurie.HomotopyBicategory CobordismLurie.IsSegalDiagram
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.FramedPart CobordismLow.DualLink
open StatementNotions

namespace Published2.Links.HigherCat

/-- A point of a simplicial space that is equivalent to a discrete one has no arrows to itself but
the identity. -/
theorem isHomotopyPullback_endsMap_point {C : SimplicialObject SSet.{u}} {K : SSet.{u}}
    [SSet.KanComplex K]
    (hK : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d'), Function.Bijective (K.map θ))
    (ψ : C ⟶ (Functor.const _).obj K) (hψ : ∀ b, IsWeakEquivalence (ψ.app b))
    (g : (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ C)
    (hC : ∀ b, SSet.KanComplex (C.obj b)) :
    IsHomotopyPullback (g.app (op ⦋1⦌)) (endsMap ((Functor.const _).obj Δ[0])) (endsMap C)
      (g.app (op ⦋0⦌) ⊗ₘ g.app (op ⦋0⦌)) := by
  have := hC (op ⦋0⦌)
  have : ∀ b, SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj K).obj b) :=
    fun _ => ‹SSet.KanComplex K›
  have := kanComplex_tensor K K
  have := kanComplex_tensor (((Functor.const SimplexCategoryᵒᵖ).obj K) _⦋0⦌)
    (((Functor.const SimplexCategoryᵒᵖ).obj K) _⦋0⦌)
  have h₁ : IsHomotopyPullback ((g ≫ ψ).app (op ⦋1⦌)) (endsMap ((Functor.const _).obj Δ[0]))
      (endsMap ((Functor.const _).obj K))
      ((g ≫ ψ).app (op ⦋0⦌) ⊗ₘ (g ≫ ψ).app (op ⦋0⦌)) := by
    refine IsComponentInclusion.isHomotopyPullback (isComponentInclusion_of_discrete hK _)
      (.of_isIso (𝟙 K)) ((isComponentInclusion_of_discrete hK _).tensorHom
        (isComponentInclusion_of_discrete hK _)) (.of_isIso (𝟙 (K ⊗ K)))
      ((Category.comp_id _).trans (Category.comp_id _).symm) (endsMap_naturality (g ≫ ψ))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.comp_id _).symm) (fun w _ hw => ?_)
      (isHomotopyPullback_id_left (endsMap ((Functor.const _).obj K)))
    obtain ⟨⟨s, t⟩, e⟩ := hw
    exact ⟨s, (congrArg (fun t => t.app (op ⦋0⦌) s)
      ((g ≫ ψ).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).trans (congrArg Prod.fst e)⟩
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) (hψ _)
    (isWeakEquivalence_id _) (isWeakEquivalence_tensorHom_of_kanComplex (hψ _) (hψ _))
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    (endsMap_naturality ψ) ((tensorHom_comp_tensorHom _ _ _ _).trans (Category.id_comp _).symm)
    (endsMap_naturality g).symm h₁.w).2 h₁

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'}

/-- A reading of a diagram in a marked space, followed by a map of marked spaces. -/
noncomputable def readingMap {O : Type u} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}}
    (R : DiagramReading P h) (F : MarkMap h h') : DiagramReading P h' where
  mark a := F.obj (R.mark a)
  real s := R.real s ⋙ HoPoint.map (F.space.app (op ⦋s.len⦌))
  natural {s t} f := by
    have k := congrArg (R.real t ⋙ ·) ((HoPoint.map_comp (hZ := h.isPinned.segal t.len)
      (hZ' := h.isPinned.segal s.len) (hZ'' := h'.isPinned.segal s.len) (W.map f.1.op)
        (F.space.app (op ⦋s.len⦌))).symm.trans ((congrArg _ (F.space.naturality f.1.op)).trans
          (HoPoint.map_comp (hZ' := h'.isPinned.segal t.len) _ _)))
    exact (congrArg (· ⋙ HoPoint.map (F.space.app (op ⦋s.len⦌))) (R.natural f)).trans k
  marks s x i := F.markAt_mapPoint (R.marks s x i)

section Cells

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
  (hY : IsNFoldSegal Y) (ψ : X.cells 1 ⟶ W) (ψ' : Y.cells 1 ⟶ W')

include hX in
/-- The rows of the first two directions of `X` are Segal spaces. -/
theorem isSegalSpace_firstRows (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((firstRows X).obj a) :=
  (isSegalSpace_cellsOne_row hX a).of_iso ((cellsRowsIso X).app a)

/-- The pinned space of the 1- and 2-morphisms of `X`, mapped to a marked space. -/
noncomputable def unpin (h : IsMarked σ) : MarkMap (isMarked_pinnedCells hX) h where
  space := pinnedι _ ≫ ψ
  marks := fun x => markOf σ (mapPoint ψ x)
  markOf_mapPoint x :=
    have := (isSegalSpace_cellsOne_row hX (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
    IsMarked.mark_eq_of_π₀_eq σ (π₀_mk_app_eq ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌))
      (π₀_mk_mapPoint_pinnedι x))

/-- The pseudofunctor from the homotopy 2-category of `X` to the bicategory of edges between the
marks of `W`, for a map `ψ` from the 1- and 2-morphisms of `X` to `W`. -/
noncomputable def markedComparison (ψ : X.cells 1 ⟶ W) (h : IsMarked σ) :
    Pseudofunctor (HomotopyBicategory X hX) (MarkedBicat h) :=
  (readingComparison (readingMap (cellsReading hX) (unpin hX ψ h))).pseudofunctor

/-- **The comparison is natural.** If the map `F` of marked spaces follows the map `φ` of n-fold
Segal spaces, then the pseudofunctor of `φ` between the homotopy 2-categories is that of `F` between
the edges. -/
theorem homotopyBicategoryMap_comp_markedComparison (φ : X ⟶ Y) (F : MarkMap h h')
    (e : cellsMap 1 φ ≫ ψ' = ψ ≫ F.space) :
    (homotopyBicategoryMap φ).comp (markedComparison hY ψ' h') =
      (markedComparison hX ψ h).comp F.pseudofunctor := by
  refine homotopyBicategoryMap_comp_readingComparison φ F _ _ (fun a => ?_) fun {N x y} k => ?_
  · exact congrArg MarkedBicat.mk ((congrArg (fun t => markOf σ' (mapPoint ψ' t))
      (mapPoint_cellMark φ a).symm).trans ((congrArg
        (fun t => markOf σ' (mapPoint t (cellMark X a))) e).trans (F.markOf_mapPoint _)))
  · have key := FirstHoCat.map_comp_toHoPoint (h := isSegalSpace_simplexSpace hX x)
      (h' := isSegalSpace_simplexSpace hY y) (hZ := (isMarked_pinnedCells hX).isPinned.segal N)
      (hZ' := (isMarked_pinnedCells hY).isPinned.segal N) _ _ _ _
      (simplexSpaceMap_comp_simplexToPinned φ k)
    have hs : pinnedMap (cellsMap 1 φ) ≫ (unpin hY ψ' h').space =
        (unpin hX ψ h).space ≫ F.space := by
      rw [unpin, unpin, ← Category.assoc, pinnedMap_comp_pinnedι, Category.assoc, e, Category.assoc]
    refine (congrArg (· ⋙ HoPoint.map ((unpin hY ψ' h').space.app (op ⦋N⦌))) key).trans ?_
    exact congrArg ((cellsReading hX).real ⟨N, x⟩ ⋙ ·) ((HoPoint.map_comp _ _).symm.trans
      ((congrArg (fun t => HoPoint.map (t.app (op ⦋N⦌))) hs).trans (HoPoint.map_comp _ _)))

/-- The first two directions of `X`, mapped to `W`. -/
noncomputable def rowsMap : firstRows X ⟶ W :=
  (cellsRowsIso X).inv ≫ ψ

/-- The marks of two objects. -/
noncomputable def marksPair (σ : W _⦋0⦌ ⟶ discreteSpace S) :
    (firstRowFunctor n).obj (tuplePow (X.curry _⦋0⦌) 1) ⟶
      (Functor.const _).obj (discrete.obj S ⊗ discrete.obj S) where
  app b := ((rowsMap ψ).app (op ⦋0⦌) ≫ σ).app b ⊗ₘ ((rowsMap ψ).app (op ⦋0⦌) ≫ σ).app b
  naturality b c f := by
    have k := ((rowsMap ψ).app (op ⦋0⦌) ≫ σ).naturality f
    exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ tensorHom k k).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- An object in the first two directions is its mark. -/
theorem rows_objPoint (x : X.Obj) (s : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (((cellsRowsIso X).inv.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((firstRowFunctor n).map (X.objPoint x)).app (op ⦋0⦌)).app (op ⦋0⦌) s) = cellMark X x := by
  refine (congrArg ((((cellsRowsIso X).inv.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (const_app_vertex _ s)).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) x) ((X.map_comp (toZero _).op
    (cellsIndexIso ⦋0⦌ ⦋0⦌).hom.op).symm.trans (congrArg (fun t => X.map t)
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))))

variable {ψ} (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
include hψ

/-- The map of the first two directions is a levelwise equivalence. -/
theorem isWeakEquivalence_rowsMap (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((rowsMap ψ).app a).app b) :=
  (isWeakEquivalence_of_isIso _).comp (hψ a b)

include hX in
/-- Up to equivalence, two objects are their marks. -/
theorem isWeakEquivalence_marksPair (h : IsMarked σ) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((marksPair ψ σ).app b) := by
  have : SSet.KanComplex (((firstRows X).obj (op ⦋0⦌)).obj b) :=
    (isSegalSpace_firstRows hX _).kanComplex_obj b
  have : SSet.KanComplex ((discreteSpace S).obj b) := discrete_kanComplex S
  have k : IsWeakEquivalence (((rowsMap ψ).app (op ⦋0⦌) ≫ σ).app b) :=
    (isWeakEquivalence_rowsMap hψ _ b).comp (h.mark b)
  have e := isWeakEquivalence_tensorHom_of_kanComplex k k
  exact e

include hX in
/-- The edges over two objects have the same 2-cells as all edges. -/
theorem bijective_mapπ₀_fst (h : IsMarked σ) (v : Fin 2 → X.Obj)
    (x y : ((simplexSpace X v).zeroSlice _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map ((firstRowFunctor n).map
      (hoPullbackFunctor.fst (vertexTuple X 1) (objTuple X v))) x y)) := by
  have row := isSegalSpace_firstRows hX
  have := kanComplex_stdSimplex_zero.{u}
  have := discrete_kanComplex S
  have := kanComplex_tensor (discrete.obj S) (discrete.obj S)
  exact bijective_mapπ₀_hoPullbackFunctor_fst ((firstRowFunctor n).map (vertexTuple X 1))
    ((firstRowFunctor n).map (objTuple X v)) (row _) (isSegalSpace_const (Δ[0] : SSet.{u}))
    (isSegalSpace_tensor (row _) (row _)) (isHomotopyPullback_endsMap_point
      (K := discrete.obj S ⊗ discrete.obj S) (fun _ => Function.bijective_id) (marksPair ψ σ)
      (isWeakEquivalence_marksPair hX hψ h) _
      (isSegalSpace_tensor (row _) (row _)).kanComplex_obj) x y

omit hψ in
/-- The simplices over given objects, in `W`. -/
theorem simplexToPinned_comp_unpin (h : IsMarked σ) {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    simplexToPinned X v ≫ (unpin hX ψ h).space.app (op ⦋N⦌) =
      (firstRowFunctor n).map (hoPullbackFunctor.fst (vertexTuple X N) (objTuple X v)) ≫
        (rowsMap ψ).app (op ⦋N⦌) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.app (op ⦋N⦌))
    (simplexToPinned_comp_pinnedι X v)).trans (Category.assoc _ _ _))

/-- The comparison is an equivalence on each category of morphisms. -/
theorem isEquivalence_hom_readingMap (h : IsMarked σ) (a b : X.Obj) :
    ((readingMap (cellsReading hX) (unpin hX ψ h)).hom a b).IsEquivalence := by
  let G : level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a b) ⥤
      HoPoint (isSegalSpace_simplexSpace hX ![a, b]) := FirstHoCat.toPoints
  have : G.IsEquivalence := FirstHoCat.isEquivalence_toPoints
  refine isEquivalence_of_comp_pointFunctor
    (simplexToPinned X ![a, b] ≫ (unpin hX ψ h).space.app (op ⦋1⦌)) G (eqToIso ?_)
    (fun x y => ?_) fun e => ?_
  · exact (congrArg (G ⋙ ·) (HoPoint.map_comp (hZ := isSegalSpace_simplexSpace hX ![a, b])
      (hZ' := (isMarked_pinnedCells hX).isPinned.segal 1) (hZ'' := h.isPinned.segal 1)
      (simplexToPinned X ![a, b]) ((unpin hX ψ h).space.app (op ⦋1⦌)))).symm
  · rw [simplexToPinned_comp_unpin]
    refine bijective_mapπ₀_mapSpace_map_comp _ _ (bijective_mapπ₀_fst hX hψ h _ x y)
      (isWeakEquivalence_mapSpace_map _ (fun m => isWeakEquivalence_rowsMap hψ _ _) (fun m => ?_)
        (fun m => (h.row _).kanComplex_obj _) _ _).bijective_mapπ₀
    exact (isSegalSpace_firstRows hX _).kanComplex_obj _
  · obtain ⟨c, hc⟩ := (isWeakEquivalence_rowsMap hψ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.2
      (SSet.π₀.mk e.edge)
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have key : SSet.π₀.mk ((((firstRowFunctor n).map (vertexTuple X 1)).app (op ⦋0⦌)).app
        (op ⦋0⦌) y) = SSet.π₀.mk ((((firstRowFunctor n).map (objTuple X ![a, b])).app (op ⦋0⦌)).app
          (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      refine (isWeakEquivalence_marksPair hX hψ h (op ⦋0⦌)).bijective_mapπ₀.1 ?_
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      have hm : ∀ (i : Fin 2) (o : X.Obj), markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
          e.edge) = markOf σ (mapPoint ψ (cellMark X o)) → _ = _ := fun i o ho =>
        ((congrArg (fun t => markOf σ ((t.app (op ⦋0⦌)).app (op ⦋0⦌) y))
          ((rowsMap ψ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).trans
            (IsMarked.mark_eq_of_π₀_eq σ (IsMarked.π₀_levelMap_eq _ hc))).trans
          (ho.trans (congrArg (fun t => markOf σ (mapPoint ψ t))
            (rows_objPoint o (SSet.stdSimplex.obj₀Equiv.symm 0)).symm))
      refine congrArg SSet.π₀.mk (Prod.ext (hm 0 a ?_) (hm 1 b ?_))
      · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf σ (levelMap θ e.edge))
          (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)).trans e.start_eq
      · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf σ (levelMap θ e.edge))
          (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)).trans e.end_eq
    have row := isSegalSpace_firstRows hX
    have : SSet.KanComplex (((firstRowFunctor n).obj (tuplePow (X.curry _⦋0⦌) 1)) _⦋0⦌) :=
      (isSegalSpace_tensor (row (op ⦋0⦌)) (row (op ⦋0⦌))).kanComplex_obj _
    obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
      (nonempty_edge_of_π₀_mk_eq _ key)
    refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const y)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) p
        ((SSet.const_comp _ _).trans h₀.symm) ((SSet.const_comp _ _).trans h₁.symm)), ?_⟩
    rw [simplexToPinned_comp_unpin]
    refine Eq.trans (congrArg SSet.π₀.mk ?_) hc
    refine congrArg ((((rowsMap ψ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ?_
    exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const y))

/-- **The comparison is an equivalence on each category of morphisms.** -/
theorem isEquivalence_mapFunctor_markedComparison (h : IsMarked σ) (a b : HomotopyBicategory X hX) :
    ((markedComparison hX ψ h).mapFunctor a b).IsEquivalence :=
  isEquivalence_hom_readingMap hX hψ h a.obj b.obj

/-- The comparison is surjective on objects. -/
theorem surjective_obj_markedComparison (h : IsMarked σ) :
    Function.Surjective (markedComparison hX ψ h).obj := fun m => by
  obtain ⟨z, hz⟩ := exists_markOf_eq m
  obtain ⟨c, hc⟩ := (hψ (op ⦋0⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, rfl⟩ := (cellMark_bijective X).2 y
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨⟨x⟩, congrArg MarkedBicat.mk ((IsMarked.mark_eq_of_π₀_eq σ hc).trans hz)⟩

end Cells

end Published2.Links.HigherCat
