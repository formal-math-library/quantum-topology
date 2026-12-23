/-
The value of a map of `Γ`-objects at a closed cell, in terms of closed cells of one dimension less.
-/
import Canon.HigherCat.ClosedCellsValue
import Canon.HigherCat.LoopComparison
import Canon.Lemmas.HigherCat.ClosedCellsLast
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.ContractibleEnds
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.NoAdjointGenerator
import Canon.Lemmas.FurtherNotions.ClosedCells

/-!
# Closed cells of dimension `k + 1` as arrows between closed cells of dimension `k`

A closed cell of dimension `k + 1` of a functor out of Segal's category `Γ`, a closed manifold for a
bordism category, is an arrow between two closed cells of dimension `k` given by cells of the unit
part, two empty manifolds.  This file compares the two ways to read the value of a map of
`Γ`-objects at such a cell: as a `(k + 1)`-fold loop at the unit of the target, and as an arrow of
the homotopy category of the closed cells of dimension `k`.

As the dimensions `0 + (k + 1)` and `1 + k` are equal but not by definition, the statements take
each functor in two copies, compared by heterogeneous equalities.  For a given number `k` the two
copies are the same.

## Main results

* `HigherCat.ClosedArrow.closedCells_succ`: the closed cells of dimension `k + 1`.
* `HigherCat.ClosedArrow.exists_iso_forall_π₀_mk_eq_iff`: the comparison of values.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open FurtherNotions

noncomputable section

namespace HigherCat.ClosedArrow

open ContractibleEnds

variable {k : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}

variable (F) in
/-- The closed cell of dimension `k` given by a cell of the unit part. -/
abbrev unitObject (d : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj) :
    (closedCells k (n := 1) F).Obj :=
  objMap (closedCells.ofZero k (n := 1) F) d

variable (F) in
/-- The unit cell under a cell of multi-index `(1, …, 1)`, as an edge. -/
def unitEdge (p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌) :
    ((onesCells k (n := 1) (F.obj (0 : ℕ))).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (onesCells.ofCell k (n := 1) (F.obj (0 : ℕ)) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app
    (op ⦋0⦌) (closedCells.unitCell F _ p)

variable (F) in
/-- The cells of multi-index `(1, …, 1)` with unit faces in all directions. -/
def IsTotal (p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌) : Prop :=
  ∀ (L : Fin (1 + k) → SimplexCategory) (φ : L ⟶ ClosedCells.index k ⦋1⦌) (i : Fin (1 + k)),
    (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
      ((F.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p = ((F.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
        (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (ClosedCells.index k ⦋1⦌))).app (op ⦋0⦌)
          (closedCells.unitCell F _ p))

/-- Such a cell is closed in the first `k` directions. -/
theorem IsTotal.isClosed {p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌}
    (h : IsTotal F p) : ClosedCells.IsClosed k F p :=
  fun L φ i _ hφ => h L φ i hφ

variable {p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌}

/-- A map of multi-indices that is constant at one place stays so with entries `1` in front. -/
theorem exists_loopIndexMap_const : ∀ (k : ℕ) {n : ℕ} {K K' : Fin n → SimplexCategory}
    (f : K ⟶ K') (j : Fin n), (∀ a b, (f j).toOrderHom a = (f j).toOrderHom b) →
      ∃ i : Fin (n + k), ∀ a b,
        (loopIndexMap k f i).toOrderHom a = (loopIndexMap k f i).toOrderHom b
  | 0, _, _, _, _, j, h => ⟨j, h⟩
  | k + 1, _, _, _, f, j, h =>
    have ⟨i, hi⟩ := exists_loopIndexMap_const k f j h
    ⟨i.succ, hi⟩

/-- The cells of multi-index `(1, …, 1, K)` have the structure maps of these multi-indices. -/
theorem onesCells_map_toCell :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + k)) {K K' : Fin n → SimplexCategory}
      (ψ : K ⟶ K'),
      (onesCells k X).map ψ.op ≫ onesCells.toCell k X K =
        onesCells.toCell k X K' ≫ X.map (loopIndexMap k ψ).op
  | 0, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, _, _, ψ => onesCells_map_toCell k (X.curry _⦋1⦌) ψ

/-- Closed cells given by cells of the unit part are determined by these cells. -/
theorem injective_ofZero_app (k : ℕ) {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k))
    (K : Fin n → SimplexCategory) :
    Function.Injective (((closedCells.ofZero k A).app (op K)).app (op ⦋0⦌)) := by
  refine Function.LeftInverse.injective (g := fun c =>
    (onesCells.ofCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌) (closedCells.unitCell A (loopIndex k K)
      ((relLooping.toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) K).app (op ⦋0⦌) c))) fun z => ?_
  refine (congrArg _ ((congrArg (closedCells.unitCell A (loopIndex k K)) (congrArg
    (fun t => t.app (op ⦋0⦌) z) (closedCells.ofZero_app_toCell k A K))).trans
      (closedCells.unitCell_unit A _ _))).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) z) (onesCells.toCell_ofCell k (A.obj (0 : ℕ)) K)

/-- The faces of the edge of a cell with unit faces in all directions are those of the closed
cell on the unit cell under it. -/
theorem edgeFace_cell (h : IsTotal F p) (i : Fin 2) :
    ((closedCells k (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (ClosedCells.cell h.isClosed) =
      ((closedCells.ofZero k (n := 1) F).app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app
        (op ⦋0⦌) (((onesCells k (n := 1) (F.obj (0 : ℕ))).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (unitEdge F p)) := by
  refine (ClosedCells.map_cell (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) h.isClosed).trans ?_
  refine Eq.trans ?_ (closedCells.ofZero_app_app k (n := 1) F _ _).symm
  refine closedCells.ofCell_congr k (n := 1) F _ _ _ ?_
  have hcell : (onesCells.toCell k (n := 1) (F.obj (0 : ℕ))
        ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌)
      (((onesCells k (n := 1) (F.obj (0 : ℕ))).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (unitEdge F p)) =
      ((F.obj (0 : ℕ)).map (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app
        (op ⦋0⦌) (closedCells.unitCell F _ p) :=
    (congrArg (fun t : (onesCells k (n := 1) (F.obj (0 : ℕ))).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) ⟶
        (F.obj (0 : ℕ)).obj (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) =>
        t.app (op ⦋0⦌) (unitEdge F p))
      (onesCells_map_toCell k (n := 1) (F.obj (0 : ℕ)) ((consFunctor 0).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 0))))).trans
      (congrArg (((F.obj (0 : ℕ)).map
        (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app (op ⦋0⦌))
        (congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ p))
          (onesCells.ofCell_toCell k (n := 1) (F.obj (0 : ℕ)) _)))
  obtain ⟨j, hj⟩ := exists_loopIndexMap_const k ((consFunctor 0).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0)))
    0 fun _ _ => rfl
  refine Eq.trans ?_ (congrArg (((F.map (SegalGamma.unitHom (1 : ℕ))).app
    (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))).app (op ⦋0⦌)) hcell).symm
  exact (h _ (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) j hj).trans
    (congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ p))
      ((F.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).symm)

/-- An edge of a cell with unit faces in all directions that joins closed cells of the unit part is
that of a unit cell with these ends. -/
theorem ends_unitEdge_of_ends (h : IsTotal F p) {d₀ d₁ : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₁)) :
    edgeSource (onesCells k (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
        (onesCells k (n := 1) (F.obj (0 : ℕ))).objZero d₀ ∧
      edgeTarget (onesCells k (n := 1) (F.obj (0 : ℕ))).zeroSlice (unitEdge F p) =
        (onesCells k (n := 1) (F.obj (0 : ℕ))).objZero d₁ :=
  ⟨injective_ofZero_app k (n := 1) F _
      ((edgeFace_cell h 0).symm.trans (hs.trans (NoAdjointGenerator.objZero_objMap _ _).symm)),
    injective_ofZero_app k (n := 1) F _
      ((edgeFace_cell h 1).symm.trans (ht.trans (NoAdjointGenerator.objZero_objMap _ _).symm))⟩

/-- The ends of the edge of such a cell come from the unit part. -/
theorem ends_app_cell (h : IsTotal F p) {d₀ d₁ : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₁)) :
    ((closedCells k (n := 1) F).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
        (ClosedCells.cell h.isClosed) =
      (((curryMap (closedCells.ofZero k (n := 1) F)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (closedCells.ofZero k (n := 1) F)).app (op ⦋0⦌)).app
            (op (zeroIndex 0))).app (op ⦋0⦌)
        (((onesCells k (n := 1) (F.obj (0 : ℕ))).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
          (unitEdge F p)) := by
  have he := ends_unitEdge_of_ends h hs ht
  exact Prod.ext
    (hs.trans ((NoAdjointGenerator.objZero_objMap
      (closedCells.ofZero k (n := 1) F) d₀).symm.trans (congrArg _ he.1.symm)))
    (ht.trans ((NoAdjointGenerator.objZero_objMap
      (closedCells.ofZero k (n := 1) F) d₁).symm.trans (congrArg _ he.2.symm)))

/-- An edge with constant paths is, as an arrow with both ends in the source, the edge with the ends
of an edge of the source. -/
theorem objMap_homSpaceToRelHom_edgeArrow {V Y : NUpleSimplicialSpace.{w} 1} (v : V ⟶ Y)
    (f : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (c : (V.zeroSlice _⦋1⦌) _⦋0⦌) (d₀ d₁ : V.Obj)
    (hc₀ : edgeSource V.zeroSlice c = V.objZero d₀) (hc₁ : edgeTarget V.zeroSlice c = V.objZero d₁)
    (hs : edgeSource Y.zeroSlice f = Y.objZero (objMap v d₀))
    (ht : edgeTarget Y.zeroSlice f = Y.objZero (objMap v d₁))
    (h : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) f =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app (op ⦋0⦌)
        ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) c)) :
    objMap (homSpaceToRelHom v d₀ d₁) (hoCat.edgeArrow Y f hs ht) =
      LastStep.sourceArrow v (zeroIndex 0) f c h := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  unfold LastStep.sourceArrow hoPullback.vertex
  congr 1
  dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · exact Category.comp_id _
  · refine (Category.id_comp _).trans ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (Prod.ext (hc₀.trans (SSet.yonedaEquiv_const _).symm)
      (hc₁.trans (SSet.yonedaEquiv_const _).symm)).symm

/-- The closed cell of dimension `k + 1` on a cell is that of dimension `k` on it, as an edge, with
the ends of the cell of the source. -/
theorem ofParallel_last_heq (k : ℕ) {U X : NUpleSimplicialSpace.{w} (0 + (k + 1))}
    {U' X' : NUpleSimplicialSpace.{w} (1 + k)} (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (hu : u ≍ u')
    {p : (X.obj (op (loopIndex (k + 1) (zeroIndex 0)))) _⦋0⦌}
    {p' : (X'.obj (op (loopIndex k ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌} (hp : p ≍ p')
    {e : (U.obj (op (loopIndex (k + 1) (zeroIndex 0)))) _⦋0⦌}
    {e' : (U'.obj (op (loopIndex k ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌} (he : e ≍ e')
    (h : HaveSameFaces (k + 1) X (zeroIndex 0) p
      ((u.app (op (loopIndex (k + 1) (zeroIndex 0)))).app (op ⦋0⦌) e))
    (h₁ : HaveSameFaces k (n := 1) X' ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p'
      ((u'.app (op _)).app (op ⦋0⦌) e'))
    {V Y : NUpleSimplicialSpace.{w} 1} (hV : V = onesCells k (n := 1) U')
    (hY : Y = relLooping k (n := 1) u') {v : V ⟶ Y} (hv : v ≍ relLooping.ofSource k (n := 1) u')
    {f : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
    (hf : f ≍ relLooping.ofParallel k (n := 1) u' ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p' e' h₁)
    {c : (V.zeroSlice _⦋1⦌) _⦋0⦌}
    (hc : c ≍ (onesCells.ofCell k (n := 1) U' ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
      e')
    (h₂ : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) f =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app (op ⦋0⦌)
        ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) c)) :
    relLooping.ofParallel (k + 1) u (zeroIndex 0) p e h ≍
      LastStep.sourceArrow v (zeroIndex 0) f c h₂ := by
  subst hV hY
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hc
  exact LastStep.ofParallel_succ_heq k (n := 0) hU hX hu (zeroIndex 0) hp he h h₁ h₂

section Succ

variable {m m' : ℕ} (hm : m = m') {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{w} m}
  {H H' : SegalGamma ⥤ NUpleSimplicialSpace.{w} m'}

include hm in
/-- Equal functors have equal values. -/
theorem obj_heq (hG : G ≍ H) (a : SegalGamma) : G.obj a ≍ H.obj a := by
  subst hm hG
  rfl

include hm in
/-- Equal functors have equal maps. -/
theorem map_heq (hG : G ≍ H) {a b : SegalGamma} (f : a ⟶ b) : G.map f ≍ H.map f := by
  subst hm hG
  rfl

include hm in
/-- Equal natural transformations have equal components. -/
theorem app_heq (hG : G ≍ H) (hG' : G' ≍ H') {σ : G ⟶ G'} {τ : H ⟶ H'} (hσ : σ ≍ τ)
    (a : SegalGamma) : σ.app a ≍ τ.app a := by
  subst hm hG hG' hσ
  rfl

include hm in
/-- Equal cells have equal unit cells. -/
theorem unitCell_heq (hG : G ≍ H) {K : Fin m → SimplexCategory} {K' : Fin m' → SimplexCategory}
    (hK : K ≍ K') {p : ((G.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {p' : ((H.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (hp : p ≍ p') : closedCells.unitCell G K p ≍ closedCells.unitCell H K' p' := by
  subst hm hG hK hp
  rfl

end Succ

variable {F' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + (k + 1))} (hF : F' ≍ F)

include hF in
/-- The closed cells of dimension `k + 1` are the arrows of those of dimension `k` with both ends in
those of the unit part. -/
theorem closedCells_succ :
    closedCells (k + 1) (n := 0) F' = relHom (n := 0) (closedCells.ofZero k (n := 1) F) :=
  LastStep.relLooping_succ_eq_relHom k (n := 0) (obj_heq (by omega) hF _) (obj_heq (by omega) hF _)
    (map_heq (by omega) hF _)

include hF in
/-- The closed cell of dimension `k + 1` on a cell is its edge, with the ends of the edge. -/
theorem ofCell_succ_heq {p' : ((F'.obj (1 : ℕ)).obj (op (loopIndex (k + 1) (zeroIndex 0)))) _⦋0⦌}
    (hp : p' ≍ p) (h' : closedCells.HasUnitFaces (k + 1) F' (zeroIndex 0) p') (h : IsTotal F p)
    {d₀ d₁ : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₁)) :
    closedCells.ofCell (k + 1) F' (zeroIndex 0) p' h' ≍
      objMap (homSpaceToRelHom (closedCells.ofZero k (n := 1) F) d₀ d₁)
        (hoCat.edgeArrow _ (ClosedCells.cell h.isClosed) hs ht) := by
  have he := ends_unitEdge_of_ends h hs ht
  have hends := ends_app_cell h hs ht
  refine HEq.trans (heq_of_eq (closedCells.ofCell_eq_ofParallel (k + 1) F' _ p' h'))
    (HEq.trans ?_ (heq_of_eq (objMap_homSpaceToRelHom_edgeArrow (closedCells.ofZero k (n := 1) F) _
      (unitEdge F p) d₀ d₁ he.1 he.2 hs ht hends).symm))
  exact ofParallel_last_heq k (obj_heq (by omega) hF _) (obj_heq (by omega) hF _)
    (map_heq (by omega) hF _) hp (unitCell_heq (by omega) hF (LastStep.loopIndex_succ_heq k _) hp)
    h' h.isClosed rfl rfl HEq.rfl (closedCells.ofCell_eq_ofParallel k (n := 1) F _ p h.isClosed).heq
    HEq.rfl hends

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + (k + 1))} (hA : A' ≍ A)

include hA in
/-- The map of closed cells of dimension `k + 1` is induced from that of those of dimension `k`. -/
theorem closedCellsMap_succ_heq {R : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}
    {R' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + (k + 1))} (hR : R' ≍ R) {σ' : A' ⟶ R'}
    {σ : A ⟶ R} (hσ : σ' ≍ σ) :
    closedCellsMap (k + 1) (n := 0) σ' ≍
      relHomMap (n := 0) (onesCellsMap k (n := 1) (σ.app (0 : ℕ))) (closedCellsMap k (n := 1) σ)
        (closedCells.ofZero_comp_closedCellsMap k (n := 1) σ) :=
  have hm : 0 + (k + 1) = 1 + k := by omega
  LastStep.relLoopingMap_succ_heq k (n := 0) (obj_heq hm hA _) (obj_heq hm hA _) (obj_heq hm hR _)
    (obj_heq hm hR _) (map_heq hm hA _) (map_heq hm hR _) (app_heq hm hA hR hσ _)
    (app_heq hm hA hR hσ _) (σ'.naturality (SegalGamma.unitHom (1 : ℕ)))
    (σ.naturality (SegalGamma.unitHom (1 : ℕ)))

variable {e' : (A'.obj (0 : ℕ)).Obj} {e : (A.obj (0 : ℕ)).Obj} (he : e' ≍ e)

variable (A e) in
/-- The `k`-fold loops at the unit. -/
abbrev unitLooping : NUpleSimplicialSpace.{w} 1 :=
  iteratedLooping k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

variable (A e) in
/-- The iterated identity of the unit. -/
abbrev unitLoop : (unitLooping A e).Obj :=
  iteratedLooping.base k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

include hA he in
/-- The `(k + 1)`-fold loops at the unit are the arrows of the `k`-fold ones. -/
theorem iteratedLooping_succ :
    iteratedLooping (k + 1) (n := 0) (A'.obj (1 : ℕ)) (gammaBase A' e' (1 : ℕ)) =
      (unitLooping A e).homSpace (unitLoop A e) (unitLoop A e) :=
  have hm : 0 + (k + 1) = 1 + k := by omega
  LastStep.iteratedLooping_succ_eq_homSpace k (n := 0) (obj_heq hm hA _)
    (LastStep.objMap_heq' hm (obj_heq hm hA _) (obj_heq hm hA _) (map_heq hm hA _) he)

include hA he in
/-- The closed cell of a `(k + 1)`-fold loop is the loop, carried to the closed cells of dimension
`k`. -/
theorem ofLoop_succ_heq
    {l' : (iteratedLooping (k + 1) (n := 0) (A'.obj (1 : ℕ)) (gammaBase A' e' (1 : ℕ))).Obj}
    {l : ((unitLooping A e).homSpace (unitLoop A e) (unitLoop A e)).Obj} (hl : l' ≍ l) :
    objMap (closedCells.ofLoop (k + 1) (n := 0) A' e') l' ≍
      objMap (homSpaceToRelHom (closedCells.ofZero k (n := 1) A)
          (degenerateCell k (n := 1) (A.obj (0 : ℕ)) e)
          (degenerateCell k (n := 1) (A.obj (0 : ℕ)) e))
        (objMap (homSpaceMapOfEq (closedCells.ofLoop k (n := 1) A e)
          (closedCells.objMap_ofLoop_base k (n := 1) A e)
          (closedCells.objMap_ofLoop_base k (n := 1) A e)) l) :=
  have hm : 0 + (k + 1) = 1 + k := by omega
  LastStep.objMap_heq' rfl (heq_of_eq (iteratedLooping_succ hA he))
    (heq_of_eq (closedCells_succ hA))
    (LastStep.loopToRel_succ_heq k (n := 0) (obj_heq hm hA _) (obj_heq hm hA _) (map_heq hm hA _)
      he) hl

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}

/-- A map of functors out of `Γ` sends the closed cell given by a cell of the unit part to the
one given by its image. -/
theorem objMap_closedCellsMap_unitObject (σ : F ⟶ R)
    (d : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj) :
    objMap (closedCellsMap k (n := 1) σ) (unitObject F d) =
      unitObject R (objMap (onesCellsMap k (n := 1) (σ.app (0 : ℕ))) d) :=
  congrArg (fun t => objMap t d) (closedCells.ofZero_comp_closedCellsMap k (n := 1) σ)

variable (A e) in
/-- The `k`-fold loops at the unit of `A`, as closed cells of `R`. -/
abbrev loopValue (τ : A ⟶ R) : unitLooping A e ⟶ closedCells k (n := 1) R :=
  closedCells.ofLoop k (n := 1) A e ≫ closedCellsMap k (n := 1) τ

variable (A e) in
/-- The image of the degenerate cell on the object `e`. -/
abbrev unitImage (τ : A ⟶ R) : (onesCells k (n := 1) (R.obj (0 : ℕ))).Obj :=
  objMap (onesCellsMap k (n := 1) (τ.app (0 : ℕ))) (degenerateCell k (n := 1) (A.obj (0 : ℕ)) e)

/-- The iterated identity of the unit goes to a closed cell of the unit part. -/
theorem objMap_loopValue_unitLoop (τ : A ⟶ R) :
    objMap (loopValue A e τ) (unitLoop A e) = unitObject R (unitImage A e τ) :=
  (congrArg (objMap (closedCellsMap k (n := 1) τ))
    (closedCells.objMap_ofLoop_base k (n := 1) A e)).trans (objMap_closedCellsMap_unitObject τ _)

/-- Objects of equal spaces lie in one component when the corresponding ones do. -/
theorem π₀_mk_eq_iff_of_heq {T S : NUpleSimplicialSpace.{w} 0} (e : T = S) {x x' : T.Obj}
    {y y' : S.Obj} (hx : x ≍ y) (hx' : x' ≍ y') :
    SSet.π₀.mk x = SSet.π₀.mk x' ↔ SSet.π₀.mk y = SSet.π₀.mk y' := by
  subst e hx hx'
  rfl

/-- The component of the image of an arrow of a third space. -/
theorem π₀_mk_relHomMap {Z U X U' X' : NUpleSimplicialSpace.{w} 1} {v : U ⟶ X} (v' : U' ⟶ X')
    (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') (f : Z ⟶ X) {z : Z.Obj} (d : U.Obj)
    (hf : objMap f z = objMap v d) (h₀ : objMap b (objMap v d) = objMap v' (objMap a d))
    (hz : objMap (f ≫ b) z = objMap v' (objMap a d)) (g : (Z.homSpace z z).Obj) :
    SSet.π₀.mk (objMap (relHomMap a b h) (objMap (homSpaceToRelHom v d d)
        (objMap (homSpaceMapOfEq f hf hf) g))) =
      component v' (objMap a d) (objMap a d) (objMap (homSpaceMapOfEq (f ≫ b) hz hz) g) :=
  (SSet.mapπ₀_mk _ _).symm.trans ((mapπ₀_component v v' a b h d d rfl rfl h₀ h₀ _).trans
    (congrArg (fun t => component v' _ _ (objMap t g))
      (homSpaceMapOfEq_comp f b hf hf h₀ h₀ hz hz).symm))

variable {R' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + (k + 1))} (hR : R' ≍ R)

include hF hA he hR in
/-- The image of a closed cell of dimension `k + 1` and that of a loop lie in one component exactly
when the images of the arrows of dimension `k` have one class among those with both ends in the unit
part. -/
theorem π₀_mk_eq_iff_component_eq {σ' : F' ⟶ R'} {σ : F ⟶ R} (hσ : σ' ≍ σ) {τ' : A' ⟶ R'}
    {τ : A ⟶ R} (hτ : τ' ≍ τ)
    {p' : ((F'.obj (1 : ℕ)).obj (op (loopIndex (k + 1) (zeroIndex 0)))) _⦋0⦌}
    (hp : p' ≍ p) (h' : closedCells.HasUnitFaces (k + 1) F' (zeroIndex 0) p') (h : IsTotal F p)
    {d₀ d₁ : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells k (n := 1) F).zeroSlice (ClosedCells.cell h.isClosed) =
      (closedCells k (n := 1) F).objZero (unitObject F d₁))
    {l' : (iteratedLooping (k + 1) (n := 0) (A'.obj (1 : ℕ)) (gammaBase A' e' (1 : ℕ))).Obj}
    {l : ((unitLooping A e).homSpace (unitLoop A e) (unitLoop A e)).Obj} (hl : l' ≍ l) :
    SSet.π₀.mk (objMap (closedCellsMap (k + 1) (n := 0) σ')
          (closedCells.ofCell (k + 1) F' (zeroIndex 0) p' h')) =
        SSet.π₀.mk (objMap (closedCellsMap (k + 1) (n := 0) τ')
          (objMap (closedCells.ofLoop (k + 1) (n := 0) A' e') l')) ↔
      component (closedCells.ofZero k (n := 1) R) _ _
          (objMap (homSpaceMapOfEq (closedCellsMap k (n := 1) σ)
            (objMap_closedCellsMap_unitObject σ d₀) (objMap_closedCellsMap_unitObject σ d₁))
            (hoCat.edgeArrow _ (ClosedCells.cell h.isClosed) hs ht)) =
        component (closedCells.ofZero k (n := 1) R) _ _
          (objMap (homSpaceMapOfEq (loopValue A e τ) (objMap_loopValue_unitLoop τ)
            (objMap_loopValue_unitLoop τ)) l) := by
  refine (π₀_mk_eq_iff_of_heq (closedCells_succ hR)
    (LastStep.objMap_heq' rfl (heq_of_eq (closedCells_succ hF)) (heq_of_eq (closedCells_succ hR))
      (closedCellsMap_succ_heq hF hR hσ) (ofCell_succ_heq hF hp h' h hs ht))
    (LastStep.objMap_heq' rfl (heq_of_eq (closedCells_succ hA)) (heq_of_eq (closedCells_succ hR))
      (closedCellsMap_succ_heq hA hR hτ) (ofLoop_succ_heq hA he hl))).trans
        (Iff.of_eq (congrArg₂ (· = ·) ?_ ?_))
  · exact (SSet.mapπ₀_mk _ _).symm.trans (mapπ₀_component _ _ _ _ _ d₀ d₁ rfl rfl _ _ _)
  · exact π₀_mk_relHomMap _ _ _ _ _ _ _ (objMap_closedCellsMap_unitObject _ _)
      (objMap_loopValue_unitLoop τ) _

/-- A square of morphisms, read between equal objects. -/
theorem comp_eqToIso_trans_iff {D : Type*} [Category D] {a a' b x x' y : D} (e : x = a)
    (e' : x' = a') (hb : y = b) (j : a ≅ b) (j' : a' ≅ b) {M : x ⟶ x'} {f : a ⟶ a'} {g : b ⟶ b}
    {s : y ⟶ y} (hf : M = eqToHom e ≫ f ≫ eqToHom e'.symm)
    (hs : s = eqToHom hb ≫ g ≫ eqToHom hb.symm) :
    f ≫ j'.hom = j.hom ≫ g ↔
      M ≫ (eqToIso e' ≪≫ j' ≪≫ eqToIso hb.symm).hom =
        (eqToIso e ≪≫ j ≪≫ eqToIso hb.symm).hom ≫ s := by
  subst e e' hb hf hs
  simp

/-- The cells of multi-index `(1, …, 1, K)` of a space with Kan levels have Kan levels. -/
theorem kanComplex_onesCells_obj : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + k)),
    (∀ M, SSet.KanComplex (X.obj M)) → ∀ K, SSet.KanComplex ((onesCells k X).obj K)
  | 0, _, _, h, K => h K
  | k + 1, _, X, h, K => kanComplex_onesCells_obj k (X.curry _⦋1⦌) (fun _ => h _) K

include hF hA he hR in
/-- **The value at a closed cell of dimension `k + 1` in terms of dimension `k`.**  Let `σ` and `τ`
be maps of functors out of `Γ` into one with contractible unit part.  There the images of all closed
cells of dimension `k` given by cells of the unit part are identified with the iterated identity of
the unit, such that the image of a closed cell `p` of dimension `k + 1` is that of a loop `l`
exactly when the identifications carry the class of `p`, an arrow between two of these, to that of
`l`. -/
theorem exists_iso_forall_π₀_mk_eq_iff
    (kR : ∀ (m : SegalGamma) M, SSet.KanComplex ((R.obj m).obj M))
    (cR : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((R.obj (0 : ℕ)).obj M)))
    (hS : IsSegalSpace (closedCells k (n := 1) R).zeroSlice)
    {σ' : F' ⟶ R'} {σ : F ⟶ R} (hσ : σ' ≍ σ) {τ' : A' ⟶ R'} {τ : A ⟶ R} (hτ : τ' ≍ τ) :
    ∃ j : ∀ d, (hoCat.map (closedCellsMap k (n := 1) σ)).obj (hoCat.mk (unitObject F d)) ≅
        (hoCat.map (loopValue A e τ)).obj (hoCat.mk (unitLoop A e)),
      ∀ {p' : ((F'.obj (1 : ℕ)).obj (op (loopIndex (k + 1) (zeroIndex 0)))) _⦋0⦌}
        {p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌} (_ : p' ≍ p)
        (h' : closedCells.HasUnitFaces (k + 1) F' (zeroIndex 0) p') (h : IsTotal F p)
        {d₀ d₁ : (onesCells k (n := 1) (F.obj (0 : ℕ))).Obj}
        (hs : edgeSource (ClosedCells.space k F) (ClosedCells.cell h.isClosed) =
          (closedCells k (n := 1) F).objZero (unitObject F d₀))
        (ht : edgeTarget (ClosedCells.space k F) (ClosedCells.cell h.isClosed) =
          (closedCells k (n := 1) F).objZero (unitObject F d₁))
        {l' : (iteratedLooping (k + 1) (n := 0) (A'.obj (1 : ℕ)) (gammaBase A' e' (1 : ℕ))).Obj}
        {l : ((unitLooping A e).homSpace (unitLoop A e) (unitLoop A e)).Obj} (_ : l' ≍ l),
        SSet.π₀.mk (objMap (closedCellsMap (k + 1) (n := 0) σ')
              (closedCells.ofCell (k + 1) F' (zeroIndex 0) p' h')) =
            SSet.π₀.mk (objMap (closedCellsMap (k + 1) (n := 0) τ')
              (objMap (closedCells.ofLoop (k + 1) (n := 0) A' e') l')) ↔
          (hoCat.map (closedCellsMap k (n := 1) σ)).map (ClosedCells.hom h.isClosed hs ht) ≫
              (j d₁).hom =
            (j d₀).hom ≫ (hoCat.map (loopValue A e τ)).map (hoCat.homMk l) := by
  obtain ⟨j, hj⟩ := exists_iso_forall_component_eq_iff (closedCells.ofZero k (n := 1) R)
    (kanComplex_onesCells_obj k _ (kR _)) (kanComplex_closedCells_obj k (n := 1) _ kR)
    (unitImage A e τ)
    (isWeakEquivalence_toUnit_onesCells_obj k (n := 1) _ cR) hS
  refine ⟨fun d => eqToIso (congrArg hoCat.mk (objMap_closedCellsMap_unitObject σ d)) ≪≫
    j (objMap (onesCellsMap k (n := 1) (σ.app (0 : ℕ))) d) ≪≫
      eqToIso (congrArg hoCat.mk (objMap_loopValue_unitLoop τ).symm),
    fun hp h' h d₀ d₁ hs ht l' l hl => (π₀_mk_eq_iff_component_eq hF hA he hR hσ hτ hp h' h hs ht
      hl).trans ((hj _ _ _ _).trans (comp_eqToIso_trans_iff
        (congrArg hoCat.mk (objMap_closedCellsMap_unitObject σ d₀))
        (congrArg hoCat.mk (objMap_closedCellsMap_unitObject σ d₁))
        (congrArg hoCat.mk (objMap_loopValue_unitLoop τ)) _ _
        (hoCat.map_map_homMk_of_eq _ _ _ _) (hoCat.map_map_homMk_of_eq _ _ _ _)))⟩

/-- The closed cells of dimension `k` of the resolution of a complete target are a Segal space. -/
theorem isSegalSpace_closedCells_resolution (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    IsSegalSpace (closedCells k (n := 1) (symmMonoidalFun.resolution A)).zeroSlice := by
  have hL := hA.iteratedLooping k (n := 1) (gammaBase A e (1 : ℕ))
  have kR : ∀ (m : SegalGamma) M, SSet.KanComplex (((symmMonoidalFun.resolution A).obj m).obj M) :=
    fun _ _ => inferInstance
  exact (isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerRight
    (curryMap (loopValue A e (symmMonoidalFun.resolutionUnit A)))
      ((evaluation _ _).obj (op (zeroIndex 0)))) (fun _ =>
        (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA _).comp
          (isWeakEquivalence_closedCellsMap_app k (symmMonoidalFun.resolutionUnit A) kA kR
            (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) _))
    (fun _ => hL.2.1 _) fun _ => kanComplex_closedCells_obj k _ kR _).1
      (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal hL.1)

section Value

variable {m m' : ℕ} (hm : m = m') {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{w} m}
  {H H' : SegalGamma ⥤ NUpleSimplicialSpace.{w} m'}

include hm in
/-- Equal functors have equal resolutions. -/
theorem resolution_heq (hG : G ≍ H) :
    symmMonoidalFun.resolution G ≍ symmMonoidalFun.resolution H := by
  subst hm hG
  rfl

include hm in
/-- Equal functors have equal maps to their resolutions. -/
theorem resolutionUnit_heq (hG : G ≍ H) :
    symmMonoidalFun.resolutionUnit G ≍ symmMonoidalFun.resolutionUnit H := by
  subst hm hG
  rfl

include hm in
/-- Equal homotopy coherent maps have equal strict models. -/
theorem strictify_heq (hG : G ≍ H) (hG' : G' ≍ H') {Z : (symmMonoidalFun G G').Obj}
    {Z' : (symmMonoidalFun H H').Obj} (hZ : Z ≍ Z') :
    symmMonoidalFun.strictify Z ≍ symmMonoidalFun.strictify Z' := by
  subst hm hG hG' hZ
  rfl

end Value

/-- A square of values at a closed cell does not depend on the names of its ends. -/
theorem map_hom_comp_iff {D : Type*} [Category D] (V : hoCat (closedCells k (n := 1) F) ⥤ D) {c : D}
    (s : c ⟶ c) {x x' y y' : (closedCells k (n := 1) F).Obj} (hx : x = x') (hy : y = y')
    (h : ClosedCells.IsClosed k F p)
    (hs : edgeSource (ClosedCells.space k F) (ClosedCells.cell h) =
      (closedCells k (n := 1) F).objZero x)
    (ht : edgeTarget (ClosedCells.space k F) (ClosedCells.cell h) =
      (closedCells k (n := 1) F).objZero y) (i : V.obj (hoCat.mk x') ≅ c)
    (j : V.obj (hoCat.mk y') ≅ c) :
    V.map (ClosedCells.hom h (hs.trans (congrArg _ hx)) (ht.trans (congrArg _ hy))) ≫ j.hom =
        i.hom ≫ s ↔
      V.map (ClosedCells.hom h hs ht) ≫
          (eqToIso (congrArg (fun t => V.obj (hoCat.mk t)) hy) ≪≫ j).hom =
        (eqToIso (congrArg (fun t => V.obj (hoCat.mk t)) hx) ≪≫ i).hom ≫ s := by
  subst hx hy
  simp

variable (F) in
/-- The closed cells of dimension `k` given by a cell of the unit part, for bordisms the manifolds
without points. -/
def IsUnitPart (x : (closedCells k (n := 1) F).Obj) : Prop :=
  ∃ d, x = objMap (closedCells.ofZero k (n := 1) F) d

/-- **The value at a closed cell of dimension `l = k + 1` in terms of dimension `k`.**  Let `Z` be a
homotopy coherent map of functors out of `Γ` to a complete target with contractible unit part.  The
values at the closed cells of dimension `k` in the unit part are identified with the iterated
identity of the unit, such that the value at a closed cell `p` of dimension `k + 1` is the loop `a`
exactly when the identifications carry the value at `p`, an arrow between two of these, to `a`. -/
theorem exists_iso_forall_isLoopValue_iff {l : ℕ} (hl : l = k + 1)
    {F' A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + l)} (hF : F' ≍ F) (hA : A' ≍ A)
    {e' : (A'.obj (0 : ℕ)).Obj} (he : e' ≍ e) {Z' : (symmMonoidalFun F' A').Obj}
    {Z : (symmMonoidalFun F A).Obj} (hZ : Z' ≍ Z)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (cS : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    ∃ j : ∀ x : {x // IsUnitPart F x},
        (hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z)).obj (hoCat.mk x.1) ≅
          (hoCat.map (symmMonoidalFun.loopComparison k (n := 1) A e)).obj
            (hoCat.mk (iteratedLooping.base k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))),
      ∀ {p' : ((F'.obj (1 : ℕ)).obj (op (loopIndex l (zeroIndex 0)))) _⦋0⦌}
        {p : ((F.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌} (_ : p' ≍ p)
        (_ : closedCells.HasUnitFaces l F' (zeroIndex 0) p') (h : IsTotal F p)
        (x y : {x // IsUnitPart F x})
        (hs : edgeSource (ClosedCells.space k F) (ClosedCells.cell h.isClosed) =
          (closedCells k (n := 1) F).objZero x.1)
        (ht : edgeTarget (ClosedCells.space k F) (ClosedCells.cell h.isClosed) =
          (closedCells k (n := 1) F).objZero y.1)
        {a' : (iteratedLooping l (n := 0) (A'.obj (1 : ℕ)) (gammaBase A' e' (1 : ℕ))).Obj}
        {a : ((iteratedLooping k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
          (iteratedLooping.base k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
          (iteratedLooping.base k (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))).Obj}
        (_ : a' ≍ a),
        symmMonoidalFun.IsLoopValue l Z' p' e' a' ↔
          (hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z)).map
              (ClosedCells.hom h.isClosed hs ht) ≫ (j y).hom =
            (j x).hom ≫
              (hoCat.map (symmMonoidalFun.loopComparison k (n := 1) A e)).map (hoCat.homMk a) := by
  subst hl
  have hm : 0 + (k + 1) = 1 + k := by omega
  obtain ⟨j, hj⟩ := exists_iso_forall_π₀_mk_eq_iff hF hA he (resolution_heq hm hA)
    (fun _ _ => inferInstance)
    (symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj A cA)
    (isSegalSpace_closedCells_resolution e kA cA cS) (strictify_heq hm hF hA hZ)
    (resolutionUnit_heq hm hA)
  refine ⟨fun x => eqToIso (congrArg (fun t =>
    (hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z)).obj (hoCat.mk t))
      x.2.choose_spec) ≪≫ j x.2.choose, fun {p' p} hp h' h x y hs ht a' a ha =>
    ((symmMonoidalFun.isLoopValue_iff (k := k + 1) Z' p' h' a').trans
      (symmMonoidalFun.isClosedValue_iff (k := k + 1) Z' _ _)).trans
        ((hj hp h' h (hs.trans (congrArg _ x.2.choose_spec))
          (ht.trans (congrArg _ y.2.choose_spec)) ha).trans (map_hom_comp_iff
            (hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z)) _ x.2.choose_spec
              y.2.choose_spec h.isClosed hs ht _ _))⟩

end HigherCat.ClosedArrow
