import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.Lemmas.Bordism.Higher.EmptyComponents
import Canon.Lemmas.Bordism.Higher.EmptyPart
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty

/-!
# The objects of the bordisms of positive dimension

The only objects of the framed bordisms of positive dimension are the empty 0-manifolds, which
differ in their intervals. So the space of these objects is weakly contractible, with all the higher
cells on them that are identities.

* `HigherFusion.positiveBord_entry_eq_empty`: a cell on objects is a tuple of empty bordisms.
* `HigherFusion.isWeakEquivalence_toUnit_positiveBord`: the spaces of these cells are contractible.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  CartesianMonoidalCategory Bundle

namespace HigherBord.PBordStrGamma

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- An entry of a tuple of bordisms with a single interval in the first direction is empty as soon
as one of its objects is, the image of the tuple under a Segal morphism. -/
theorem eq_empty_of_segalMorphism {m : ℕ} {K : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    (hK : (K.unop 0).len = 0) {L : SimplexCategoryᵒᵖ}
    (s : (((PBordStrGamma F E n (d + 1)).obj m).obj K).obj L) (β : Fin m)
    (φ : K ⟶ op (zeroIndex (d + 1))) (v : L ⟶ op ⦋0⦌)
    (h : ((((PBordStrGamma F E n (d + 1)).map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌)
      ((((PBordStrGamma F E n (d + 1)).obj m).map φ).app (op ⦋0⦌)
        ((((PBordStrGamma F E n (d + 1)).obj m).obj K).map v s))).1.2 0 = ∅) : s.1.2 β = ∅ := by
  let p : StableStrTuple F E n (d + 1) m (fun i => (K.unop i).len) L.unop.len := s
  let q := (p.spatial v.unop.toOrderHom).reindex fun i => (φ.unop i).toOrderHom
  have h1 : (q.gamma (SegalGamma.segalMorphism m β).hom.toFun).1.2 0 = ∅ := h
  have h2 : q.1.2 β = ∅ := Set.subset_empty_iff.1 fun x hx =>
    h1.le (Set.mem_iUnion₂_of_mem (i := β) (j := if_pos rfl) hx)
  have h3 : (p.spatial v.unop.toOrderHom).1.2 β = ∅ :=
    StableStrTuple.eq_empty_of_reindex (i := 0) hK _
      (fun _ _ i hi => absurd hi (Fin.not_lt_zero i)) _
      (fun i hi => absurd hi (Fin.not_lt_zero i)) h2
  exact (StableStrTuple.spatial_eq_empty_iff p _ β).1 h3

end HigherBord.PBordStrGamma

namespace HigherFusion

/-- In the framed bordisms of positive dimension, every cell whose first index is zero is a tuple of
empty bordisms. -/
theorem positiveBord_entry_eq_empty {m : SegalGamma} {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hK : (K.unop 0).len = 0) {L : SimplexCategoryᵒᵖ} (s : ((positiveBord.obj m).obj K).obj L)
    (β : Fin m) : s.1.1.2 β = ∅ :=
  PBordStrGamma.eq_empty_of_segalMorphism hK s.1 β
    (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0)
    (SimplexCategory.const ⦋0⦌ L.unop 0).op
    (congrFun ((s.2 (SegalGamma.segalMorphism m β) _).1 _) 0)

/-- A tuple of empty bordisms is a cell of the framed bordisms of positive dimension. -/
theorem emptySimplex_mem_positiveBord {m : ℕ} {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (I : ∀ i : Fin 3, IntSimplex (K.unop i).len L.unop.len) :
    PBordStrGamma.emptySimplex _ _ 3 m I ∈
      (subGammaLevel (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} Set.univ m K).obj L := by
  refine fun g v => ⟨fun φ => funext fun j => ?_, fun _ => trivial⟩
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨β, _, hx⟩ := Set.mem_iUnion₂.1 hx
  exact hx.1

/-- The space of the objects of the framed bordisms of positive dimension is weakly contractible, at
every level of the remaining directions and for tuples of any length. -/
theorem isWeakEquivalence_toUnit_positiveBord (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((positiveBord.obj m).curry _⦋0⦌).obj K)) := by
  let K' : (Fin 3 → SimplexCategory)ᵒᵖ := op ((consFunctor 2).obj (⦋0⦌, K.unop))
  refine isWeakEquivalence_toUnit_of_retract (B := (IntN 3).obj K')
    (((subGamma.ι _ _ _).app m).app K' ≫ PBordStrGamma.intervalsMap _ _ 3 m K')
    { app := fun L => TypeCat.ofHom fun I => ⟨_, emptySimplex_mem_positiveBord (K := K') I⟩
      naturality := fun _ _ _ => rfl } ?_ (IntN.isWeakEquivalence_toUnit 3 K')
  ext L s
  exact Subtype.ext (Subtype.ext (Prod.ext rfl
    (funext fun β => (positiveBord_entry_eq_empty rfl s β).symm)))

end HigherFusion
