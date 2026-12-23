import Canon.Lemmas.Links2.Proofs.HigherCat.StrictAdjoints
import Canon.Lemmas.Links2.Proofs.HigherCat.NFoldSegal
import Canon.CobordismLurie.HomotopyBicategory.Proofs.CellsHypotheses
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.Bridge.Proofs.HigherCat.Completion.Rezk

/-!
# (∞, n)-categories with adjoints

There are two notions of an (∞, n)-category with adjoints. The first,
`Canon.MultiSimplicialSpace.HasAdjoints`, asks for units and counits between strict composites of
1-morphisms, and then for adjoints in every strict space of morphisms. The second,
`HigherCat.HasAdjoints`, asks for units and counits on a 4-simplex, in every dimension. They agree
for injectively fibrant complete n-fold Segal spaces, where the strict spaces of morphisms of the
first notion are the homotopy fibres.

## Main results

* `Published2.Links.HigherCat.exists_rightAdjoint_iff`, `exists_leftAdjoint_iff`: a single morphism.
* `Published2.Links.HigherCat.hasAdjointsForOneMorphisms_iff`: all 1-morphisms.
* `Published2.Links.HigherCat.hasAdjoints_iff`: all dimensions.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open Canon.MultiSimplicialSpace

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {x y : X.Object}

/-- A map of bisimplicial spaces preserves adjoint pairs. -/
theorem isAdjointPair_mapPoint {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y')
    {l r : levelPoint Y 1} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (mapPoint φ l) (mapPoint φ r) :=
  exists_simplex_edges_map φ (fun _ hω => UnitCounitCell.map φ hω) 1 2 2 3 _ _ h

/-- Isomorphisms of bisimplicial spaces preserve and reflect having adjoints. -/
theorem exists_isAdjointPair_iff_of_iso {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
    (e : Y ≅ Y') {f : levelPoint Y 1} {f' : levelPoint Y' 1} (hf : mapPoint e.hom f = f') :
    ((∃ r, AdmitsAdjoints.IsAdjointPair Y f r) ↔ ∃ r, AdmitsAdjoints.IsAdjointPair Y' f' r) ∧
      ((∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ↔
        ∃ l, AdmitsAdjoints.IsAdjointPair Y' l f') := by
  subst hf
  have h : mapPoint e.inv (mapPoint e.hom f) = f :=
    congrArg (fun t : Y ⟶ Y => mapPoint t f) e.hom_inv_id
  refine ⟨⟨fun ⟨_, H⟩ => ⟨_, isAdjointPair_mapPoint e.hom H⟩, fun ⟨r, H⟩ => ⟨mapPoint e.inv r, ?_⟩⟩,
    fun ⟨_, H⟩ => ⟨_, isAdjointPair_mapPoint e.hom H⟩, fun ⟨l, H⟩ => ⟨mapPoint e.inv l, ?_⟩⟩
  · have := isAdjointPair_mapPoint e.inv H
    rwa [h] at this
  · have := isAdjointPair_mapPoint e.inv H
    rwa [h] at this

variable (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
  (hC : SatisfiesCSS X ⟨1, by omega⟩)

section Rows

include hN in
theorem isSegalSpace_firstTwo_row (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((firstTwo X).obj a) :=
  .of_iso ((firstTwoIso X).symm.app a)
    ((isNFoldSegal_of_canon hN).1.isSegalSpace_cells_row (by omega) a)

include hN in
theorem isSegalSpace_firstTwo_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b) :=
  .of_iso (Functor.isoWhiskerRight (firstTwoIso X).symm ((evaluation _ _).obj b))
    ((isNFoldSegal_of_canon hN).1.isSegalSpace_cells_column one_pos (by omega) b)

include hC in
theorem isCompleteSegalSpace_firstTwo_row (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((firstTwo X).obj a) :=
  .of_iso ((firstTwoIso X).symm.app a)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) hC a)

end Rows

include hX hN hC

/-- **A morphism of an injectively fibrant n-fold Segal space, complete in its second direction,
has a right adjoint exactly if it has one in the official sense.** -/
theorem exists_rightAdjoint_iff (f : (Hom x y).Object) :
    (∃ g : (Hom y x).Object, Canon.MultiSimplicialSpace.IsAdjointPair f g) ↔
      ∃ r, AdmitsAdjoints.IsAdjointPair (NUpleSimplicialSpace.cells 1 X)
        (cellPoint (k := 1) f.1) r :=
  (exists_isAdjointPair_right_iff hX hN (isSegalSpace_firstTwo_row hN)
    (isSegalSpace_firstTwo_column hN) (isCompleteSegalSpace_firstTwo_row hC _)
    (isCompleteSegalSpace_firstTwo_row hC _) f).trans
      (exists_isAdjointPair_iff_of_iso (firstTwoIso X) (firstTwoIso_cellVertex f.1)).1

/-- **A morphism of an injectively fibrant n-fold Segal space, complete in its second direction,
has a left adjoint exactly if it has one in the official sense.** -/
theorem exists_leftAdjoint_iff (f : (Hom x y).Object) :
    (∃ g : (Hom y x).Object, Canon.MultiSimplicialSpace.IsAdjointPair g f) ↔
      ∃ l, AdmitsAdjoints.IsAdjointPair (NUpleSimplicialSpace.cells 1 X) l
        (cellPoint (k := 1) f.1) :=
  (exists_isAdjointPair_left_iff hX hN (isSegalSpace_firstTwo_row hN)
    (isSegalSpace_firstTwo_column hN) (isCompleteSegalSpace_firstTwo_row hC _)
    (isCompleteSegalSpace_firstTwo_row hC _) f).trans
      (exists_isAdjointPair_iff_of_iso (firstTwoIso X) (firstTwoIso_cellVertex f.1)).2

omit hX hN hC in
/-- Every 1-simplex is a morphism between objects. -/
theorem exists_hom_eq {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 1)} (s : X.Simplices 1) :
    ∃ (x y : X.Object) (g : (Hom x y).Object), g.1 = s := by
  obtain ⟨x, hx⟩ := exists_lineObject_eq (simplexVertex 0 s)
  obtain ⟨y, hy⟩ := exists_lineObject_eq (simplexVertex 1 s)
  exact ⟨x, y, exists_hom_of_vertices s hx.symm hy.symm⟩

omit hX hN hC in
/-- Every cell of dimension one is a morphism between objects. -/
theorem exists_cellPoint_eq (f : levelPoint (NUpleSimplicialSpace.cells 1 X) 1) :
    ∃ (x y : X.Object) (g : (Hom x y).Object), cellPoint (k := 1) g.1 = f := by
  let r : Canon.MultiSimplex.cell 1 (n + 2) ⟶ (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) :=
    fun i => eqToHom (cell_eq_cellIndex 1 (n + 2) i).symm
  obtain ⟨x, y, g, hg⟩ := exists_hom_eq (X := X) ((X.map r.op).app (op ⦋0⦌) f)
  refine ⟨x, y, g, ?_⟩
  rw [hg]
  refine (map_map_app X r _ f).trans ?_
  rw [show cellMor 1 (n + 2) ≫ r = 𝟙 _ from funext fun i => by simp [cellMor, r],
    op_id, X.map_id]
  rfl

/-- **The two notions of adjoints for 1-morphisms agree** for injectively fibrant n-fold Segal
spaces that are complete in their second direction. -/
theorem hasAdjointsForOneMorphisms_iff :
    HasAdjointsForOneMorphisms X ↔ AdmitsAdjoints 1 X := by
  constructor
  · intro h f
    obtain ⟨x, y, g, rfl⟩ := exists_cellPoint_eq f
    exact ⟨(exists_leftAdjoint_iff hX hN hC g).1 (h x y g).2,
      (exists_rightAdjoint_iff hX hN hC g).1 (h x y g).1⟩
  · exact fun h x y f => ⟨(exists_rightAdjoint_iff hX hN hC f).2 (h _).2,
      (exists_leftAdjoint_iff hX hN hC f).2 (h _).1⟩

omit hX hN hC

/-- Adjoints for `j`-morphisms are invariant under levelwise weak equivalences of spaces with Kan
levels that are complete in the next direction. -/
theorem admitsAdjoints_iff_of_isWeakEquivalence {N j : ℕ} (hj : j < N)
    {C C' : NUpleSimplicialSpace.{0} N} (φ : C ⟶ C')
    (hφ : ∀ K, _root_.HigherCat.IsWeakEquivalence (φ.app K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (kC' : ∀ K, SSet.KanComplex (C'.obj K)) (hC : SatisfiesCSS C ⟨j, hj⟩)
    (hC' : SatisfiesCSS C' ⟨j, hj⟩) : AdmitsAdjoints j C ↔ AdmitsAdjoints j C' := by
  have key : ∀ {D : NUpleSimplicialSpace.{0} N} (_ : ∀ K, SSet.KanComplex (D.obj K))
      (_ : SatisfiesCSS D ⟨j, hj⟩), AdmitsAdjoints j D ↔ AdmitsAdjointCells (D.cells j) :=
    fun kD hD => ⟨CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj hD _),
      fun h => h.admitsAdjoints kD⟩
  rw [key kC hC, key kC' hC']
  exact admitsAdjointCells_cells_iff j φ kC kC' hφ

/-- **The two notions of an (∞, n)-category with adjoints agree**, for injectively fibrant complete
n-fold Segal spaces. -/
theorem hasAdjoints_iff {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}
    (hX : Canon.IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace) :
    X.HasAdjoints ↔ HigherCat.HasAdjoints X := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ _ _ h => absurd h (by omega), fun _ => trivial⟩
  | one => exact ⟨fun _ _ _ h => absurd h (by omega), fun _ => trivial⟩
  | more n _ ih =>
    have hC' := isCompleteNFoldSegalSpace_iff.1 hC
    have key : ∀ (x y : X.Object) (j : ℕ), j < n + 1 →
        (AdmitsAdjoints j (Hom x y) ↔ AdmitsAdjoints j (NUpleSimplicialSpace.homSpace X x y)) :=
      fun x y j hj =>
        have h := isCompleteNFoldSegalSpace_iff.1 (hC.hom hX x y)
        have h' := RecursiveAdjoints.isCompleteNFoldSegal_homSpace hC' x y
        admitsAdjoints_iff_of_isWeakEquivalence hj _ (isWeakEquivalence_homTo hX x y)
          (fun K => h.2.1 K.unop) (fun K => h'.2.1 K.unop) (h.2.2 _) (h'.2.2 _)
    refine (and_congr (hasAdjointsForOneMorphisms_iff hX hC.1 (hC'.2.2 _))
      (forall₂_congr fun x y => ih (isInjectivelyFibrant_hom x y hX) (hC.hom hX x y))).trans
        ⟨fun h j hj hjn => ?_, fun h => ⟨h 1 one_pos (by omega), fun x y j hj hjn => ?_⟩⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      obtain rfl | hk := Nat.eq_zero_or_pos k
      · exact h.1
      · exact (RecursiveAdjoints.admitsAdjoints_succ_iff hC' hk (by omega)).2 fun x y =>
          (key x y k (by omega)).1 (h.2 x y k hk (by omega))
    · exact (key x y j hjn).2 ((RecursiveAdjoints.admitsAdjoints_succ_iff hC' hj hjn).1
        (h (j + 1) (by omega) (by omega)) x y)

end Published2.Links.HigherCat
