/-
The bordisms of dimensions one, two and three are the loops of framed bordisms at the empty
manifold.
-/
import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary
import Canon.Lemmas.FurtherTheory.BordismLooping.CellLift
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEndsSimplex

/-!
# Closed 1-manifolds and bordisms between them as loops

The 2-category of 3-framed bordisms of dimensions one, two and three consists of the closed
1-manifolds, the bordisms between them and the bordisms between those.  Cut in three directions
these are the 3-framed bordisms whose ends in the first direction are empty.  The looping
`HigherFusion.framedBordLoop` of all bordisms at the empty manifold is equivalent to them.

## Main results

* `HigherFusion.exists_isWeakEquivalence_framedBordLoop`.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

variable {m : ℕ} {M : (Fin 3 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- A tuple of framed bordisms has no entries when its manifolds are empty. -/
theorem noEntries_framedBordThree_iff (p : (((framedBordThree.{u}).obj m).obj M).obj L) :
    ((noEntries framedBordThree.{u} m).app M).app L p = p ↔ ∀ β : Fin m, p.down.1.2 β = ∅ := by
  have h (β : Fin m) :
      (ULift.down (((noEntries framedBordThree.{u} m).app M).app L p)).1.2 β = ∅ :=
    Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0
  exact ⟨fun e β => e ▸ h β, fun e => ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (funext fun β => (h β).trans (e β).symm)))⟩

/-- A tuple of bordisms has no entries when its manifolds are empty. -/
theorem noEntries_pBordGamma_iff (p : (((PBordGamma 3 3).obj m).obj M).obj L) :
    ((noEntries (PBordGamma 3 3) m).app M).app L p = p ↔
      ∀ β : Fin m, PBordGamma.total p β = ∅ :=
  ⟨fun e β => e ▸ PBordGamma.total_noEntries (n := 2) (k := 1) p β, fun e => PBordGamma.ext rfl
    (funext fun β => (PBordGamma.total_noEntries (n := 2) (k := 1) p β).trans (e β).symm)⟩

/-- A tuple of framed bordisms has empty boundary in the first direction exactly when the bordisms
without their framings have. -/
theorem hasEmptyBoundary_iff_forget (p : (((framedBordThree.{u}).obj m).obj M).obj L) :
    HasEmptyBoundary 1 framedBordThree.{u} m M L p ↔
      HasEmptyBoundary (n := 2) 1 (PBordGamma 3 3) m M L
        ((((PBordFrGamma.forget 3 3).app m).app M).app L p.down) := by
  refine forall₂_congr fun M' φ => forall₃_congr fun i hi hφ => ?_
  refine (noEntries_framedBordThree_iff _).trans (Iff.trans (forall_congr' fun β => ?_)
    (noEntries_pBordGamma_iff _).symm)
  have h : (((PBordGamma 3 3).obj m).map φ).app L
      ((((PBordFrGamma.forget 3 3).app m).app M).app L p.down) =
        (((PBordFrGamma.forget 3 3).app m).app M').app L
          (((framedBordThree.{u}).obj m).map φ |>.app L p).down :=
    congrArg (fun t => t.app L p.down) (((PBordFrGamma.forget 3 3).app m).naturality φ).symm
  rw [h]
  exact Set.image_eq_empty.symm

/-- The tuples with empty boundary form a componentwise inclusion. -/
theorem isComponentwiseMono_framedBordThree (m : SegalGamma) (M : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono (((emptyBoundaryIncl 1 framedBordThree.{u}).app m).app M) := by
  refine ⟨fun _ _ _ h => Subtype.ext h, fun L s v ⟨⟨w, hw⟩, e⟩ => ⟨⟨s, ?_⟩, rfl⟩⟩
  obtain rfl : w = (((framedBordThree.{u}).obj m).obj M).map v.op s := e
  refine (hasEmptyBoundary_iff_forget _).2 (PBordGamma.hasEmptyBoundary_of_map _ v.op ?_)
  rw [← NatTrans.naturality_apply (((PBordFrGamma.forget 3 3).app m).app M) v.op s.down]
  exact (hasEmptyBoundary_iff_forget _).1 hw

/-- The loops of the tuples with empty boundary, in the loops of all tuples. -/
abbrev emptyLoopIncl :
    loopGamma 1 (emptyBoundary 1 framedBordThree.{u})
      (emptyBoundaryObj 1 framedBordThree emptyBordBase) ⟶ framedBordLoop.{u} :=
  loopGammaMap 1 (emptyBoundaryIncl 1 framedBordThree) rfl

/-- **The simplices with empty ends are equivalent to the looping.** -/
theorem isWeakEquivalence_emptyEndsLoop (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((emptyEndsLoop.{u}).app m).app K) := by
  have h (q : SimplexCategoryᵒᵖ) : IsIso ((((emptyLoopIncl.{u}).app m).app K).app q) :=
    (isIso_iff_bijective _).2 (bijective_iteratedLoopingMap_app 1 _
      (isComponentwiseMono_framedBordThree m) (isFull_emptyBoundaryIncl framedBordThree m)
      (objMap_app_gammaBase_of_eq _ rfl m) K.unop q.unop)
  have : IsIso (((emptyLoopIncl.{u}).app m).app K) := NatIso.isIso_of_isIso_app _
  exact (FurtherTheory.isWeakEquivalence_cellLift emptyContraction m K).comp
    (isWeakEquivalence_of_isIso _)

/-- **The bordisms of dimensions one, two and three are the loops at the empty manifold.**  Let `B`
be the part of the 3-framed bordisms, cut in three directions, that lies at the levels `(1, k₀, k₁)`
and whose two ends in the first direction are empty: the closed 1-manifolds, the bordisms between
them and the bordisms between those, cut in two directions.  The looping `framedBordLoop` is
equivalent to `B` by weak homotopy equivalences, natural in the levels and in `Γ`. -/
theorem exists_isWeakEquivalence_framedBordLoop :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)
      (i : B ⟶ framedBordThree.{u} ⋙ (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor 1).op)
      (f : B ⟶ framedBordLoop.{u}),
      (∀ (m : ℕ) (k : Fin 2 → SimplexCategory) (L : SimplexCategoryᵒᵖ),
        Function.Injective (((i.app m).app (op k)).app L) ∧
        ∀ p, p ∈ Set.range (((i.app m).app (op k)).app L) ↔ ∀ j : Fin 2,
          ((((PBordFrGamma 3 3).obj m).map ((consFunctor 2).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 k) : (⦋0⦌, k) ⟶ (⦋1⦌, k))).op).app L
              p.down).1.2 = fun _ => ∅) ∧
      ∀ (m : ℕ) (k : Fin 2 → SimplexCategory), IsWeakEquivalence ((f.app m).app (op k)) := by
  refine ⟨_, Functor.whiskerRight (emptyBoundaryIncl 1 framedBordThree) _, emptyEndsLoop,
    fun m k L => ⟨fun _ _ h => Subtype.ext h, fun p => ⟨?_, fun h => ?_⟩⟩,
    fun m k => isWeakEquivalence_emptyEndsLoop m (op k)⟩
  · rintro ⟨q, rfl⟩
    exact hasEmptySimplexEnds_of_hasEmptyBoundary q.2
  · exact ⟨⟨p, HasEmptySimplexEnds.hasEmptyBoundary h⟩, rfl⟩

end HigherFusion
