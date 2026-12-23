import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors

/-!
# Universal arrows to exact functors, from the homotopy category

Let `G : D ⟶ C` be a functor of stable quasicategories that keeps zero objects and pushout
squares. An arrow `η : c ⟶ G d` through which, in the homotopy categories, every arrow from `c` to
a value of `G` factors, `d` having only invertible endomorphisms under it, is then strongly
initial in `c / G`: universality can be tested on homotopy classes (compare Nguyen, Raptis and
Schrade, *Adjoint functor theorems for ∞-categories*, Theorem 3.3.1).

## Main results

* `InfinityCat.isRightExact_op_of_map_pushoutSquares`: the opposite of `G` is right exact.
* `InfinityCat.isStronglyInitial_underObjects_of_homMk`: the criterion, for every object under
  `c` with such an arrow.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The opposite of a map of stable quasicategories that keeps zero objects and pushout squares
is right exact. -/
theorem isRightExact_op_of_map_pushoutSquares (hD : IsStableCategory D) (hC : IsStableCategory C)
    (G : D ⟶ C) (hG₀ : ∀ z, IsZeroVertex D z → IsZeroVertex C (G.app _ z))
    (hG : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ G))
          ((unitSquareTriangle 1 0).map (w ≫ G))) :
    SSet.IsRightExact (opFunctor.map G) := by
  refine isRightExact_of_map_pullbackSquares (isStableCategory_op hD) (isStableCategory_op hC) _
    (fun z hz => ?_) fun w hw => ?_
  · obtain ⟨v, rfl⟩ := opObjEquiv.symm.surjective z
    have := hC.quasicategory
    have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
    exact isStronglyInitial_of_isHomInitial
      ((isZeroVertex_op_iff _).2 (hG₀ v ((isZeroVertex_op_iff v).1 hz))).1
  · obtain ⟨z, rfl⟩ : ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, opSquare z = w :=
      ⟨opSquare w ≫ opFunctorCompOpFunctorIso.hom.app D, by
        ext d ⟨s, t⟩
        refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
        · refine SSet.stdSimplex.ext _ _ fun l => ?_
          exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
    have := hC.quasicategory
    have := hD.quasicategory
    have h := (isPushoutSquare_iff_opSquare (z ≫ G)).1
      (hG z ((isPushoutSquare_iff_opSquare z).2 hw))
    exact h

/-- The vertex of the objects over `c` in the opposite given by an object under `c` is the point
of the opposite of its arrow. -/
theorem underObjectsOpIso_hom_app (G : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌}
    (η : Edge c (G.app _ d)) {v : (underObjects G c) _⦋0⦌}
    (hb : (underObjects.base G c).app _ v = d)
    (hv : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      underObjects.homotopy (SSet.yonedaEquiv.symm v) = SSet.yonedaEquiv.symm η.edge) :
    (underObjectsOpIso G c).hom.app _ (opObjEquiv.symm v) =
      SSet.yonedaEquiv (overObjects.pointOfEdge (F := opFunctor.map G) (opEdge η)) := by
  refine overObjects.eq_yonedaEquiv_pointOfEdge _ ?_ ?_
  · change (underObjectsToOverOp G c ≫ overObjects.base _ _).app _ (opObjEquiv.symm v) = _
    rw [underObjectsToOverOp, overObjects.mk_base]
    exact congrArg opObjEquiv.symm hb
  · rw [← SSet.yonedaEquiv_symm_comp, overObjects.homotopy_comp]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg opObjEquiv.symm (show SSet.yonedaEquiv _ = η.edge from
      (congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ _)))
    rw [show underObjects.homotopy (SSet.yonedaEquiv.symm v) =
      (SSet.yonedaEquiv.symm v ▷ Δ[1]) ≫ underObjects.homotopy (𝟙 _) by
        rw [← underObjects.homotopy_comp, Category.comp_id]]
    change (((SSet.yonedaEquiv.symm (opObjEquiv.symm v : (underObjects G c).op _⦋0⦌)) ▷ Δ[1]) ≫
      overObjects.homotopy (underObjectsToOverOp G c)).app _ _ = _
    rw [underObjectsToOverOp, overObjects.homotopy_mk]
    refine congrArg (fun z => opObjEquiv.symm ((underObjects.homotopy (𝟙 _)).app _ z))
      (Prod.ext ?_ ?_)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (underObjects G c).map φ.op v)
        (Subsingleton.elim _ _)
    · exact asOrderHom_injective fun l => by fin_cases l <;> rfl

/-- **An object under `c` whose arrow to the value of an exact functor is universal in the
homotopy categories is strongly initial.** -/
theorem isStronglyInitial_underObjects_of_homMk [Quasicategory C] [Quasicategory D]
    (hD : IsStableCategory D) (hC : IsStableCategory C) (G : D ⟶ C)
    (hG₀ : ∀ z, IsZeroVertex D z → IsZeroVertex C (G.app _ z))
    (hG : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ G))
          ((unitSquareTriangle 1 0).map (w ≫ G)))
    {c : C _⦋0⦌} {d : D _⦋0⦌} (η : Edge c (G.app _ d))
    (hsurj : ∀ (x : D _⦋0⦌) (δ : Edge c (G.app _ x)), ∃ f : Edge d x,
      HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (f.map G).toTruncated =
        HomotopyCategory.homMk δ.toTruncated)
    (hend : ∀ f : Edge d d,
      HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (f.map G).toTruncated =
        HomotopyCategory.homMk η.toTruncated → IsIso (HomotopyCategory.homMk f.toTruncated))
    {v : (underObjects G c) _⦋0⦌} (hb : (underObjects.base G c).app _ v = d)
    (hv : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      underObjects.homotopy (SSet.yonedaEquiv.symm v) = SSet.yonedaEquiv.symm η.edge) :
    IsStronglyInitial v := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have hre := (isRightExact_iff_isColimitCocone _).1
    (isRightExact_op_of_map_pushoutSquares hD hC G hG₀ hG)
  have hu : IsStronglyFinal
      (SSet.yonedaEquiv (overObjects.pointOfEdge (F := opFunctor.map G) (opEdge η))) := by
    refine overObjects.isStronglyFinal_pointOfEdge (opFunctor.map G)
      (fun n => hasColimitsOfShape_of_hasFiniteColimits
        (hasFiniteColimits_of_stable (isStableCategory_op hD)) _)
      (fun n _ _ h => hre _ _ _ h) (opEdge η) (fun x δ => ?_) fun f hf => ?_
    · obtain ⟨x₀, rfl⟩ := opObjEquiv.symm.surjective x
      obtain ⟨δ₀, rfl⟩ : ∃ δ₀ : Edge c (G.app _ x₀), opEdge δ₀ = δ := exists_opEdge_eq δ
      obtain ⟨f, hf⟩ := hsurj x₀ δ₀
      exact ⟨opEdge f, (TwoCells.nonempty_compStruct_iff _ _ _).1
        ((nonempty_compStruct_opEdge_iff η (f.map G) δ₀).2
          ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf))⟩
    · obtain ⟨f₀, rfl⟩ : ∃ f₀ : Edge d d, opEdge f₀ = f := exists_opEdge_eq f
      have h := hend f₀ ((TwoCells.nonempty_compStruct_iff _ _ _).1
        ((nonempty_compStruct_opEdge_iff η (f₀.map G) η).1
          ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf)))
      exact (isInvertibleEdge_iff_isIso_class _).1
        ((isInvertibleEdge_opEdge_iff f₀).2 ((isInvertibleEdge_iff_isIso_class _).2 h))
  rw [← underObjectsOpIso_hom_app G η hb hv] at hu
  have h := hu.app_of_isIso (φ := (underObjectsOpIso G c).inv)
  rw [← NatTrans.comp_app_apply, Iso.hom_inv_id] at h
  exact (isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.hom.app _) v).2
    ((isStronglyFinal_iff_isStronglyInitial_op _).1 h)

end InfinityCat
