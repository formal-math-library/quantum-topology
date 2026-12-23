import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Stable.SquaresOpposite
import Canon.Lemmas.InfinityCat.Stable.SuspensionCriterion

/-!
# Stability from the loop functor

A quasicategory with a zero object and fibres whose loop functor is an equivalence is stable: its
opposite has cofibres and an invertible suspension (Lurie, *Higher algebra*, Corollary 1.4.2.27).

## Main result

* `InfinityCat.isStableCategory_of_loop`: stability from the loop functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C : SSet.{u}} [Quasicategory C]

/-- **A quasicategory with a zero object and fibres in which the loop functor is an equivalence is
stable.** -/
theorem isStableCategory_of_loop (h₀ : ∃ c, IsZeroVertex C c)
    (hfib : ∀ {x y : C _⦋0⦌} (f : Edge x y), ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hL : IsEquivalence ((loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0))) :
    IsStableCategory C := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc⟩ := h₀
  have hop : IsStableCategory C.op := by
    refine isStableCategory_of_suspension ⟨_, (isZeroVertex_op_iff c).2 hc⟩ (fun {x'' x} g => ?_) ?_
    · obtain ⟨w, hg, hw, hpb⟩ := hfib (unopEdge g)
      let z := opSquare w
      have he : z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge := by
        rw [opSquare_app_upperEdge, hg]
        exact opObjEquiv.symm_apply_apply g.edge
      obtain rfl : z.app _ (unitSquareVertex 0 0) = x'' :=
        ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
          ((congrArg (C.op.δ 1) he).trans g.src_eq)
      obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
        ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
          ((congrArg (C.op.δ 0) he).trans g.tgt_eq)
      obtain rfl : (unitSquareEdge 0 0 1 0).map z = g := Edge.ext he
      exact ⟨_, _, _, _, _, _, _, _, isZeroVertex_opSquare.2 hw,
        (isPullbackSquare_iff_opSquare w).1 hpb⟩
    · obtain ⟨e, he, he'⟩ := exists_isIso_opFullSubcomplex (squaresOpIso C)
        (P := {F | IsExactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)})
        (Q := {F | IsCoexactTriangle C.op F ∧ IsZeroVertex C.op (squareCorner C.op F 1 0)})
        fun v => by
          simp only [Set.mem_ofPred_eq, IsCoexactTriangle, IsExactTriangle, squareCorner]
          rw [homOfVertex_squaresOpIso, ← isPullbackSquare_iff_opSquare, opSquare_app_vertex,
            opSquare_app_vertex, isZeroVertex_op_iff, isZeroVertex_op_iff]
          rfl
      have : IsIso e := he
      have : Quasicategory (loopDiagrams C : SSet.{u}) :=
        quasicategory_fullSubcomplex {F | IsExactTriangle C F ∧
          IsZeroVertex C (squareCorner C F 1 0)}
      have : Quasicategory (fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1] : SSet.{u})).obj C)
          {F | IsExactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)} : SSet.{u}).op :=
        SSet.JoyalHorn.quasicategory_op
      have : Quasicategory (suspensionDiagrams C.op : SSet.{u}) :=
        quasicategory_fullSubcomplex {F | IsCoexactTriangle C.op F ∧
          IsZeroVertex C.op (squareCorner C.op F 1 0)}
      have hcorner : (squaresOpIso C).hom ≫ SSet.evalAt C.op (unitSquareVertex 1 1) =
          opFunctor.map (SSet.evalAt C (unitSquareVertex 0 0)) := by
        rw [← ihomOpIso_hom_evalAt]
        change ((ihomOpIso _ C).hom ≫ (MonoidalClosed.pre squareReverse.{u}).app C.op) ≫ _ = _
        rw [Category.assoc]
        refine congrArg ((ihomOpIso _ C).hom ≫ ·) ?_
        rw [comp_evalAt, MonoidalClosed.uncurry_pre, SSet.evalAt, lift_whiskerRight_assoc,
          const_comp]
        refine congrArg (fun q => lift (SSet.const q) (𝟙 _) ≫ _) (congrArg opObjEquiv.symm ?_)
        refine Prod.ext ?_ ?_ <;> exact SSet.stdSimplex.ext _ _ fun _ => rfl
      refine IsEquivalence.of_comp_left (isEquivalence_of_isIso e)
        ((congrArg IsEquivalence ?_).mp hL.op)
      refine Eq.symm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he').trans ?_))
      rw [Category.assoc, hcorner, ← opFunctor.map_comp]
      rfl
  exact isStableCategory_of_iso (opFunctorCompOpFunctorIso.app C) (isStableCategory_op hop)

end InfinityCat
