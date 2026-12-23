import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut

/-!
# Points of position zero have trivial modification

At position zero the trivialisation, moved by a point of the group on the whole disc, extends over
the points, so it extends itself.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.UnitLocus.mem_unitLocus_of_hasPosition_zero`: position zero lies in the unit
  locus.
* `LanglandsTheory.UnitLocus.not_hasPosition_zero_of_avoiding`: no point avoiding the unit locus
  specialises to one of position zero.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  MonoidalCategory CartesianMonoidalCategory FactorisationOperation
open scoped MonObj

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

omit [Algebra.FiniteType k H] in
/-- The zero cocharacter has value one. -/
theorem cocharacterPoint_zero {R : CommAlgCat.{u} k} (v : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P (0 : Λ →+ ℤ) v = 1 := by
  have h := cocharacterPoint_add (P := P) (0 : Λ →+ ℤ) 0 v
  rw [add_zero] at h
  exact left_eq_mul.1 h

/-- **A point of position zero has trivial modification.** -/
theorem isTrivialModification_of_hasPosition_zero (A : RootedGrassmannianPoint k H X 0)
    (h : A.HasPosition P 0) : IsTrivialModification A := by
  obtain ⟨-, s, hs, a, ϖ, v, -, -, hb⟩ := hasPosition_iff_shape.1 h
  let C := A.point.chain
  let h₁ := (ChainPoint.endNode A.isHecke).around_le_offPoints
    (Set.univ : Set (Label C.operation))
  let r := C.restrict h₁
  let F := ChainMoves.sectionAt A.startNode_le_offNode A.frame A.frame_proj
  let E := ChainMoves.sectionAt h₁ s hs
  have hE₁ : E ≫ r.hom = _ := ChainMoves.sectionAt_restrict h₁ s hs
  have hEF : _ = E := ((C.torsor _).action.act_mul F _ _).symm.trans hb
  let T := C.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)
  rw [cocharacterPoint_zero, GrpObj.RightAction.act_one_point] at hEF
  refine ⟨lift s a⁻¹ ≫ T.act, F, ?_, ⟨ChainMoves.sectionAt_proj _ _ _,
    (ChainMoves.sectionAt_restrict _ _ _).trans (congrArg (· ≫ A.frame) (discMap_start A))⟩, ?_⟩
  · rw [Category.assoc, T.act_proj, lift_fst_assoc, hs]
  have hFE : F = lift E (functionsTestHom X (ChainNode.discHom C.disjoint h₁) ≫ a)⁻¹ ≫
      (C.torsor _).act := by
    rw [← hEF]
    refine Eq.trans ?_ (GrpObj.RightAction.act_mul _ _ _ _)
    rw [mul_inv_cancel]
    exact (GrpObj.RightAction.act_one_point _ _).symm
  rw [hFE, Category.assoc, r.act_hom, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, hE₁]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [comp_lift, GrpObj.comp_inv]

variable (P) in
/-- **Position zero lies in the unit locus.** -/
theorem mem_unitLocus_of_hasPosition_zero (A : (grassmannianGerbe k H X 0).obj)
    (h : A.obj.HasPosition P 0) : A ∈ unitLocus k H X 0 :=
  isTrivialModification_of_hasPosition_zero A.obj h

variable (P) in
/-- **A point avoiding the unit locus has no image of position zero over a non-zero algebra.** -/
theorem not_hasPosition_zero_of_avoiding {A B : (grassmannianGerbe k H X 0).obj} (f : A ⟶ B)
    (hA : A ∈ Kashiwara.avoiding _ (unitLocus k H X 0))
    (hB : Nontrivial ((grassmannianGerbe k H X 0).p.obj B)) : ¬ B.obj.HasPosition P 0 :=
  fun h => hA B f hB (mem_unitLocus_of_hasPosition_zero P B h)

end LanglandsTheory.UnitLocus
