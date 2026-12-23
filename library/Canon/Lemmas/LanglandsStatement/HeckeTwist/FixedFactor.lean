import Canon.Lemmas.LanglandsStatement.HeckeTwist.ForgottenLoops
import Canon.Lemmas.LanglandsStatement.HeckeTwist.TensorLoops

/-!
# Tensor products with inverse images that automorphisms fix

A morphism of prestacks in groupoids that takes automorphisms of points to identities takes their
loops of dg points to constant loops, so the inverse images along it are fixed by these loops.  The
tensor product of such an inverse image with a D-module that the loops negate is therefore negated.

## Main results

* `LanglandsStatement.isNegatedBy_of_isTensorOf_dmodPullback`: the statement.
* `DerivedGeometry.Prestack.isTensorOf_pair_swap`: the order of the two factors does not matter.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry MonoidalCategory
  DerivedGeometry.ClassicalPrestack ClassicalLanglands

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k}

/-- A loop that a map takes to a constant loop fixes the inverse images along the map. -/
theorem loopAction_app_underlyingPullback (f : Y ⟶ Z) (M : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})]
    (h₁ : (dgPoints Y : SSet.{u + 1}).δ 1 e = y) (h₀ : (dgPoints Y : SSet.{u + 1}).δ 0 e = y)
    (h : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y))
    (he : (dgPointsMap f).app _ e = (dgPoints Z : SSet.{u + 1}).σ 0 ((dgPointsMap f).app _ y)) :
    (loopAction h₁ h₀ h).app (hoObj ((underlyingPullback f).app _ M)) = 𝟙 _ := by
  have key : MapEdge.component (loopEvaluation h) (ι₀_loopEvaluation h h₁)
      (ι₁_loopEvaluation h h₀) ((underlyingPullback f).app _ M) = SSet.Edge.id _ := by
    refine SSet.Edge.ext (Subtype.ext (Subtype.ext ?_))
    refine (component_loopEvaluation_val h _).trans ?_
    refine Eq.trans ?_ (congrArg ((moduleFamily k).σ 0) (underlyingEvaluation_app_val _).symm)
    exact (congrArg ((sectionMap Z M).app _) he).trans
      (SSet.σ_naturality_apply (sectionMap Z M) (0 : Fin 1) _)
  exact (congrArg (fun a : SSet.Edge _ _ => Truncated.HomotopyCategory.homMk a.toTruncated)
    key).trans (Truncated.HomotopyCategory.homMk_id _)

/-- The tensor product of two sheaves does not depend on their order. -/
theorem isTensorOf_pair_swap {A B S : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) ![A.1, B.1] S.1) : IsTensorOf (qcohProj Y) ![B.1, A.1] S.1 := by
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  obtain ⟨e⟩ := (Operators.isTensorOf_pair_iff (C := C)).1 h
  exact (Operators.isTensorOf_pair_iff (C := C)).2 ⟨e ≪≫ β_ _ _⟩

end DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {W W' : ClassicalPrestack k}

/-- The loop of an automorphism ends where it starts and is constant on the algebra. -/
theorem automorphismLoop_ends {ν : ∀ P : W.obj, P ⟶ P}
    {e : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ automorphismLoops ν) :
    (Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 0 e =
        (Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 1 e ∧
      (Prestack.dgPoints.algebra W.deRham).app _ e = (DGAlgebra k).σ 0
        ((Prestack.dgPoints.algebra W.deRham).app _
          ((Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 1 e)) := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ (ν P) ∧ b = (animatedAlgebras k).σ 0 a :=
    Prod.ext_iff.1 h₁
  obtain rfl : S = (DGAlgebra k).σ 0 R := h₂
  have hR : (DGAlgebra k).δ 1 ((DGAlgebra k).σ 0 R) = R :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R
  refine ⟨Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) ?_)) ?_), ?_⟩
  · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a).trans
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm
  · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) R).trans hR.symm
  · exact (congrArg ((DGAlgebra k).σ 0) hR).symm

/-- **The tensor product of a D-module that automorphisms negate with an inverse image that they
fix** is negated by them. -/
theorem isNegatedBy_of_isTensorOf_dmodPullback [Algebra ℚ k]
    (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory) {ν : ∀ P : W.obj, P ⟶ P}
    (hF : ∀ P, F.map (ν P) = 𝟙 _) {A S : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M : (Prestack.QCoh W'.deRham : SSet.{u + 1}) _⦋0⦌}
    (hS : InfinityCat.IsTensorOf (Prestack.qcohProj _) ![A.1, ((dmodPullback F).app _ M).1] S.1)
    {e : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ automorphismLoops ν)
    (hA : Prestack.IsNegatedBy W.deRham A e) : Prestack.IsNegatedBy W.deRham S e := by
  obtain ⟨h₀, h⟩ := automorphismLoop_ends he
  have := (StableSheaves.isStableCategory_underlying ((Prestack.dgPoints.algebra W.deRham).app _
    ((Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 1 e))).quasicategory
  exact Prestack.isNegatedBy_of_isTensorOf hS rfl h₀ h hA
    (Prestack.loopAction_app_underlyingPullback _ M rfl h₀ h (dgPointsMap_automorphismLoop F hF he))

end LanglandsStatement

end
