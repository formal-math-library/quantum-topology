import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCartesianCriterion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineLiftsRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnderlyingPushforward
import Canon.Lemmas.LanglandsSpectral.SL.SquareCoCartesianSide

/-!
# The pushforward of the algebra of functions

Base change along pushouts of semifree algebras takes restrictions of algebras to restrictions,
as it does for the underlying modules.  So, for left fibrations `h : T ⟶ K` and
`v : K ⟶ DGAlgebra k` whose commas have initial points, the pushforward of the algebra of
functions of `T` is a coCartesian family of algebras on `K` with Cartesian composites at initial
points.

## Main results

* `LanglandsSpectral.isCartesianEdge_algebraFamilyForget`: restrictions on underlying modules.
* `LanglandsSpectral.isCartesianEdge_end_algebraFamily`: base change along pushout squares.
* `LanglandsSpectral.exists_algebraPushforward`: the pushforward.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry InfinityCat
open LanglandsSpectral.StructureArrows (HasCartesianComposites structureUnder)

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The underlying edge of a Cartesian edge of algebras is Cartesian. -/
theorem isCartesianEdge_algebraFamilyForget {e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (algebraFamilyProj k) e) :
    SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e) := by
  have heq : ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
      (NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1), (algebraFamilyFunctor k).app _ e) =
        (algebraFamilyForget k).app _ e :=
    have h := congrArg (fun a : NFin.{u + 1} _⦋1⦌ =>
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app (op ⦋1⦌)
        (a, (algebraFamilyFunctor k).app _ e))
      (InfinityCat.const_app_one (NFin.pt.{u + 1} 1) ((algebraFamilyFunctor k).app _ e))
    h.symm
  refine (isCartesianEdge_single_iff k ?_).2 ((isCartesianEdge_algebraFamilyProj_iff k e).1 he)
  rw [← heq]
  exact congrArg Prod.snd (moduleFamilyProj_ev k _ e.2.1 _)

/-- **Base change of restrictions of algebras along pushout squares.** -/
theorem isCartesianEdge_end_algebraFamily
    (zz : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1}))
    (hzz : IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ algebraFamilyProj k))
      ((unitSquareTriangle 1 0).map (zz ≫ algebraFamilyProj k)))
    (hco : ∀ t : Fin 2, IsCoCartesianEdge (algebraFamilyProj k) (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz)))
    (hcart : SSet.IsCartesianEdge (algebraFamilyProj k) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz))) :
    SSet.IsCartesianEdge (algebraFamilyProj k) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)) := by
  have sq := isPullback_moduleOneProj (k := k)
  let F : (algebraFamily k : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) :=
    sq.lift _ _ (algebraFamilyForget_comp k)
  have hF₁ : F ≫ (singleModules k).ι = algebraFamilyForget k := sq.lift_fst _ _ _
  have hF₂ : F ≫ moduleOneProj k = algebraFamilyProj k := sq.lift_snd _ _ _
  have hFa : ∀ e, (singleModules k).ι.app (op ⦋1⦌) (F.app _ e) =
      (algebraFamilyForget k).app _ e :=
    fun e => ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ _) e
  have hFc : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleOneProj k) (F.app _ e) := fun e he => by
    have h := isCartesianEdge_algebraFamilyForget k he
    rw [← hFa] at h
    exact InfinityCat.IsCartesianEdge.of_isPullback sq h
  have hFi : ∀ e, SSet.IsCartesianEdge (moduleOneProj k) (F.app _ e) →
      SSet.IsCartesianEdge (algebraFamilyProj k) e := fun e he => by
    obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edgeOne_eq (F.app _ e)
    rw [← hf] at he
    rw [isCartesianEdge_algebraFamilyProj_iff, ← hFa, ← hf]
    exact (SemifreePair.isQuasiIsoEdge_edge_iff f).2
      ((SemifreePair.isCartesianEdge_edgeOne_iff f).1 he)
  refine hFi _ ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc]
  refine isCartesianEdge_end_of_isPushoutSquare (isCoCartesianFibration_moduleFamilyProj k)
    (zz ≫ F) (by rw [Category.assoc, hF₂]; exact hzz) (fun t => ?_) ?_
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hFa]
    have h := (isCoCartesianEdge_algebraFamily_iff _).1 (hco t) (NFin.pt.{u + 1} 1)
    refine cast (congrArg (IsCoCartesianEdge _) ?_) h
    rw [algebraTuples, MonoidalClosed.uncurry_eq, NatTrans.comp_app_apply]
    exact (congrArg (fun a : NFin.{u + 1} _⦋1⦌ =>
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app (op ⦋1⦌)
        (a, (algebraFamilyFunctor k).app _ _))
      (InfinityCat.const_app_one (NFin.pt.{u + 1} 1) ((algebraFamilyFunctor k).app _ _))).symm
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hFc _ hcart

/-- **The pushforward of the algebra of functions.** -/
theorem exists_algebraPushforward {K T : SSet.{u + 1}} [Quasicategory K] [Quasicategory T]
    {v : K ⟶ DGAlgebra k} {h : T ⟶ K} (hv : SSet.leftFibrations v) (hh : SSet.leftFibrations h)
    (hinit : ∀ y, ∃ u : (underObjects h y) _⦋0⦌, IsStronglyInitial u) :
    ∃ (C : K ⟶ (algebraFamily k : SSet.{u + 1})) (_ : C ≫ algebraFamilyProj k = v)
      (_ : ∀ e, IsCoCartesianEdge (algebraFamilyProj k) (C.app _ e))
      (mC : T ⟶ sectionArrows (algebraFamilyProj k) C (v ≫ unitAlgebras k))
      (hmC : mC ≫ sectionArrows.proj (algebraFamilyProj k) C (v ≫ unitAlgebras k) = h),
      ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects h y,
        IsStronglyInitial (SSet.yonedaEquiv u) ∧
          HasCartesianComposites (u ≫ structureUnder mC hmC y) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  obtain ⟨C, hC, mC, hmC, hy⟩ := StructureArrows.exists_pushforward
    (isCoCartesianFibration_op_algebraFamilyProj k) (unitAlgebras_comp_proj k) hinit v
  exact ⟨C, hC, StructureArrows.isCoCartesianEdge_of_hasCartesianComposites
    (isCoCartesianFibration_algebraFamilyProj k) (isCartesianEdge_end_algebraFamily k)
    isCoCartesianEdge_unitAlgebras hC hv hh hy, mC, hmC, hy⟩

end LanglandsSpectral

end
