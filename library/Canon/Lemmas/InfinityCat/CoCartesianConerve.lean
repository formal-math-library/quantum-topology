import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianColimit

/-!
# Čech conerves made of coCartesian edges

Let `i : N ⟶ C` have a composite with `π : C ⟶ D` that is an equivalence.  If the edges out of
the augmentation of an augmented Čech conerve in `N` go to `π`-coCartesian edges, then `i` carries
it to an augmented Čech conerve.

## Main results

* `InfinityCat.homotopyEdge_postcompTo_oppositeToUnder`: the arrows of the image of a slice.
* `InfinityCat.isAugmentedCechConerve_comp_of_isCoCartesianEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {N C D : SSet.{u}}

/-- The component of a family turned round is the component of the family, turned round. -/
theorem unflipCylinder_app_component {M B : SSet.{u}} (g : M.op ⊗ Δ[1] ⟶ B.op) (x : M _⦋0⦌) :
    (unflipCylinder g).app (op ⦋1⦌) ((M.σ 0 x, yonedaEquiv (𝟙 Δ[1])) : (M ⊗ Δ[1]) _⦋1⦌) =
      SSet.opObjEquiv (g.app (op ⦋1⦌) ((M.op.σ 0 (SSet.opObjEquiv.symm x),
        yonedaEquiv (𝟙 Δ[1])) : (M.op ⊗ Δ[1]) _⦋1⦌)) := by
  refine congrArg (fun p => SSet.opObjEquiv (g.app (op ⦋1⦌) p)) (Prod.ext ?_ ?_)
  · exact congrArg (fun φ => M.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl

/-- The arrow of the image of a vertex of the slice of the opposite is the image of its edge. -/
theorem homotopyEdge_postcompTo_oppositeToUnder (i : N ⟶ C) {a y : N _⦋0⦌} (e : SSet.Edge a y) :
    (homotopyEdge (underObjects.homotopy (𝟙 (underObjects (𝟙 C) (i.app _ a))))
      ((underObjects.postcompTo i (c := i.app _ a) rfl).app _ ((oppositeToUnder a).app _
        (SSet.opObjEquiv.symm (altSliceOver.coneVertex (SSet.opObjEquiv.symm a : N.op _⦋0⦌)
          (opEdge e).edge (opEdge e).tgt_eq))))).edge = i.app _ e.edge := by
  let O := altSliceOver (yonedaEquiv.symm (SSet.opObjEquiv.symm a : N.op _⦋0⦌))
  let z : O.op _⦋0⦌ := SSet.opObjEquiv.symm (altSliceOver.coneVertex
    (SSet.opObjEquiv.symm a : N.op _⦋0⦌) (opEdge e).edge (opEdge e).tgt_eq)
  let J := oppositeToUnder a ≫ underObjects.postcompTo i (c := i.app _ a) rfl
  have hJ : (J ▷ Δ[1]) ≫ underObjects.homotopy (𝟙 (underObjects (𝟙 C) (i.app _ a))) =
      unflipCylinder (oppositeCocone a) ≫ i := by
    rw [← underObjects.homotopy_comp, Category.comp_id, underObjects.homotopy_comp_postcompTo,
      homotopy_oppositeToUnder]
  refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋1⦌)
    ((O.op.σ 0 z, yonedaEquiv (𝟙 Δ[1])) : (O.op ⊗ Δ[1]) _⦋1⦌)) hJ).trans (congrArg (i.app _) ?_))
  · exact congrArg (fun w => (underObjects.homotopy (𝟙 _)).app (op ⦋1⦌)
      (w, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) (σ_naturality_apply J (n := 0) 0 z).symm
  · refine (unflipCylinder_app_component (oppositeCocone a) z).trans ?_
    have h := altSliceOver.cocone_app_coneVertex (SSet.opObjEquiv.symm a : N.op _⦋0⦌)
      (opEdge e).edge (opEdge e).tgt_eq
    refine Eq.trans (congrArg SSet.opObjEquiv ?_) ((congrArg SSet.opObjEquiv h).trans
      (SSet.opObjEquiv.apply_symm_apply _))
    exact congrArg (fun w => (altSliceOver.cocone (SSet.opObjEquiv.symm a : N.op _⦋0⦌)).app (op ⦋1⦌)
      (w, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) (congrArg (fun φ => O.map φ (altSliceOver.coneVertex _ _ _))
        (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))))

/-- **A conerve whose edges go to coCartesian edges goes to a conerve.** -/
theorem isAugmentedCechConerve_comp_of_isCoCartesianEdge [Quasicategory N] [Quasicategory C]
    {i : N ⟶ C} {π : C ⟶ D} [InnerFibration π] (hiπ : IsEquivalence (i ≫ π))
    {a b : N _⦋0⦌} {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ N}
    {P : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶
      altSliceOver (yonedaEquiv.symm (SSet.opObjEquiv.symm a : N.op _⦋0⦌))}
    (hP : IsPowerFunctor (altSliceOver.coneVertex (SSet.opObjEquiv.symm a : N.op _⦋0⦌)
      (opEdge f).edge (opEdge f).tgt_eq) P)
    (hnat : AreNaturallyEquivalent (augmentedSimplicialPower P ≫
      altSliceOver.forget (yonedaEquiv.symm (SSet.opObjEquiv.symm a : N.op _⦋0⦌)))
      (oppositeAugmentedObject X))
    (he : ∀ (n : ℕ) (y : N _⦋0⦌) (e : SSet.Edge a y),
      P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n))) =
          altSliceOver.coneVertex (SSet.opObjEquiv.symm a : N.op _⦋0⦌) (opEdge e).edge
            (opEdge e).tgt_eq →
        IsCoCartesianEdge π (i.app _ e.edge)) :
    IsAugmentedCechConerve (f.map i) (X ≫ i) := by
  refine IsAugmentedCechConerve.map_powerFunctor hP hnat fun n h' => ?_
  let q := underObjects.postcompTo π (e := i.app _ a) (c := (i ≫ π).app _ a) rfl
  let pi := underObjects.postcompTo i (e := a) (c := i.app _ a) rfl
  have hq : pi ≫ q = underObjects.postcompTo (i ≫ π) rfl := underObjects.postcompTo_comp rfl rfl
  have hinit : ∀ m, IsInitialOver q (pi.app _ ((oppositeToUnder a).app _ (SSet.opObjEquiv.symm
      (P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk m))))))) := fun m => by
    obtain ⟨h₀, hv⟩ := altSliceOver.exists_eq_coneVertex (SSet.opObjEquiv.symm a : N.op _⦋0⦌)
      (P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk m))))
    obtain ⟨y, e, hy⟩ : ∃ (y : N _⦋0⦌) (e : SSet.Edge a y), (opEdge e).edge =
        (altSliceOver.cocone (SSet.opObjEquiv.symm a : N.op _⦋0⦌)).app (op ⦋1⦌)
          ((((altSliceOver _).σ 0 (P.app (op ⦋0⦌)
            (nerveEquiv.symm (op (FintypeCat.Skeleton.mk m))))), yonedaEquiv (𝟙 Δ[1])) :
            (altSliceOver _ ⊗ Δ[1]) _⦋1⦌) := by
      obtain ⟨e, he'⟩ := exists_opEdge_eq (SSet.Edge.mk
        (x₁ := SSet.opObjEquiv.symm a) _ (SSet.opObjEquiv.symm_apply_apply _).symm h₀)
      exact ⟨_, e, congrArg SSet.Edge.edge he'⟩
    have hv' := hv.trans (altSliceOver.coneVertex_congr hy.symm h₀ (opEdge e).tgt_eq)
    refine underObjects.isInitialOver_postcompTo_of_isCoCartesianEdge rfl ?_
    rw [hv', homotopyEdge_postcompTo_oppositeToUnder]
    exact he m y e hv'
  refine IsColimitCocone.of_isInitialOver q
    (ι₁_comp_comp_eq_const pi h'.1) ?_ (fun k => ?_) (hinit n)
  · rw [Category.assoc, hq]
    refine Eq.mpr (congrArg (IsColimitCocone _) ?_) (hiπ.isColimitCocone_postcompTo h'.1 h')
    exact congrArg (fun φ => φ.app (op ⦋0⦌) ((oppositeToUnder a).app _ (SSet.opObjEquiv.symm
      (P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n))))))) hq
  · refine Eq.mpr (congrArg (IsInitialOver q) ?_) (hinit 1)
    simp only [pointsCocone, ι₀_nerveCocone_assoc, Category.assoc]
    exact congrArg (fun z => pi.app (op ⦋0⦌) ((oppositeToUnder a).app _
      (SSet.opObjEquiv.symm (P.app (op ⦋0⦌) z)))) (ComposableArrows.ext₀ rfl)

end InfinityCat

end
