import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.RelativeFamilies
import Canon.Lemmas.FurtherNotions.SheafLimits.PointConditions

/-!
# Linear families of modules over dg algebras

Let `M` be a DG category and let the complexes that act be given as sheaves on the point.  The
linear functors from `M` to the modules over dg algebras that preserve small colimits form a left
fibration over the dg points of the point: a functor goes to its base changes.

## Main definitions and results

* `FurtherNotions.SheafLimits.linearFamilies b w`: the functors, as a simplicial set.
* `FurtherNotions.SheafLimits.leftFibrations_linearFamiliesProj`: it is a left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.SheafLimits

variable {k : Type u} [CommRing k] [Algebra ℚ k] {M : SSet.{u + 1}}

attribute [local instance] quasicategory_dgAlgebra

variable (k) in
/-- The algebra and the pointed set over which a tuple of a family lies. -/
def linearBase (b : M ⟶ NMarked.{u + 1} Unit) :
    (M ⊗ Δ[1]) ⊗ (dgPoints (point k) : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  lift (snd _ _ ≫ dgPoints.algebra (point k))
    (fst _ _ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry (b ≫ NMarked.forgetMarkedArrow))

/-- The tuples at the end of the arrows of a family: the values of the sheaves on the point that
act. -/
def linearEnd (w : M ⟶ (QCohTensor (point k) : SSet.{u + 1})) :
    (Subcomplex.range (ι₁ : M ⟶ M ⊗ Δ[1]) : SSet.{u + 1}) ⊗
      (dgPoints (point k) : SSet.{u + 1}) ⟶ moduleFamily k :=
  ((Subcomplex.range (ι₁ : M ⟶ M ⊗ Δ[1])).ι ≫ fst _ _ ≫ w) ▷ _ ≫ (β_ _ _).hom ≫
    familiesMap (moduleFamilyProj k) (dgPoints.algebra (point k) ▷ NFin.{u + 1})

/-- The linear functors that preserve small colimits from a DG category to the modules over dg
algebras, for complexes that act given as sheaves on the point. -/
def linearFamilies (b : M ⟶ NMarked.{u + 1} Unit)
    (w : M ⟶ (QCohTensor (point k) : SSet.{u + 1})) :
    (relativeFamilies (moduleFamilyProj k) (linearBase k b) _
      (linearEnd w) : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | IsLinearFamily b
    ((dgPoints.algebra (point k)).app _ ((relativeFamiliesProj _ _ _ _).app _ v))
    ((homVertexEquiv _ _).symm v.1.1)}

/-- The dg algebra of a functor, as a dg point of the point. -/
abbrev linearFamiliesProj (b : M ⟶ NMarked.{u + 1} Unit)
    (w : M ⟶ (QCohTensor (point k) : SSet.{u + 1})) :
    (linearFamilies b w : SSet.{u + 1}) ⟶ dgPoints (point k) :=
  (linearFamilies b w).ι ≫ relativeFamiliesProj _ _ _ _

/-- The end of the arrow that a family of arrows is. -/
theorem ι₁_uncurry {X Y : SSet.{u}} (G : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) :
    ι₁ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry G = G ≫ arrowEnd _ 1 := by
  rw [MonoidalClosed.uncurry_eq]
  rfl

/-- **Linear functors form a left fibration over the dg algebras.** -/
theorem leftFibrations_linearFamiliesProj {b : M ⟶ NMarked.{u + 1} Unit}
    [Quasicategory (fibre b (NMarked.pt 0) : SSet.{u + 1})]
    {w : M ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (h : w ≫ qcohProj (point k) = b ≫ NMarked.collapse) :
    leftFibrations (linearFamiliesProj b w) := by
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  refine leftFibrations_fullSubcomplex_comp (leftFibrations_relativeFamiliesProj
    (isCoCartesianFibration_moduleFamilyProj k) ?_ fun a e => ?_) ?_
  · have e : NMarked.forgetMarkedArrow.{u + 1} ≫ arrowEnd NFin.{u + 1} 1 = NMarked.collapse :=
      transformationArrow_arrowEnd_one MarkedFin.forgetMarked
    have h₁ := ι₁_uncurry (b ≫ NMarked.forgetMarkedArrow)
    rw [Category.assoc, e, ← h] at h₁
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨_, m, hm⟩, y⟩ => ?_
    subst hm
    refine (congrArg (fun ψ : (dgPoints (point k) : SSet.{u + 1}) ⊗
      (QCohTensor (point k) : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1} => ψ.app d (y, w.app d m))
        familiesMap_comp).trans ?_
    exact Prod.ext rfl (congrArg (fun ψ : M ⟶ NFin.{u + 1} => ψ.app d m) h₁).symm
  · have hz := σ_naturality_apply ((Subcomplex.range (ι₁ : M ⟶ M ⊗ Δ[1])).ι ≫ fst _ _ ≫ w) 0 a
    exact (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k)
      ((familiesMap (moduleFamilyProj k) (dgPoints.algebra (point k) ▷ NFin.{u + 1})).app _ (e, z)))
        hz).mpr (isCoCartesianEdge_familiesMap e _)
  · intro x y e hx
    let R := relativeFamilies (moduleFamilyProj k) (linearBase k b) _ (linearEnd w)
    let f : Δ[1] ⟶ (R : SSet.{u + 1}) := SSet.yonedaEquiv.symm e.edge
    have hf {Z : SSet.{u + 1}} (g : (R : SSet.{u + 1}) ⟶ Z) :
        f ≫ g = SSet.yonedaEquiv.symm (e.map g).edge := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Edge.map_edge])
    obtain ⟨h₀, h₁⟩ := CatTransfer.homVertexEquiv_symm_ends (e.map (R.ι ≫ fst _ _))
    rw [← hf] at h₀ h₁
    refine (congrArg (IsLinearFamily b _) h₁).mp (IsLinearFamily.of_edge
      (e.map (relativeFamiliesProj _ _ _ _ ≫ dgPoints.algebra (point k))) (relativeFamiliesMap f)
      ?_ (fun z => isCoCartesianEdge_relativeFamiliesMap f z _)
      ((congrArg (IsLinearFamily b _) h₀).mpr hx))
    rw [relativeFamiliesMap_comp, ← hf]
    rfl

end FurtherNotions.SheafLimits

end
