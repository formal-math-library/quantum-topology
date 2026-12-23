import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.PowerGroup
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The powers of an affine group are affine

The functor of points of the power `Gᵐ` of an affine group is that of an affine group: the trivial
group for `m = 0`, and then the product with one more factor.

## Main results

* `LanglandsTheory.pointsZeroIso`: the zeroth power;
* `LanglandsTheory.pointsSuccIso`: one more factor;
* `LanglandsTheory.exists_powerGroup_iso`: every power.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The trivial group has the points of the zeroth power. -/
def pointsZeroIso : affineGroupFunctor k k ≅ powerGroup k H 0 :=
  have : ∀ R : CommAlgCat.{u} k, Subsingleton (HopfAlgebra.Points k k R) := fun R =>
    (PowerGroup.pointsEquiv k k R).subsingleton
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso
      { toFun := fun _ => (Fin.elim0 : Fin 0 → HopfAlgebra.Points k H R)
        invFun := fun _ => (1 : HopfAlgebra.Points k k R)
        left_inv := fun _ => (this R).elim _ _
        right_inv := fun _ => funext fun i => i.elim0
        map_mul' := fun _ _ => funext fun i => i.elim0 })
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => i.elim0)

variable (K : Type u) [CommRing K] [HopfAlgebra k K]

/-- A point of `G × G' = Spec (H ⊗ K)` is a pair of a point of `G` and one of `G'`. -/
theorem bijective_pointsPair_tensor (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : HopfAlgebra.Points k (H ⊗[k] K) R =>
      (pointsPrecomp (FDComod.includeLeftBialgHom k H K) R p,
        pointsPrecomp (FDComod.includeRightBialgHom k H K) R p) := by
  refine ⟨fun p q h => (PowerGroup.pointsEquiv k _ R).injective
    (Algebra.TensorProduct.ext
      (congrArg (fun x => x.1.1.ofConv) h) (congrArg (fun x => x.2.1.ofConv) h)), ?_⟩
  rintro ⟨g, g'⟩
  refine ⟨(PowerGroup.pointsEquiv k _ R).symm
    (Algebra.TensorProduct.lift g.1.ofConv g'.1.ofConv fun _ _ => Commute.all _ _),
    Prod.ext ((PowerGroup.pointsEquiv k _ R).injective ?_)
      ((PowerGroup.pointsEquiv k _ R).injective ?_)⟩
  · exact Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _
  · exact Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _

variable {K}

/-- A point of `G × Gᵐ` gives one of `Gᵐ⁺¹`. -/
def pointsSuccHom {m : ℕ} (e : affineGroupFunctor k K ⟶ powerGroup k H m) :
    affineGroupFunctor k (H ⊗[k] K) ⟶ powerGroup k H (m + 1) where
  app R := GrpCat.ofHom
    { toFun := fun p => show Fin (m + 1) → HopfAlgebra.Points k H R from
        Fin.cons (pointsPrecomp (FDComod.includeLeftBialgHom k H K) R p)
          (show Fin m → HopfAlgebra.Points k H R from
            e.app R (pointsPrecomp (FDComod.includeRightBialgHom k H K) R p))
      map_one' := funext (Fin.cases (map_one _)
        fun l => congrFun ((congrArg (e.app R).hom (map_one _)).trans (map_one _)) l)
      map_mul' := fun p q => funext (Fin.cases (map_mul _ p q)
        fun l => congrFun ((congrArg (e.app R).hom (map_mul _ p q)).trans (map_mul _ _ _)) l) }
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun p => funext (Fin.cases (Units.ext rfl)
    fun l => congrFun ((congrArg (e.app S).hom (Units.ext rfl)).trans
      (ConcreteCategory.congr_hom (e.naturality f)
        (pointsPrecomp (FDComod.includeRightBialgHom k H K) R p))) l))

/-- One more factor is a product with the group. -/
def pointsSuccIso {m : ℕ} (e : affineGroupFunctor k K ≅ powerGroup k H m) :
    affineGroupFunctor k (H ⊗[k] K) ≅ powerGroup k H (m + 1) :=
  have : ∀ R, IsIso ((pointsSuccHom (H := H) e.hom).app R) := fun R =>
    (ConcreteCategory.isIso_iff_bijective _).2 <| by
      let c : HopfAlgebra.Points k H R × HopfAlgebra.Points k K R →
          (Fin (m + 1) → HopfAlgebra.Points k H R) := fun x =>
        Fin.cons x.1 (show Fin m → HopfAlgebra.Points k H R from e.hom.app R x.2)
      have hc : Function.Bijective c :=
        (Fin.consEquiv fun _ => HopfAlgebra.Points k H R).bijective.comp
          (Function.bijective_id.prodMap (ConcreteCategory.bijective_of_isIso (e.hom.app R)))
      exact hc.comp (bijective_pointsPair_tensor K R)
  NatIso.ofComponents (fun R => asIso ((pointsSuccHom e.hom).app R))
    fun f => (pointsSuccHom e.hom).naturality f

variable (k H) in
/-- **The powers of an affine group are affine.** -/
theorem exists_powerGroup_iso (m : ℕ) :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K),
      Nonempty (affineGroupFunctor k K ≅ powerGroup k H m) := by
  induction m with
  | zero => exact ⟨k, inferInstance, inferInstance, ⟨pointsZeroIso⟩⟩
  | succ m ih =>
    obtain ⟨K, _, _, ⟨e⟩⟩ := ih
    exact ⟨H ⊗[k] K, inferInstance, inferInstance, ⟨pointsSuccIso e⟩⟩

end LanglandsTheory

end
