import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem

/-!
# Different trivial local systems

The trivial local systems at two different points of the values are different, as soon as the curve
has a point at which to read them.

## Main results

* `InfinityCat.mappingFibration.app_comp_ne`
* `LanglandsStatement.exists_trivialLocalSystem_ne`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat

noncomputable section

namespace InfinityCat.mappingFibration

/-- Where a map to the mapping object evaluates to the projection, it keeps points apart. -/
theorem app_comp_ne {S T : SSet.{u}} {N W : Over S} {τ : W ⟶ mappingFibration N W}
    (hτ : (uncurry τ).left = pullback.fst W.hom N.hom) {x y : T ⟶ W.left}
    {s : T ⟶ N.left} (hx : x ≫ W.hom = s ≫ N.hom) (hy : y ≫ W.hom = s ≫ N.hom) {A : T _⦋0⦌}
    (h : x.app _ A ≠ y.app _ A) : (x ≫ τ.left).app _ A ≠ (y ≫ τ.left).app _ A := fun e => h (by
  have w {z : T ⟶ W.left} (hz : z ≫ W.hom = s ≫ N.hom) :
      (z ≫ τ.left) ≫ (mappingFibration N W).hom = s ≫ N.hom := by rw [Category.assoc, Over.w τ, hz]
  have key {z : T ⟶ W.left} (hz : z ≫ W.hom = s ≫ N.hom) :
      pullback.lift (z ≫ τ.left) s (w hz) ≫ (eval N W).left = z := by
    refine Eq.trans ?_ ((congrArg (pullback.lift z s hz ≫ ·) hτ).trans (pullback.lift_fst _ _ _))
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_)
      ((pullback.lift_snd _ _ _).trans ?_)
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _))).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))).symm
  let a : Δ[0] ⟶ T := SSet.yonedaEquiv.symm A
  have e' : a ≫ x = a ≫ y := by
    rw [← key hx, ← key hy, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, e]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at e'
  exact SSet.yonedaEquiv.symm.injective e')

end InfinityCat.mappingFibration

namespace LanglandsStatement

/-- Different points of `W` give different trivial local systems, if the curve has a point. -/
theorem exists_trivialLocalSystem_ne {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k} {x y : Prestack.point k ⟶ W}
    {A : (animatedAlgebras k) _⦋0⦌}
    (h : (Prestack.Hom.points x).app _ A ≠ (Prestack.Hom.points y).app _ A) :
    ∃ v w : Prestack.point k ⟶ localSystems X W,
      (Prestack.Hom.points v).app _ A ≠ (Prestack.Hom.points w).app _ A := by
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj W.obj W.property
  have hs (z : Prestack.point k ⟶ W) : Prestack.Hom.points z ≫ W.obj.hom =
      (LanglandsTheory.deRhamSection p).left ≫ (schemeDeRham X).obj.hom :=
    (Prestack.Hom.points_proj z).trans (Over.w (LanglandsTheory.deRhamSection p)).symm
  exact ⟨x ≫ ObjectProperty.homMk τ, y ≫ ObjectProperty.homMk τ,
    mappingFibration.app_comp_ne hτ (hs x) (hs y) h⟩

end LanglandsStatement

end
