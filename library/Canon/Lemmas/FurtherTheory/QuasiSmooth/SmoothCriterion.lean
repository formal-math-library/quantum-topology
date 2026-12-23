import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Pullback
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# When the projection of the scheme of singularities is an isomorphism

The scalars make up the whole symmetric algebra of a module exactly when the module is zero, so
the projection of the scheme of singularities of a quasi-smooth derived scheme is an isomorphism
exactly when no chart has a nonzero class of degree two, that is, when the scheme is classical
and smooth.

## Main results

* `FurtherTheory.QuasiSmooth.bijective_algebraMap_symmetricAlgebra_iff`: the criterion for a module.
* `FurtherTheory.QuasiSmooth.isClassical_and_smooth_iff_isIso_projection`: the projection.
-/

universe u v

open CategoryTheory Opposite InfinityCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

/-- The scalars are the whole symmetric algebra exactly when the module is zero. -/
theorem bijective_algebraMap_symmetricAlgebra_iff {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] :
    Function.Bijective (algebraMap R (SymmetricAlgebra R M)) ↔ Subsingleton M := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun m => ?_,
    fun h => ⟨fun a b => (SymmetricAlgebra.algebraMap_inj M a b).1, fun z => ?_⟩⟩
  · let _ : Module Rᵐᵒᵖ M := Module.compHom M ((RingHom.id R).fromOpposite mul_comm)
    have : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    obtain ⟨r, hr⟩ := h.2 (SymmetricAlgebra.ι R M m)
    have h₀ : r = 0 :=
      (SymmetricAlgebra.algebraMap_leftInverse M r).symm.trans
        ((congrArg SymmetricAlgebra.algebraMapInv hr).trans (SymmetricAlgebra.algebraMapInv_ι m))
    rw [h₀, map_zero] at hr
    have h₁ := congrArg (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R M)) hr
    rw [map_zero, SymmetricAlgebra.lift_ι_apply] at h₁
    exact TrivSqZeroExt.inr_injective (h₁.symm.trans (TrivSqZeroExt.inr_zero R).symm)
  · have hid : (Algebra.ofId R (SymmetricAlgebra R M)).comp SymmetricAlgebra.algebraMapInv =
        AlgHom.id R (SymmetricAlgebra R M) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => by
        simp [Subsingleton.elim m 0])
    exact ⟨SymmetricAlgebra.algebraMapInv z, AlgHom.congr_fun hid z⟩

variable {k : Type u} [CommRing k] {Z : Prestack k}

/-- The singularities over a chart are those of its classical scheme exactly when the chart has no
nonzero class of degree two. -/
theorem isIso_baseHom_iff (y : AffineChart Z) :
    IsIso y.baseHom ↔ Subsingleton (DG.DegreeTwoClass y.algebra.1) :=
  (ConcreteCategory.isIso_iff_bijective y.baseHom).trans
    (bijective_algebraMap_symmetricAlgebra_iff (R := y.algebra.1.zeroHomology))

variable [Algebra ℚ k] [IsNoetherianRing k]
  (hT : IsEquivalence (toAnimated k))
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hcharts : ∀ y : AffineChart Z, DG.IsQuasiSmoothAlgebra y.algebra)

include hT hfin hcharts in
/-- A scheme with quasi-smooth charts is classical and smooth exactly when no chart has a nonzero
class of degree two. -/
theorem isClassical_and_smooth_iff_subsingleton (hstack : IsDerivedStack Z.obj)
    (hcover : HasAffineOpenCover Z) :
    (IsClassical Z ∧ ∀ y : AffineChart Z, Algebra.Smooth k y.algebra.1.zeroHomology) ↔
      ∀ y : AffineChart Z, Subsingleton (DG.DegreeTwoClass y.algebra.1) := by
  have key : ∀ y : AffineChart Z, Subsingleton (DG.DegreeTwoClass y.algebra.1) ↔
      Algebra.Smooth k y.algebra.1.zeroHomology ∧
        ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n := fun y => by
    have := y.finiteType_zeroHomology hfin
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
    exact subsingleton_degreeTwoClass_iff_smooth G (hcharts y)
  rw [isClassical_iff_charts hT hstack hcover, forall_congr' key, forall_and, and_comm]

include hT hfin hcharts in
/-- **Smooth classical schemes are those with trivial singularities**, when points of the
singularities lift along steps of the charts and loops of steps act trivially near every point. -/
theorem isClassical_and_smooth_iff_isIso_projection
    (hstack : IsDerivedStack Z.obj) (hcover : HasAffineOpenCover Z) (hqs : IsQuasiSmooth Z)
    (hfwd : ∀ ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄ (a : y.classicalAlgebra ⟶ S)
      (b : y'.classicalAlgebra ⟶ S) (t : y.singularityAlgebra ⟶ S), ChartStep a b →
        y.baseHom ≫ t = a → ∃ t', y'.baseHom ≫ t' = b ∧ SingularityStep t t')
    (hbwd : ∀ ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄ (a : y.classicalAlgebra ⟶ S)
      (b : y'.classicalAlgebra ⟶ S) (t' : y'.singularityAlgebra ⟶ S), ChartStep a b →
        y'.baseHom ≫ t' = b → ∃ t, y.baseHom ≫ t = a ∧ SingularityStep t t')
    (hloop : ∀ ⦃y : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄ (t t' : y.singularityAlgebra ⟶ S),
      y.baseHom ≫ t = y.baseHom ≫ t' →
      Relation.EqvGen (fun p q : Σ y : AffineChart Z, (y.singularityAlgebra ⟶ S) =>
          SingularityStep p.2 q.2) ⟨y, t⟩ ⟨y, t'⟩ →
        Ideal.span {x : S | ∀ (S' : CommAlgCat.{u} k) (g : S ⟶ S'),
          IsUnit (g.hom x) → t ≫ g = t' ≫ g} = ⊤) :
    (IsClassical Z ∧ ∀ y : AffineChart Z, Algebra.Smooth k y.algebra.1.zeroHomology) ↔
      IsIso (singularityProjection Z hstack hcover hqs) :=
  (isClassical_and_smooth_iff_subsingleton hT hfin hcharts hstack hcover).trans
    ((isIso_sheafifyMap_gluedPointsMap_iff (hT := SingularityStep.comp) (hB := ChartStep.comp)
      (hη := SingularityStep.chartStep) hfwd hbwd hloop).trans
        (forall_congr' fun y => isIso_baseHom_iff y)).symm

end FurtherTheory.QuasiSmooth
