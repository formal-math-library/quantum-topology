import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Restriction of sections on discs is a change of base

Restriction of adjoint sections along a map of discs and a cartesian map of torsors is the
comparison of global sections of the adjoint bundles, so it is a change of base along the
restriction of functions.

## Main results

* `LanglandsTheory.isBaseChangeMap_pullback`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands
open LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

/-- **Restriction of sections on discs is a change of base along the restriction of functions.** -/
theorem isBaseChangeMap_pullback {f : D ⟶ D'}
    (e : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.IsBaseChangeMap
      (DiscSections.pullback f e).toAddMonoidHom := by
  have hbc := isBaseChangeMap_comparisonHom (U := ⊤) (U' := ⊤) e
    (HopfAlgebra.adjointComodule k H) (isAffineOpen_top _) (isAffineOpen_top _) le_top
  let α := fun D : PuncturedDiscData X =>
    (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))
      ).commRingCatIsoToRingEquiv
  let eM : Γ(P.associatedBundle (HopfAlgebra.adjointComodule k H), ⊤) ≃+ DiscSections D P :=
    AddEquiv.refl _
  let eN : Γ(P'.associatedBundle (HopfAlgebra.adjointComodule k H), ⊤) ≃+ DiscSections D' P' :=
    AddEquiv.refl _
  refine hbc.of_addEquiv (α D) (α D') (fun r => ?_) eM eN (fun r x => ?_) (fun r x => ?_)
    (fun x => ?_)
  · have h : (testHom (PuncturedDiscData.functionsFunctor.map f)).left.appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D'))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).hom ≫
        CommRingCat.ofHom (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom := by
      refine Eq.trans ?_ (Scheme.ΓSpecIso_naturality _)
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r).symm
  · change _ = DiscSections.globalHom D (globalInv D r) • x
    rw [globalHom_globalInv]
    rfl
  · change _ = DiscSections.globalHom D' (globalInv D' r) • x
    rw [globalHom_globalInv]
    rfl
  · exact pullback_eq_comparisonHom e x

end LanglandsTheory
