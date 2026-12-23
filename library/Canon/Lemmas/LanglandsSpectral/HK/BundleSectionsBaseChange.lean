import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback

/-!
# Sections of associated bundles along maps of torsors

A cartesian map of torsors over `f` identifies the inverse image of an associated bundle with the
associated bundle of the source.  So over affine opens the comparison of sections is a change of
base along the restriction of functions.

## Main results

* `LanglandsSpectral.isIso_pullbackComparison`
* `LanglandsSpectral.isBaseChangeMap_comparisonHom`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {f : Y' ⟶ Y} (m : MapOver f Q P) (V : FDComod.{u, u} k H)

/-- The map from the inverse image of an associated bundle that a map of torsors gives. -/
def pullbackComparison :
    (Scheme.Modules.pullback f.left).obj (P.associatedBundle V) ⟶ Q.associatedBundle V :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm (bundleComparison m V)

/-- The map from the inverse image takes a pulled back section to its comparison. -/
theorem pullbackComparison_app_pullbackSec (U : Y.left.Opens) (s : Γ(P.associatedBundle V, U)) :
    (pullbackComparison m V).app (f.left ⁻¹ᵁ U)
        (Scheme.Modules.pullbackSec f.left (P.associatedBundle V) U s) =
      (bundleComparison m V).app U s :=
  Scheme.Modules.homEquiv_symm_app_pullbackSec f.left (bundleComparison m V) U s

/-- **The inverse image of an associated bundle is the associated bundle of the source.** -/
theorem isIso_pullbackComparison : IsIso (pullbackComparison m V) := by
  have := P.isQuasicoherent_associatedBundle V
  refine Scheme.Modules.isIso_of_frames _ fun y => ?_
  obtain ⟨U, e, hy, he⟩ := P.exists_spanning V (f.left y)
  refine ⟨f.left ⁻¹ᵁ U, hy, Fin (Module.finrank k V), inferInstance,
    fun i => Scheme.Modules.pullbackSec f.left (P.associatedBundle V) U (e i),
    Scheme.Modules.isFrame_pullbackSec f.left (P.isFrame_of_span he), ?_⟩
  simp only [pullbackComparison_app_pullbackSec]
  exact Q.isFrame_of_span (span_bundleComparison m he)

/-- The comparison of sections along a map of torsors, followed by restriction. -/
def comparisonHom {U : Y.left.Opens} {U' : Y'.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U) :
    Γ(P.associatedBundle V, U) →+ Γ(Q.associatedBundle V, U') :=
  ((Q.associatedBundle V).presheaf.map (homOfLE h).op).hom.comp
    ((bundleComparison m V).app U).hom

/-- The comparison is semilinear over the restriction of functions. -/
theorem comparisonHom_smul {U : Y.left.Opens} {U' : Y'.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U)
    (r : Γ(Y.left, U)) (s : Γ(P.associatedBundle V, U)) :
    comparisonHom m V h (r • s) = f.left.appLE U U' h r • comparisonHom m V h s := by
  refine (congrArg ((Q.associatedBundle V).presheaf.map (homOfLE h).op)
    (Scheme.Modules.Hom.app_smul (bundleComparison m V) r s)).trans ?_
  exact Scheme.Modules.map_smul (Q.associatedBundle V) (homOfLE h) (f.left.app U r) _

/-- **Over affine opens the comparison of sections is a change of base.** -/
theorem isBaseChangeMap_comparisonHom {U : Y.left.Opens} {U' : Y'.left.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ f.left ⁻¹ᵁ U) :
    (f.left.appLE U U' h).hom.IsBaseChangeMap (comparisonHom m V h) := by
  have := P.isQuasicoherent_associatedBundle V
  have := isIso_pullbackComparison m V
  have hbij := ConcreteCategory.bijective_of_isIso ((pullbackComparison m V).app U')
  refine (Scheme.Modules.isBaseChangeMap_pullbackSection f.left (P.associatedBundle V) hU hU'
    h).of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) (AddEquiv.refl _)
      (AddEquiv.ofBijective ((pullbackComparison m V).app U').hom hbij) (fun _ _ ↦ rfl)
      (fun s y ↦ Scheme.Modules.Hom.app_smul (pullbackComparison m V) _ y) (fun x ↦ ?_)
  refine (congrArg ((Q.associatedBundle V).presheaf.map (homOfLE h).op)
    (pullbackComparison_app_pullbackSec m V U x)).symm.trans ?_
  exact (ConcreteCategory.congr_hom
    ((pullbackComparison m V).mapPresheaf.naturality (homOfLE h).op)
    (Scheme.Modules.pullbackSec f.left (P.associatedBundle V) U x)).symm

end LanglandsSpectral

end
