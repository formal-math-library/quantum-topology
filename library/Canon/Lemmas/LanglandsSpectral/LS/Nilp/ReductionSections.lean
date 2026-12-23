import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction

/-!
# Horizontal coadjoint sections on a reduction

A map of a torsor with connection of `Spec H'` to a local system with group `Spec H`, compatible
with the connections, restricts the horizontal sections of the coadjoint bundle to horizontal
sections of the coadjoint bundle of the reduction.  A section restricts to zero exactly when on the
reduction it kills the Lie algebra of `Spec H'`; for a parabolic it is then nilpotent.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main definitions

* `LanglandsSpectral.reductionPoint`: the reduction as a local system.
* `LanglandsSpectral.reductionSections`: the restriction of horizontal sections.

## Main results

* `LanglandsSpectral.reductionSections_eq_zero_iff`
* `LanglandsSpectral.isNilpotentSection_of_reductionSections_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The covariant derivative of a section vanishes exactly when its form does. -/
theorem covariantDerivative_app_eq_zero_iff {X S : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (V : FDComod.{u, u} k H) (U : (X ⊗ S).left.Opens)
    (s : ((scalars (X := X) sA).obj (P.associatedBundle V)).obj.obj (op U)) :
    ((c.covariantDerivative sA V).hom.app (op U)).hom s = 0 ↔ c.derivativeApp sA V U s = 0 := by
  let j := ((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op U)
  let i := j.inv
  change _ ↔ i.hom (((c.covariantDerivative sA V).hom.app (op U)).hom s) = 0
  refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  have hi : Function.Injective i.hom := (ConcreteCategory.bijective_of_isIso i).1
  exact hi (h.trans (map_zero _).symm)

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  {π : H →ₐc[k] H'}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra))}
  (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor)

/-- The reduction as a local system over the same algebra. -/
abbrev reductionPoint :
    LocalSystemPoint X ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) :=
  ⟨⟨B.toBunPoint.algebra, Q⟩, c'⟩

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- The restriction of coadjoint sections, as a map of bundles. -/
abbrev coadjointBundleRestrict :
    B.toBunPoint.torsor.associatedBundle (coadjointComodule k H) ⟶
      Q.associatedBundle (coadjointComodule k H') :=
  w.bundleRestrict (coadjointComodule k H) ≫ Q.bundleMap (coadjointRestrict π)

variable (hc : w.IsCompatible c' B.connection)

/-- The restriction of coadjoint sections over the algebra of the point. -/
def bundleSectionsRestrict :
    B.bundleSections (coadjointComodule k H) ⟶
      (reductionPoint B c').bundleSections (coadjointComodule k H') :=
  (globalSections B.toBunPoint.algebra B.space).map
    ((scalars (X := X) (S := (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra))
      (A := CommRingCat.of B.toBunPoint.algebra) (𝟙 _)).map (coadjointBundleRestrict B w))

include hc in
/-- The restriction of a horizontal section is horizontal. -/
theorem map_mem_horizontalSections {s : B.bundleSections (coadjointComodule k H)}
    (hs : s ∈ B.horizontalSections (coadjointComodule k H)) :
    (bundleSectionsRestrict B c' w).hom s ∈
      (reductionPoint B c').horizontalSections (coadjointComodule k H') := by
  let t : Γ(B.toBunPoint.torsor.associatedBundle (coadjointComodule k H), ⊤) :=
    ofConstantScalars
      (f := (CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra))).left ≫ 𝟙 _)
      (M := B.toBunPoint.torsor.associatedBundle (coadjointComodule k H)) (U := ⊤) s
  refine (covariantDerivative_app_eq_zero_iff (X := X)
    (S := (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)) c'
    (A := CommRingCat.of B.toBunPoint.algebra) (𝟙 _)
    (coadjointComodule k H') ⊤ _).2 ?_
  refine (formsMap_derivative c' (A := CommRingCat.of B.toBunPoint.algebra) (𝟙 _)
    (coadjointRestrict π) ⊤ ((w.bundleRestrict (coadjointComodule k H)).app ⊤ t)).symm.trans ?_
  refine (congrArg ((formsMap Q (coadjointRestrict π)).app ⊤)
    (w.formsRestrict_derivative hc (A := CommRingCat.of B.toBunPoint.algebra) (𝟙 _)
      (coadjointComodule k H) ⊤ t).symm).trans ?_
  have ht : B.connection.derivativeApp (A := CommRingCat.of B.toBunPoint.algebra) (𝟙 _)
      (coadjointComodule k H) ⊤ t = 0 :=
    (covariantDerivative_app_eq_zero_iff _ _ _ ⊤ _).1 hs
  exact (congrArg (fun z => (formsMap Q (coadjointRestrict π)).app ⊤
    ((w.formsRestrict (coadjointComodule k H)).app ⊤ z)) ht).trans
      ((congrArg _ (map_zero _)).trans (map_zero _))

/-- **The restriction of horizontal coadjoint sections to a reduction.** -/
def reductionSections : B.horizontalSections (coadjointComodule k H) →ₗ[B.toBunPoint.algebra]
    (reductionPoint B c').horizontalSections (coadjointComodule k H') :=
  LinearMap.restrict (bundleSectionsRestrict B c' w).hom fun _ hs =>
    map_mem_horizontalSections B c' w hc hs

/-- The coadjoint vector of a restriction is that of the section, pulled back along the map of
torsors and restricted along the differential. -/
theorem horizontalVector_reductionSections (s : B.horizontalSections (coadjointComodule k H)) :
    horizontalVector (reductionPoint B c') (reductionSections B c' w hc s) =
      (PointDerivation.map π).toLinearMap.dualMap.lTensor _
        ((totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom _
          B.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) w.hom.left
          w.left_proj ⊤).toLinearMap.rTensor _ (horizontalVector B s)) :=
  rfl

/-- **A section restricts to zero exactly when it kills the Lie algebra of the group of the
reduction on the reduction.** -/
theorem reductionSections_eq_zero_iff (s : B.horizontalSections (coadjointComodule k H)) :
    reductionSections B c' w hc s = 0 ↔ ∀ η,
      totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom _
        B.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) w.hom.left
        w.left_proj ⊤ (coadjointValue (horizontalVector B s) (PointDerivation.map π η)) = 0 := by
  have key : ∀ η, coadjointValue
      (horizontalVector (reductionPoint B c') (reductionSections B c' w hc s)) η =
      totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom _
        B.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) w.hom.left
        w.left_proj ⊤ (coadjointValue (horizontalVector B s) (PointDerivation.map π η)) :=
    fun η => (congrArg (coadjointValue · η) (horizontalVector_reductionSections B c' w hc s)).trans
      ((coadjointValue_lTensor_dualMap π _ η).trans (coadjointValue_rTensor _ _ _))
  refine ⟨fun h η => (key η).symm.trans ?_, fun h => Subtype.ext (Subtype.ext ?_)⟩
  · rw [h]
    exact LinearMap.congr_fun coadjointValue_map_zero η
  · exact eq_zero_of_forall_coadjointValue fun η => (key η).trans (h η)

/-- **A section that restricts to zero on a reduction to a parabolic is nilpotent.** -/
theorem isNilpotentSection_of_reductionSections_eq_zero [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (hπ : IsParabolic π)
    {s : B.horizontalSections (coadjointComodule k H)}
    (h : reductionSections B c' w hc s = 0) : B.IsNilpotentSection s :=
  B.isNilpotentSection_of_reduction hH hπ Q w.hom w.hom_proj s
    ((reductionSections_eq_zero_iff B c' w hc s).1 h)

end LanglandsSpectral

end
