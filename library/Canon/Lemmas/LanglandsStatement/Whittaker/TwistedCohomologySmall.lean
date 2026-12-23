import Canon.Lemmas.DerivedGeometry.DG.ModuleSections
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBase
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologyExists

/-!
# Small mapping spaces of sheaves and the twisted cohomology

When quasi-coherent sheaves on a prestack are the coCartesian sections over a small diagram of its
dg points and the modules over each algebra have small mapping spaces, so have the sheaves.
Pullback from the point then has a right adjoint and the twisted cohomology exists, although the
dg points of a prestack form a large simplicial set.

## Main results

* `DerivedGeometry.Prestack.hasSmallFillers_qcoh_of_descends`: small mapping spaces of sheaves.
* `LanglandsStatement.exists_isTwistedCohomology_of_descends`: the twisted cohomology.
-/

noncomputable section

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Sheaves that descend to a small diagram of points have small mapping spaces**, as soon as
the modules over each algebra have. -/
theorem hasSmallFillers_qcoh_of_descends [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hfib : ∀ v, HasSmallFillers.{w} (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}))
    (Z : Prestack k) {C : SSet.{u + 1}} [Quasicategory C] (hC : ∀ d, Small.{w} (C.obj d))
    (s : C ⟶ (dgPoints Z : SSet.{u + 1}))
    (hs : MarkedPair.Descends (moduleOneProj k) (dgPoints.algebra Z) s) :
    HasSmallFillers.{w} (QCoh Z : SSet.{u + 1}) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  let pt : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : C ⊗ (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k := fst _ _ ≫ s ≫ dgPoints.algebra Z
  let g' : (dgPoints Z : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k :=
    fst _ _ ≫ dgPoints.algebra Z
  have := isIso_fibre_ι_point (coCartesianSectionsProj (moduleOneProj k) g) pt
  have := isIso_fibre_ι_point (coCartesianSectionsProj (moduleOneProj k) g') pt
  have hsmall : HasSmallFillers.{w} (MarkedPair.sectionsOver (moduleOneProj k)
      (s ≫ dgPoints.algebra Z)) :=
    HasSmallFillers.of_iso (asIso (MarkedPair.sectionsAt (moduleOneProj k) g pt).ι)
      (hasSmallFillers_coCartesianSections_of_small hq _ hC fun c => hfib _)
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM (dgPoints.algebra Z)
  exact HasSmallFillers.of_iso
    (Ψ.symm ≪≫ (asIso (MarkedPair.sectionsAt (moduleOneProj k) g' pt).ι).symm)
    (hsmall.of_isEquivalence hs)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The twisted cohomology exists on a prestack whose sheaves descend to a small diagram of
points**, when the sheaves on the point are presentable and stable, pullback from it preserves
colimits and the modules over each algebra have small mapping spaces. -/
theorem exists_isTwistedCohomology_of_descends [Quasicategory (DGAlgebra k)] {X : SSet.{u + 1}}
    {Z : Prestack k} (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (hfib : ∀ v, HasSmallFillers.{w} (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}))
    {C : SSet.{u + 1}} [Quasicategory C] (hC : ∀ d, Small.{w} (C.obj d))
    (s : C ⟶ (Prestack.dgPoints Z : SSet.{u + 1}))
    (hs : MarkedPair.Descends (moduleOneProj k) (Prestack.dgPoints.algebra Z) s)
    (hpt : IsStableCategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
    (hpres : ∀ h : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
      @IsPresentable.{w} (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) h)
    (hπ : PreservesSmallColimits.{w} (Prestack.underlyingPullback (Prestack.toPoint Z)))
    (Q : X ⟶ Prestack.QCoh Z) (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c :=
  exists_isTwistedCohomology_of_presentable (Prestack.isSymmetricMonoidal_qcohProj hM Z) hpt
    hpres (Prestack.hasSmallFillers_qcoh_of_descends hM.1 hfib Z hC s hs) hπ Q x n

end LanglandsStatement

end
