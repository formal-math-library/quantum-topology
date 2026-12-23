import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedDualPullback
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentSectionAtPoint

/-!
# Invariant polynomials at a family of horizontal coadjoint sections

Over any algebra the functions on a smooth projective curve are the scalars, so the value of an
invariant polynomial at a coadjoint section is a scalar.  Hence the points of the parameters at
which an inverse image of the section is nilpotent form the common zeros of these scalars.

## Main results

* `LanglandsSpectral.exists_invariantValues`: the scalars.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands ClassicalLanglands.LocalSystemPoint
  AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The functions on a smooth projective curve over an algebra are the elements of the algebra. -/
theorem bijective_functions_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (R : CommAlgCat.{u} k) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (CartesianMonoidalCategory.snd X ((algSpec (CommRingCat.of k)).obj (op R))).left.appTop) := by
  let S := (algSpec (CommRingCat.of k)).obj (op R)
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have h := bijective_appTop_snd (IsPullback.of_hasPullback X.hom S.hom)
    (bijective_appTop_of_universallyClosed X.hom)
  exact h.comp (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.bijective

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A horizontal coadjoint section over an algebra has scalars whose common zeros are the
points at which its inverse image is nilpotent.** -/
theorem exists_invariantValues
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (s : A.horizontalSections (coadjointComodule k H)) :
    ∃ F : Set A.toBunPoint.algebra, ∀ {A' : LocalSystemPoint X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A')
      (s' : A'.horizontalSections (coadjointComodule k H)),
      LocalSystemPoint.pullbackSection m _ s.1 = s'.1 →
        (A'.IsNilpotentSection s' ↔ ∀ r ∈ F, m.toBunHom.map.hom r = 0) := by
  let Y (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
    X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)
  let e (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
      B.toBunPoint.algebra → Γ((Y B).left, ⊤) := fun t =>
    ((Scheme.ΓSpecIso (CommRingCat.of B.toBunPoint.algebra)).inv ≫
      (CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra))).left.appTop) t
  let P := A.toBunPoint.torsor
  let v : equivariantSections (Y A).hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤ := s.1
  let tt : A.toBunPoint.algebra → totalSections (Y A).hom P.proj.left ⊤ := fun t =>
    SquareRoot.toTotal (Y A).hom P.proj.left ⊤ (e A t)
  refine ⟨{t | ∃ n : ℕ, 0 < n ∧ ∃ p ∈ LinearMap.range
    (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
      (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) ∧
        tt t = SymmetricAlgebra.lift (coadjointValue v.1) p}, fun {A'} m s' hs => ?_⟩
  let P' := A'.toBunPoint.torsor
  let v' : equivariantSections (Y A').hom P'.proj.left P'.schemeAct P'.schemeAct_proj
      (coadjointComodule k H) ⊤ := s'.1
  let q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op
  let ψ := totalPullback (Y A).hom (Y A').hom P.proj.left P'.proj.left (X ◁ q).left
    (Over.w (X ◁ q)) m.toBunHom.torsor.hom.left
    (congrArg CommaMorphism.left m.toBunHom.torsor.isPullback.w) ⊤
  have hv : v'.1 = ψ.toLinearMap.rTensor _ v.1 := (congrArg Subtype.val hs).symm
  have hnat : ∀ t, ((X ◁ q).left.app ⊤).hom (e A t) = e A' (m.toBunHom.map.hom t) := fun t => by
    have h : (Scheme.ΓSpecIso (CommRingCat.of A.toBunPoint.algebra)).inv ≫
        (CartesianMonoidalCategory.snd X ((algSpec (CommRingCat.of k)).obj
          (op A.toBunPoint.algebra))).left.appTop ≫ (X ◁ q).left.appTop =
        CommRingCat.ofHom m.toBunHom.map.hom.toRingHom ≫
          (Scheme.ΓSpecIso (CommRingCat.of A'.toBunPoint.algebra)).inv ≫
            (CartesianMonoidalCategory.snd X ((algSpec (CommRingCat.of k)).obj
              (op A'.toBunPoint.algebra))).left.appTop := by
      refine (congrArg (_ ≫ ·) ((Scheme.Hom.comp_appTop _ _).symm.trans
        ((congrArg Scheme.Hom.appTop
          ((congrArg CommaMorphism.left (whiskerLeft_snd X q)).trans
            (Over.comp_left _ _ _ _ _))).trans
            (Scheme.Hom.comp_appTop _ _)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Scheme.ΓSpecIso_inv_naturality _).symm).trans (Category.assoc _ _ _))
    exact ConcreteCategory.congr_hom h t
  have hval : ∀ {t p}, tt t = SymmetricAlgebra.lift (coadjointValue v.1) p →
      SymmetricAlgebra.lift (coadjointValue v'.1) p =
        SquareRoot.toTotal (Y A').hom P'.proj.left ⊤ (e A' (m.toBunHom.map.hom t)) :=
    fun {t p} h => by
      refine (congrArg (fun z => SymmetricAlgebra.lift (coadjointValue z) p) hv).trans
        ((lift_coadjointValue_rTensor ψ v.1 p).trans ((congrArg ψ h.symm).trans ?_))
      exact (SquareRoot.totalPullback_toTotal _ _ _ _ _ _ _ _ ⊤ (e A t)).trans
        (congrArg _ (hnat t))
  refine ⟨fun hn t ⟨n, hn', p, hp, hinv, h⟩ => ?_,
    fun h => isNilpotentCoadjoint_iff_points.2 fun n hn p hp hinv => ?_⟩
  · refine (bijective_functions_curve X _).1 (Eq.trans ?_ (map_zero _).symm)
    refine (P'.isTorsorAction.existsUnique_toTotal ⊤ 0 (by rw [map_zero, map_zero])).unique
      ((hval h).symm.trans (isNilpotentCoadjoint_iff_points.1 hn n hn' p hp hinv)) (map_zero _)
  · obtain ⟨r, hr, -⟩ := P.isTorsorAction.existsUnique_toTotal ⊤ _
      (projMap_lift_coadjointValue _ _ _ P.schemeAct_proj ⊤ v hinv)
    obtain ⟨t, rfl⟩ := (bijective_functions_curve X _).2 r
    refine (hval hr).trans ?_
    rw [h t ⟨n, hn, p, hp, hinv, hr⟩]
    exact (congrArg _ (map_zero ((Scheme.ΓSpecIso _).inv ≫ _).hom)).trans (map_zero _)

end LanglandsSpectral

end
