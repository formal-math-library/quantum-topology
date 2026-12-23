import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction

/-!
# Nilpotency of a horizontal coadjoint section at one point

An invariant polynomial takes on a section of the coadjoint bundle a value which is a function on
the base.  When the functions on the base form a field, as on a proper connected curve over a
field, that value is zero as soon as it is zero at one point.  So a horizontal section is
nilpotent exactly when its value at a single point of the torsor is, and the nilpotent locus is
cut out by invariant polynomials at one framed point.

## Main results

* `LanglandsSpectral.isField_functions_curve`: the functions on a curve over a field.
* `LanglandsSpectral.isNilpotentSection_iff_at_point`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands ClassicalLanglands.LocalSystemPoint
  AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The functions on a smooth projective curve over a field extension form a field. -/
theorem isField_functions_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] {K : CommAlgCat.{u} k} (hK : IsField K) :
    IsField Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op K)).left, ⊤) := by
  let S := (algSpec (CommRingCat.of k)).obj (op K)
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of K)))
  have h := bijective_appTop_snd (IsPullback.of_hasPullback X.hom S.hom)
    (bijective_appTop_of_universallyClosed X.hom)
  exact MulEquiv.isField hK
    (((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.trans
    (RingEquiv.ofBijective _ h)).symm.toMulEquiv)

variable [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- **A horizontal coadjoint section is nilpotent when it is so at one point.**  `j` is a point of
the torsor with values in any non-empty scheme. -/
theorem isNilpotentSection_iff_at_point
    (hfield : IsField Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left, ⊤))
    {T : Scheme.{u}} [Nonempty T] (j : T ⟶ A.toBunPoint.torsor.tot.left)
    (s : A.horizontalSections (coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ IsNilpotentCoadjoint
      ((totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom
        _ A.toBunPoint.torsor.proj.left (j ≫ A.toBunPoint.torsor.proj.left) (𝟙 _)
        (Category.id_comp _) j (Category.comp_id _).symm ⊤).toLinearMap.rTensor _
        (show equivariantSections _ A.toBunPoint.torsor.proj.left A.toBunPoint.torsor.schemeAct
          A.toBunPoint.torsor.schemeAct_proj (coadjointComodule k H) _ from s.1).1) := by
  refine ⟨fun h n hn p hp hinv => ?_, fun h => ?_⟩
  · exact (lift_coadjointValue_rTensor _ _ p).trans
      ((congrArg _ (h n hn p hp hinv)).trans (map_zero _))
  refine isNilpotentCoadjoint_of_pullback _ _ _ A.toBunPoint.torsor.schemeAct_proj
    A.toBunPoint.torsor.isTorsorAction.existsUnique_toTotal _ _ _ (fun r hr => ?_) h
  by_contra hr0
  have h1 : ((j ≫ A.toBunPoint.torsor.proj.left).app ⊤).hom r = 0 :=
    (totalPullback_app _ _ A.toBunPoint.torsor.proj.left
      (j ≫ A.toBunPoint.torsor.proj.left) (𝟙 _) (Category.id_comp _) j
      (Category.comp_id _).symm ⊤ r).symm.trans hr
  obtain ⟨r', hr'⟩ := hfield.mul_inv_cancel hr0
  have h2 := congrArg ((j ≫ A.toBunPoint.torsor.proj.left).app ⊤).hom hr'
  rw [map_one, map_mul, h1, zero_mul] at h2
  have : Nonempty ((j ≫ A.toBunPoint.torsor.proj.left) ⁻¹ᵁ ⊤ : T.Opens) :=
    ⟨⟨Classical.arbitrary T, trivial⟩⟩
  have := Scheme.component_nontrivial T ((j ≫ A.toBunPoint.torsor.proj.left) ⁻¹ᵁ ⊤)
  exact zero_ne_one h2

end LanglandsSpectral

end
