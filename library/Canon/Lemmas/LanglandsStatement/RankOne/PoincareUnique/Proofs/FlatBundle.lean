import Canon.Lemmas.ClassicalLanglands.Connection.OneForms
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.PointTwist
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.FlatCrystal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PointPairs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# Flat line bundles on the Jacobian that are trivial on the punctured curve

A sheaf on the de Rham prestack of the Jacobian of a pointed curve is the structure sheaf if its
pullback to the stack of the Jacobian is trivial and its pullback to the de Rham prestack of the
curve without the point is trivial: the curve generates the Jacobian.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `SatakeTheory.RankOne.LanglandsSpectral.sheafClass_eq_one_of_punctured`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory
open AlgebraicGeometry hiding jacobianGrpObj nonempty_pullback_mul_iso Autoduality.curveMap
  Autoduality.nonempty_tensor_curveMap_iso
open SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.Prestack (pullbackClass pullbackClass_sheafClass sheafClass
  sheafClass_eq_iff sheafClass_structureSheaf)
open ClassicalLanglands LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry.Prestack (QCoh)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open RankOne

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
  {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)

/-- **A flat line bundle on the Jacobian is trivial** if it is trivial without its connection, and
with its connection on the curve without the point. -/
theorem sheafClass_eq_one_of_punctured :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
      {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _},
      (∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y)) →
    ∀ {M : (QCoh (schemeDeRham A) : SSet.{u + 1}) _⦋0⦌},
      (∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g → pullbackClass g (sheafClass M) = 1) →
      (∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
        Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
        pullbackClass ((Prestack.schemeDeRham k).map (j ≫ Autoduality.curveMap r))
          (sheafClass M) = 1) →
      sheafClass M = 1 := by
  let := jacobianGrpObj C p r
  intro hA F θ hθ M hred hU
  have hJc : IsCommMonObj A := isCommMonObj_jacobianGrpObj C p r
  have : IsIntegral A.left := IsAbelianVariety.isIntegral A
  have : Smooth A.hom := IsAbelianVariety.smooth A
  obtain ⟨U, hU'⟩ := Quotient.exists_rep (r.homEquiv (𝟙 A)).1
  have hμ := nonempty_pullback_mul_iso C p r hU'.symm
  have hf := Autoduality.nonempty_tensor_curveMap_iso r hU'.symm
  have hgen := C.exists_ofFn_prod_eq p (Autoduality.curveMap r) r
    (C.classAt_mul_eq_of_tensorLaw r hU'.symm hμ) (C.classAt_div_eq_of_abelJacobi r hU'.symm hf)
  have hy : IsClosed ({p.left.base (IsLocalRing.closedPoint k)} : Set X.left) := by
    have := DetCohomology.isClosedImmersion_point (show p.left ≫ X.hom = 𝟙 _ from Over.w p)
    have h : Set.range p.left.base = {p.left.base (IsLocalRing.closedPoint k)} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
        rintro _ ⟨z, rfl⟩
        exact congrArg p.left.base (Subsingleton.elim (α := PrimeSpectrum k) z _)⟩
    exact h ▸ p.left.isClosedEmbedding.isClosed_range
  let U₀ : X.left.Opens := ⟨_, hy.isOpen_compl⟩
  let j : Over.mk (U₀.ι ≫ X.hom) ⟶ X := Over.homMk U₀.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U₀.ι)
  have hj : Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ :=
    Scheme.Opens.range_ι U₀
  have h1 {Y : Prestack k} {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
      Nonempty (SSet.hoObj L ≅ SSet.hoObj (Prestack.structureSheaf Y)) ↔ sheafClass L = 1 := by
    rw [← sheafClass_eq_iff, sheafClass_structureSheaf]
  refine h1.1 (nonempty_hoObj_iso_structureSheaf ⟨A, ⟨inferInstance, inferInstance, inferInstance⟩⟩
    hgen InvariantFrame.bijective_algebraMap_top.2 hθ (M := M)
    (fun g hg => h1.2 ((pullbackClass_sheafClass g M).symm.trans (hred g hg))) j hy
    (fun x hx => hj.ge hx) (h1.2 ((pullbackClass_sheafClass _ M).symm.trans (hU j hj))))

end SatakeTheory.RankOne.LanglandsSpectral

end
