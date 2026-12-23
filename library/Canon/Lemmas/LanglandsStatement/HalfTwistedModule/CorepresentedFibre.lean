import Canon.Lemmas.DerivedGeometry.StableSheaves.PointGenerator
import Canon.Lemmas.LanglandsStatement.CorepresentedFunctors
import Canon.Lemmas.LanglandsStatement.HalfTwistedTensor

/-!
# Fibre functors that are corepresented

The fibre functor of half-twisted D-modules at a point of the gerbe is corepresented by a compact
object when it is an equivalence: the object is the one whose fibre is the ground ring.

## Main results

* `LanglandsStatement.isCompactlyCorepresented_fibre`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open scoped Cardinal

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

open TwoCells in
attribute [local instance] homCategoryQCat in
/-- An equivalence is right adjoint to its sections. -/
theorem isRightAdjointOn_of_isEquivalence {C D : SSet.{u}} {F : C ⟶ D} (hF : IsEquivalence F)
    {T : D ⟶ C} (h : AreNaturallyEquivalent (T ≫ F) (𝟙 D)) : IsRightAdjointOn T (𝟙 C) F := by
  let C' : SSet.QCat.{u} := ⟨C, hF.1⟩
  let D' : SSet.QCat.{u} := ⟨D, hF.2.1⟩
  let F' : C' ⟶ D' := ObjectProperty.homMk F
  let T' : D' ⟶ C' := ObjectProperty.homMk T
  obtain ⟨Ψ, -, ⟨adj⟩, ⟨i⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := F') hF
  obtain ⟨t⟩ := nonempty_iso_of_areNaturallyEquivalent (f := T' ≫ F') (g := 𝟙 D') h
  obtain ⟨e⟩ := adj.nonempty_of_isoLeft ((Bicategory.leftUnitor Ψ).symm ≪≫
    (Bicategory.whiskerRightIso t Ψ).symm ≪≫ Bicategory.associator T' F' Ψ ≪≫
      (Bicategory.whiskerLeftIso T' i).symm ≪≫ Bicategory.rightUnitor T')
  exact (isRightAdjointOn_id_iff T' F').2
    ((InfinityCat.Adjunction.nonempty_iff_bicategory T' F').2 ⟨e⟩)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **A fibre functor that is an equivalence is corepresented**. -/
theorem isCompactlyCorepresented_fibre (p : Prestack.point k ⟶ (squareRootGerbe L).deRham)
    (hp : IsEquivalence ((halfTwisted L).ι ≫ Prestack.underlyingPullback p)) :
    IsCompactlyCorepresented ((halfTwisted L).ι ≫ Prestack.underlyingPullback p) := by
  have := quasicategory_dgAlgebra k
  have hP := isSymmetricMonoidal_sheaves (Prestack.point k)
  have := Prestack.quasicategory_qcoh (Prestack.point k)
  let O := Prestack.structureSheaf (Prestack.point k)
  obtain ⟨G, -, hG⟩ := hp.2.2
  obtain ⟨T, hT⟩ := exists_isTensorWith_halfTwisted (G.app _ O)
  have hO := hG.comp_left (SSet.const O : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ _)
  rw [← Category.assoc, const_comp, const_comp, Category.comp_id] at hO
  have h := hT.pullback (isCoCartesianFamily_moduleFamilyProj k) p
  rw [← Prestack.underlyingPullback_comp, comp_toPoint_eq_id, Prestack.underlyingPullback_id,
    Category.assoc] at h
  obtain ⟨o⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hG O
  exact ⟨G.app _ O, T, (hp.isCardinalCompact_iff ℵ₀ _).1 (isCardinalCompact_of_retract
    (Retract.ofIso o) StableSheaves.isCompactGenerator_structureSheaf_point.1), hT,
      isRightAdjointOn_of_isEquivalence hp ((h.congr hP (areNaturallyEquivalent_refl _) hO
        (areNaturallyEquivalent_refl _)).unit hP (Prestack.isUnitVertex_structureSheaf _))⟩

end LanglandsStatement

end
