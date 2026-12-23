import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The units over all tuples

A section of the coefficients whose edges are all coCartesian gives at every chain of operators a
section on the points over its parts, so a section of the family on correspondences.  Where the
spaces depend only on the output all its edges are coCartesian.  For representations these are
the structure sheaves.

## Main definitions and results

* `LanglandsTheory.sectionFamilyOf`, `LanglandsTheory.isCoCartesianEdge_sectionFamilyOf`: the section
  of a family on correspondences.
* `LanglandsTheory.unitRepresentations`, `LanglandsTheory.isCoCartesianEdge_unitRepresentations`:
  the trivial representations over all tuples.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section Generic

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}
  (U : B ⊗ NFin.{w} ⟶ E) (hU : U ≫ p = 𝟙 _)
  (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))

include hU hUc in
/-- A coCartesian section of the coefficients is a section on the parts of every chain. -/
theorem isCorrespondenceSection_base_comp {n : ℕ} (σ : ComposableArrows O n) :
    IsCorrespondenceSection ω β p σ (partPoints.base ω β σ ≫ U) :=
  ⟨by rw [Category.assoc, hU, Category.comp_id], fun _ _ => hUc _⟩

/-- The section of a family on correspondences given by one of the coefficients. -/
def sectionFamilyOf : nerve O ⟶ correspondenceFamily ω β p where
  app d := ↾fun σ => ⟨σ, _, isCorrespondenceSection_base_comp ω β U hU hUc σ⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    exact (congrArg (· ≫ U) (partPoints.restrict_base ω β (σ : ComposableArrows O _)
      θ.unop.toOrderHom)).symm.trans (Category.assoc _ _ _)

/-- It is a section. -/
theorem sectionFamilyOf_proj :
    sectionFamilyOf ω β U hU hUc ≫ correspondenceFamily.proj ω β p = 𝟙 _ :=
  rfl

variable [Quasicategory B]

/-- Where the spaces depend only on the output, all its edges are coCartesian. -/
theorem isCoCartesianEdge_sectionFamilyOf (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (e : (nerve O) _⦋1⦌) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p)
      ((sectionFamilyOf ω β U hU hUc).app _ e) :=
  have := quasicategory_tensor_NFin B
  isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_coCartesian hW hO hp hpart fun _ => hUc _)

end Generic

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The trivial representations over all tuples: the structure sheaves. -/
def unitRepresentations : nerve FactorisationOperad.{u + 1} ⟶ representationFamily X W :=
  sectionFamilyOf _ _ (UnitPower.section_ k) (UnitPower.section_comp_proj k)
    fun e => UnitPower.isCoCartesianEdge_section e

/-- They lie over the tuples. -/
theorem unitRepresentations_proj :
    unitRepresentations X W ≫ representationFamily.proj X W = 𝟙 _ :=
  rfl

/-- Along every operation they are carried to each other. -/
theorem isCoCartesianEdge_unitRepresentations (e : (nerve FactorisationOperad.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (representationFamily.proj X W) ((unitRepresentations X W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_sectionFamilyOf _ _ _ _ _ (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) e

end LanglandsTheory

end
