import Canon.Lemmas.FurtherTheory.CrossedRibbon.Spherical
import Canon.TensorCat.ModularGraded

/-!
# Additive modular graded categories

* `FurtherTheory.isGModular_iff`: in a modular graded category with finite direct
  sums sphericity is automatic.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- A modular graded category is spherical, so that the predicate that asks for finite direct sums
and sphericity holds exactly for the additive modular graded categories. -/
theorem isGModular_iff : S.IsGModular ↔ HasFiniteBiproducts C ∧ IsModularGraded S :=
  ⟨fun h => ⟨h.1.hasFiniteBiproducts, (isGFusion_iff.1 h.1).2, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨isGFusion_iff.2 ⟨h.1, h.2.isFusionGraded⟩, CrossedRibbon.isSpherical h.2.isGRibbon,
      h.2.isGRibbon, h.2.isUnit_det_sMatrix⟩⟩

/-- A modular graded category with finite direct sums is an additive one. -/
theorem IsModularGraded.isGModular [HasFiniteBiproducts C] (h : IsModularGraded S) :
    S.IsGModular :=
  isGModular_iff.2 ⟨‹_›, h⟩

/-- An additive modular graded category is a modular graded category. -/
theorem _root_.TensorCat.BraidedGCrossed.IsGModular.isModularGraded (h : S.IsGModular) :
    IsModularGraded S :=
  (isGModular_iff.1 h).2

end FurtherTheory
