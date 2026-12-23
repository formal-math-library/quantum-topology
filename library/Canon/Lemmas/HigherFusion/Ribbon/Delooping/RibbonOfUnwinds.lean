import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.UnwindsPairing
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.TensorCat.Ribbon

/-!
# Twists whose squares unwind the evaluations

A twist of a braided category with duals is a ribbon structure as soon as its square at every
object unwinds the evaluation there.

## Main results

* `HigherFusion.isRibbon_of_unwinds`: the criterion.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace HigherFusion

open Pivotal (monodromy monodromy_naturality_left monodromy_naturality_right)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  [RightRigidCategory C]

/-- **A twist whose squares unwind the evaluations is a ribbon structure.** -/
theorem isRibbon_of_unwinds (h : TensorCat.IsTwist θ)
    (hs : ∀ X : C, Unwinds X Xᘁ (θ.hom.app X ≫ θ.hom.app X)) : TensorCat.IsRibbon θ := by
  refine ⟨h, fun X => (eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm⟩
  let t : X ≅ X := θ.app X
  let t' : Xᘁ ⟶ Xᘁ := θ.hom.app Xᘁ
  have hn : monodromy Xᘁ X ≫ (t' ⊗ₘ t.hom) ≫ ε_ X Xᘁ = ε_ X Xᘁ :=
    h.monodromy_comp_evaluation X Xᘁ
  have key := Pivotal.whiskerRight_comp_monodromy_comp_evaluation X Xᘁ t t' hn
  have hq : Xᘁ ◁ t.hom ≫ monodromy Xᘁ X ≫ ε_ X Xᘁ = Xᘁ ◁ t.inv ≫ ε_ X Xᘁ := by
    conv_rhs => rw [← hs X]
    rw [← whiskerLeft_comp_assoc, show t.inv ≫ θ.hom.app X ≫ θ.hom.app X = t.hom from
      t.inv_hom_id_assoc t.hom]
  have key' : Xᘁ ◁ t.inv ≫ t' ▷ X ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
    rw [whisker_exchange_assoc, ← hq, ← whisker_exchange_assoc]
    calc Xᘁ ◁ t.hom ≫ t' ▷ X ≫ monodromy Xᘁ X ≫ ε_ X Xᘁ = Xᘁ ◁ t.hom ≫ Xᘁ ◁ t.inv ≫ ε_ X Xᘁ :=
          congrArg (Xᘁ ◁ t.hom ≫ ·) key
      _ = ε_ X Xᘁ := by rw [← whiskerLeft_comp_assoc]; simp
  change t' ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ t.hom ≫ ε_ X Xᘁ
  conv_rhs => rw [← key']
  rw [← whiskerLeft_comp_assoc]
  simp

end HigherFusion
