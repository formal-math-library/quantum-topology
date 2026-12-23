/-
Powers of the endofunctors of a quasicategory.
-/
import Canon.InfinityCat.EndomorphismMonoidal
import Canon.Lemmas.InfinityCat.Monadicity.FinalSection

/-!
# Values of the composition and evaluation diagrams

For a quasicategory `C` all values of `[n] ↦ Fun(C, C)^n` and of `[n] ↦ Fun(C, C)^n × C` are
quasicategories, their horns being filled one factor at a time.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Monadicity

variable (C : SSet.{u}) [Quasicategory C]

/-- A power of the endofunctors of a quasicategory is a quasicategory. -/
theorem quasicategory_endofunctorPower (n : ℕ) : Quasicategory (endofunctorPower C n) where
  hornFilling' m i σ₀ h0 hn := by
    let pr : Fin n → (endofunctorPower C n ⟶ (ihom C).obj C) := fun j =>
      { app := fun _ => ↾fun U => U j }
    choose σ hσ using fun j => Quasicategory.hornFilling' (σ₀ ≫ pr j) h0 hn
    refine ⟨{ app := fun k => ↾fun z j => (σ j).app k z,
              naturality := fun k l f => ConcreteCategory.hom_ext _ _ fun z => funext fun j =>
                NatTrans.naturality_apply (σ j) f z }, ?_⟩
    ext k z
    exact funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app (hσ j) k) z

/-- The values of the composition diagram are quasicategories. -/
theorem quasicategory_compositionDiagram (X : SmallDeltaOp.{u}) :
    Quasicategory ((compositionDiagram C).obj X) :=
  quasicategory_endofunctorPower C X.len

/-- The values of the evaluation diagram are quasicategories. -/
theorem quasicategory_evaluationDiagram (X : SmallDeltaOp.{u}) :
    Quasicategory ((evaluationDiagram C).obj X) where
  hornFilling' m i σ₀ h0 hn := by
    have := quasicategory_endofunctorPower C X.len
    obtain ⟨a, ha⟩ := Quasicategory.hornFilling' (σ₀ ≫ fst (endofunctorPower C X.len) C) h0 hn
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling' (σ₀ ≫ snd (endofunctorPower C X.len) C) h0 hn
    refine ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · exact ha.trans ((congrArg (Λ[_, i].ι ≫ ·) (lift_fst a b).symm).trans
        (Category.assoc _ _ _).symm)
    · exact hb.trans ((congrArg (Λ[_, i].ι ≫ ·) (lift_snd a b).symm).trans
        (Category.assoc _ _ _).symm)

end Monadicity

end InfinityCat
