import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain

/-!
# The module of a functor to the terminal symmetric monoidal category

If `qB : B ⟶ NFin` is an isomorphism, `B` has only the zero object, and the module that a
symmetric monoidal functor `V ⟶ B` makes of it consists of the families of objects of `V` over the
sets with a marked point.

## Main results

* `FurtherNotions.isIso_toBase_selfModule`
* `FurtherNotions.isPullback_functorModule_of_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V B : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- Every edge of the terminal symmetric monoidal category is coCartesian, so that as a module
over itself it consists of the sets with a marked point. -/
theorem isIso_toBase_selfModule [IsIso qB] : IsIso (selfModule.toBase qB) := by
  have : IsIso (coCartesianArrows qB).ι := by
    rw [show coCartesianArrows qB = ⊤ from eq_top_iff.2 fun Δ x _ => fun w _ σ₀ τ h _ =>
      ⟨τ ≫ inv qB, by rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id], by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩]
    infer_instance
  unfold selfModule.toBase
  infer_instance

/-- The module of a functor to the terminal symmetric monoidal category consists of the families
of objects that act, over the sets with a marked point. -/
theorem isPullback_functorModule_of_isIso [IsIso qB] (hf : f ≫ qB = q) :
    IsPullback (functorModule.toAlgebra qB f) (functorModule.toBase qB f) q NMarked.collapse := by
  have := isIso_toBase_selfModule (qB := qB)
  refine (IsPullback.of_hasPullback (selfModule.toAlgebra qB) f).flip.of_iso (Iso.refl _)
    (Iso.refl _) (asIso (selfModule.toBase qB)) (asIso qB) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact hf.trans (Category.id_comp _).symm
  · exact selfModule.toAlgebra_comp qB

end FurtherNotions
