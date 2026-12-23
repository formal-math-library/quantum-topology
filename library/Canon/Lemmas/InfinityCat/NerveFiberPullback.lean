/-
The fibre of a nerve as the nerve of the fibre.
-/
import Canon.InfinityCat.NerveHomotopy
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The fibre of a map of nerves over an object

The fibre of the nerve of a functor over an object of its target, taken as a fibre product with
a point, is the nerve of the fibre category over the object.

## Main definitions and results

* `InfinityCat.nerveFiberToPullback`, an isomorphism.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {D I : Type u} [Category.{v} D] [Category.{v} I] (p : D ⥤ I) (i : I)

/-- A chain in the fibre, as a point of the fibre product. -/
def nerveFiberToPullback :
    nerve (p.Fiber i) ⟶
      pullback (nerveMap p) (SSet.const (X := Δ[0]) (nerveEquiv.symm i)) :=
  pullback.lift (nerveMap Functor.Fiber.fiberInclusion)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      exact (congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans (nerveMap_const i))

instance isIso_nerveFiberToPullback : IsIso (nerveFiberToPullback p i) := by
  let e := nerveFiberToPullback p i
  have hfst : e ≫ pullback.fst _ _ = nerveMap Functor.Fiber.fiberInclusion :=
    pullback.lift_fst _ _ _
  have : ∀ d, IsIso (e.app d) := fun d ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun c c' hc ↦ ?_, fun q ↦ ?_⟩
    · have h := congrArg ((pullback.fst (nerveMap p)
        (SSet.const (X := Δ[0]) (nerveEquiv.symm i))).app d) hc
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hfst] at h
      have h' : (c : ComposableArrows (p.Fiber i) _) ⋙ Functor.Fiber.fiberInclusion =
          (c' : ComposableArrows (p.Fiber i) _) ⋙ Functor.Fiber.fiberInclusion := h
      exact CategoryTheory.Functor.ext (fun j ↦ Subtype.ext (Functor.congr_obj h' j))
        fun j j' g ↦ by
        refine Functor.Fiber.hom_ext ?_
        rw [Functor.map_comp, Functor.map_comp]
        exact (Functor.congr_hom h' g).trans
          (congrArg₂ (· ≫ ·) (eqToHom_map Functor.Fiber.fiberInclusion _).symm
            (congrArg (_ ≫ ·) (eqToHom_map Functor.Fiber.fiberInclusion _).symm))
    · let c : ComposableArrows D d.unop.len :=
        (pullback.fst (nerveMap p) (SSet.const (X := Δ[0]) (nerveEquiv.symm i))).app d q
      have hc : c ⋙ p = (Functor.const _).obj i := by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := nerveMap p) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm i))) d) q
        exact this.trans rfl
      refine ⟨Functor.Fiber.inducedFunctor hc, SSet.yonedaEquiv.symm.injective
        (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      refine congrArg SSet.yonedaEquiv.symm ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hfst d) (Functor.Fiber.inducedFunctor hc)
  exact NatIso.isIso_of_isIso_app _

end InfinityCat

end
