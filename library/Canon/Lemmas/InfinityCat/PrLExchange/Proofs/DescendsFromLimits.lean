import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ConeFibres
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.LimitDiagram

/-!
# Limits of infinity-categories are coCartesian sections, for a given cone

If the image of a cone in the infinity-category of infinity-categories is a limit cone, the
coCartesian sections of the elements over the cone are those over its base.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.

## Main results

* `InfinityCat.IsColimitCocone.descends_catElements`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K S : SSet.{u}} {χ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}}

/-- **CoCartesian sections over a limit cone of infinity-categories are those over its base.** -/
theorem IsColimitCocone.descends_catElements {c : K ⊗ Δ[1] ⟶ S.op} {x : S.op _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x)
    (h : IsColimitCocone (uliftCylinder.{u + 1} c ≫ (uliftOpIso.{u + 1} S).inv ≫ opFunctor.map χ)
      (((uliftOpIso.{u + 1} S).inv ≫ opFunctor.map χ).app _ (ULift.up x))) :
    MarkedPair.Descends (catElements.proj χ) (limitDiagram c x hx)
      (opFunctor.map (coneBase K)) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  have : Quasicategory CatInfty.{u}.op := SSet.JoyalHorn.quasicategory_op
  let g : Over.mk (opFunctor.map (coneBase K) ≫ limitDiagram c x hx) ⟶
      Over.mk (limitDiagram c x hx) := Over.homMk (opFunctor.map (coneBase K))
  refine CatLimits.descends_of_isWeakEquivalence_coneFibres χ g fun T =>
    Canon.IsWeakEquivalence.of_rlp (CatLimits.rlp_coneFibreFunctor_map.{u + 1, u} χ T g ?_)
  obtain ⟨hx', -⟩ := id h
  exact isOrth_op_limitDiagram.{u + 1} hx χ
    (isOrth_uliftMap_coneBase.{u + 1} hx _ hx' (isOrth_coneBase _ _ h hx' _))

end InfinityCat

end
