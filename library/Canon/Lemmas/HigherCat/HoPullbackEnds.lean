import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The ends of a point of a homotopy fibre product

A point of a homotopy fibre product carries a path, so its two legs lie in one connected component
of the base.

## Main results

* `HigherCat.π₀_mk_app_fst_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat


/-- The two ends of the path of a point of a homotopy fibre product lie in one connected
component. -/
theorem π₀_mk_app_fst_eq {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (v : (hoPullback f g) _⦋0⦌) :
    SSet.π₀.mk (f.app _ ((hoPullback.fst f g).app _ v)) =
      SSet.π₀.mk (g.app _ ((hoPullback.snd f g).app _ v)) := by
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (yonedaEquiv.symm v ≫ hoPullback.path f g)
  have h : ∀ (i : Fin 2),
      ((hoPullback.path f g).app _ v |> (pathSpace.ev Z i).app _) =
        γ.app _ (SSet.stdSimplex.obj₀Equiv.symm i) := fun i => by
    have := congrArg (fun φ : Δ[0] ⟶ Z => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      ((congrArg (· ≫ pathSpace.ev Z i) hγ).symm.trans (pathSpace.ofHom_ev γ i))
    simpa [yonedaEquiv_symm_zero, const_app_vertex] using this
  have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) v) (hoPullback.condition₀ f g)
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) v) (hoPullback.condition₁ f g)
  refine (congrArg SSet.π₀.mk (h₀.trans (h 0))).trans
    (Eq.trans ?_ (congrArg SSet.π₀.mk (h₁.trans (h 1))).symm)
  exact SSet.π₀.sound ((SSet.Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by
    apply SSet.stdSimplex.obj₀Equiv.injective; decide) (by
    apply SSet.stdSimplex.obj₀Equiv.injective; decide)).map γ)

end HigherCat
