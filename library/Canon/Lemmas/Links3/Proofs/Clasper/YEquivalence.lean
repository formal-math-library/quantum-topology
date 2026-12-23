import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.YModels
import Canon.Lemmas.Links3.Proofs.Manifold3.HomeomorphDiffeomorph

/-!
# Surgery on graph claspers and `Y_n`-equivalence

A closed oriented 3-manifold is the result of a `Canon.IsYSurgery` of degree `n` exactly when it is
one of an official `Y_n`-surgery, so the two relations of `Y_n`-equivalence agree on all closed
oriented 3-manifolds.

## Main results

* `Published3.Links.isYSurgery_iff`: surgery on a graph clasper.
* `Published3.Links.isYEquivalent_iff`: `Y_n`-equivalence.
-/

namespace Published3.Links

variable {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3}

/-- **Surgery on a graph clasper** of degree `n` is the official `Y_n`-surgery. -/
theorem isYSurgery_iff : Canon.IsYSurgery n M.toOther N.toOther ↔ Clasper.IsYSurgery n M N :=
  let ⟨_, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  ⟨Clasper.StarModel.isYSurgery hψ, Clasper.ModelBridge.forthModel.isYSurgery⟩

/-- **`Y_n`-equivalence** is the official one. -/
theorem isYEquivalent_iff :
    Canon.IsYEquivalent n M.toOther N.toOther ↔ Clasper.YEquivalent n M N := by
  constructor
  · have key : ∀ A B : Canon.ClosedOrientedManifold 3, Canon.IsYEquivalent n A B →
        Clasper.YEquivalent n (.ofOther A) (.ofOther B) := fun A B h => by
      induction h with
      | rel A B h =>
        exact .rel _ _ (h.imp isYSurgery_iff.1 areOrientedHomeomorphic_iff_diffeomorphic.1)
      | refl A => exact .refl n _
      | symm A B _ ih => exact ih.symm
      | trans A B C _ _ ih ih' => exact ih.trans ih'
    exact key _ _
  · intro h
    induction h with
    | rel A B h =>
      exact .rel _ _ (h.imp isYSurgery_iff.2 areOrientedHomeomorphic_iff_diffeomorphic.2)
    | refl A => exact .refl _
    | symm A B _ ih => exact .symm _ _ ih
    | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

end Published3.Links
