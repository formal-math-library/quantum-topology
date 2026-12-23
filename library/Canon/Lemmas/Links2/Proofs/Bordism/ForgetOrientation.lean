/-
Forgetting the orientations in the bordism categories of the proofs and in the official ones.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Functor
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.ForgetOrientation
import Canon.Published2.Bordism.ForgetOrientation

/-!
# Forgetting orientations

The functors that forget the orientations, `Canon.Bord.forget` of the proofs and the official
`Published2.Bordism.forgetOrientation`, agree under the equivalences between the oriented and
between the unoriented bordism categories, in every dimension.

## Main results

* `Published2.Links.Bordism.underlyingManifold_ofOther`: on manifolds.
* `Published2.Links.Bordism.forgetOrientation_eq`: the functors.
-/

open CategoryTheory

noncomputable section

namespace Published2.Links.Bordism

open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Bordism (underlyingManifold forgetOrientation)
open Unoriented.BordismB (toUnorientedBord ClosedManifold)

variable {m : ℕ}

/-- **The closed manifolds under closed oriented ones agree.** -/
theorem underlyingManifold_ofOther (X : Canon.ClosedOrientedManifold m) :
    underlyingManifold (ofOther X) = ClosedManifold.ofOther X.forget :=
  rfl

/-- The unoriented bordism under the official bordism of `W` is in the proofs the one under
`W`. -/
theorem toOther_forget_official {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y) :
    (official W).forget.toOther = W.forget :=
  congrArg Canon.Bordism.forget (ofOfficial_official W)

/-- **The forgetful functors agree**: the functor of the proofs is the official one between the
official bordism categories, followed and preceded by the equivalences of the categories. -/
theorem forgetOrientation_eq (m : ℕ) :
    toOfficial m ⋙ forgetOrientation m ⋙ toUnorientedBord m = Canon.Bord.forget := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => ?_
  obtain ⟨W, rfl⟩ := Canon.Bord.homMk_surjective f
  exact heq_of_eq (congrArg Canon.UnorientedBord.homMk (toOther_forget_official W))

end Published2.Links.Bordism
