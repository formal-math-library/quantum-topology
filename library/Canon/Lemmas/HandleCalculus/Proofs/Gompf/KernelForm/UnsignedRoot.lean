/-
The system of a turn cochain modulo two, near the set about which the turns are counted.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.RootTwist

/-!
# The system of a turn cochain in characteristic two

The system of rank one which belongs to a cochain that counts the turns about a set `P`, on a space
over the complement of `P` with a square root, has the sign `-1` along the turns.  In characteristic
two it extends to the points over `P`.

## Main definitions

* `HandleCalculus.Gompf.unsignedRootTwist`: the system without signs.

## Main results

* `HandleCalculus.Gompf.IsTurnCochain.unsignedRootTwist_comap`: over the complement of `P` it is the
  system with signs.
-/

open Canon Set
open Published2.Links.LocalCoefficients (edgeTwist_ext)

noncomputable section

namespace HandleCalculus.Gompf

variable {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  {R R' : Type} [CommRing R] [CommRing R'] {P V : Set Y} {u v : C(V, Circle)} {q : C(X, V)}
  {w : C(X, Circle)}

/-- **The system without signs** on a space over `V` with a square root of `v`. -/
def unsignedRootTwist (u : C(V, Circle)) (hw : ∀ x, w x ^ 2 = v (q x)) (t s : Rˣ) : EdgeTwist X R :=
  unsignedTwist (κ := fun x => rootSheet (w x)) (winding_face (u.comp q)) (winding_face (v.comp q))
    (isSheetLabel_rootSheet hw) t s

/-- **In characteristic two** the system with signs is a part of the one without signs. -/
theorem IsTurnCochain.unsignedRootTwist_comap [CharP R' 2] {c : SingularSimplex Y 1 → ZMod 2}
    (h : IsTurnCochain P u v 1 c) (hw : ∀ x, w x ^ 2 = v (q x)) (i : C(X', X))
    {q' : C(X', ↥(V \ P))} (hq : ∀ x, (q' x : Y) = q (i x)) {w' : C(X', Circle)}
    (hw' : ∀ x, w' x ^ 2 = v ⟨q' x, (q' x).2.1⟩) (hwi : ∀ x, w' x = w (i x)) (t s : Rˣ)
    (ψ : R →+* R') : (unsignedRootTwist u hw (Units.map (ψ : R →* R') t)
      (Units.map (ψ : R →* R') s)).comap i = (h.rootTwist hw' t s).mapRing ψ := by
  rw [h.rootTwist_mapRing]
  refine Eq.trans ?_ (coverTwist_eq_unsignedTwist _ _ _ _).symm
  obtain rfl : w' = w.comp i := ContinuousMap.ext hwi
  have hv (v : C(V, Circle)) : (v.comp q).comp i = (v.comp (.inclusion sdiff_subset)).comp q' :=
    ContinuousMap.ext fun x => congrArg v (Subtype.ext (hq x).symm)
  have he (v : C(V, Circle)) (e : SingularSimplex X' 1) : winding (v.comp q) (i.comp e) =
      winding (v.comp (.inclusion sdiff_subset)) (q'.comp e) := congrArg (winding · e) (hv v)
  exact edgeTwist_ext fun e => congrArg₂ (fun a b => _ ^ a * _ ^ ((b - _) / 2)) (he u e) (he v e)

end HandleCalculus.Gompf
