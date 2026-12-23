/-
Isotopies between diffeomorphisms, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy
import Canon.Published2.DifferentialTopology.Isotopy

/-!
# Isotopies between two diffeomorphisms

An isotopy between two diffeomorphisms of closed oriented manifolds is recorded in the proofs,
`Canon.TQFT.Isotopy`, and officially, `Published2.DiffeomorphismIsotopy`, by its track, a
diffeomorphism which preserves the time.  The two notions differ in the place of the time in the
product.

## Main results

* `Published2.Links.TQFT.isotopyEquiv`: the bijection between the two types of isotopies.
* `Published2.Links.TQFT.isotopyEquiv_track`: the two tracks are the same up to the exchange of the
  factors.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TQFT

variable {d : ℕ} {M N : Canon.ClosedOrientedManifold d} {φ ψ : M.carrier → N.carrier}

/-- **Isotopies.**  The isotopies of the proofs from `φ` to `ψ` are in bijection with the official
isotopies from `φ` to `ψ`: the time moves from the second to the first place. -/
def isotopyEquiv : Canon.TQFT.Isotopy φ ψ ≃ DiffeomorphismIsotopy (𝓡 d) (𝓡 d) φ ψ where
  toFun F :=
    { track := ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 d) ℝ M.carrier ∞).trans F.toDiffeomorph).trans
        (Diffeomorph.prodComm (𝓡 d) 𝓘(ℝ, ℝ) N.carrier ℝ ∞)
      fst_track := fun p => F.snd_eq p.swap
      snd_track_of_le := fun t x => F.eq_left x t
      snd_track_of_ge := fun t x => F.eq_right x t }
  invFun G :=
    { toDiffeomorph := ((Diffeomorph.prodComm (𝓡 d) 𝓘(ℝ, ℝ) M.carrier ℝ ∞).trans G.track).trans
        (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 d) ℝ N.carrier ∞)
      snd_eq := fun p => G.fst_track p.swap
      eq_left := fun x t => G.snd_track_of_le t x
      eq_right := fun x t => G.snd_track_of_ge t x }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The track of the official isotopy sends `(t, x)` to `(t, y)` when that of the proofs sends
`(x, t)` to `(y, t)`. -/
theorem isotopyEquiv_track (F : Canon.TQFT.Isotopy φ ψ) (p : ℝ × M.carrier) :
    (isotopyEquiv F).track p = (F.toDiffeomorph p.swap).swap :=
  rfl

end Published2.Links.TQFT

end
