import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Published2.AmbientIsotopy.Flow
import Canon.Published3.Knot.MovedLink

/-!
# Links moved by ambient isotopies, and the isotopies of flows

Some proofs use links of `ℝ³` of period one and their own ambient isotopies. The change of parameter
`t ↦ 2πt` and the bijection `AmbientIsotopy.official` turn them into the official ones. Under these
correspondences the link that arrives at the end of an isotopy is the same, and so is the isotopy of
a smooth one-parameter group of diffeomorphisms.

## Main results

* `Published3.Links.toPeriodOne_movedLink`, `Published3.Links.ofPeriodOne_move`: the moved links.
* `Published3.Links.official_ofFlow`: the isotopies of flows.
-/

open scoped Manifold ContDiff
open Knot

namespace Published3.Links

/-- **The image of a link under an ambient isotopy**: the official image of a link of period `2π`,
read with period one, is the image of the link of period one. -/
theorem toPeriodOne_movedLink {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ψ : Canon.AmbientIsotopy) :
    ((AmbientIsotopy.official ψ).movedLink L).toPeriodOne = L.toPeriodOne.move ψ :=
  rfl

/-- **The image of a link under an ambient isotopy**, for every link of period one and every
numbering of its components. -/
theorem ofPeriodOne_move {n : ℕ} (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents)
    (ψ : Canon.AmbientIsotopy) :
    Link.ofPeriodOne (M.move ψ) e = (AmbientIsotopy.official ψ).movedLink (Link.ofPeriodOne M e) :=
  rfl

/-- **The isotopy of a flow**: a smooth one-parameter group of diffeomorphisms of `ℝ³` is a smooth
flow, and both give the same ambient isotopy. -/
theorem official_ofFlow (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (h0 : ∀ x, f 0 x = x)
    (hadd : ∀ s t x, f s (f t x) = f (s + t) x) :
    AmbientIsotopy.official (Canon.AmbientIsotopy.ofFlow f hf h0 hadd) =
      Published2.AmbientIsotopy.ofFlow
        ⟨f, hf.continuous, fun s t x => (hadd s t x).symm, h0⟩ (by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact hf.contMDiff) :=
  Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

end Published3.Links
