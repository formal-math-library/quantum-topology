/-
Framed links of an open set without punctures, taken to generalized framed links.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotPush
import Canon.Published2.RogerYang.FramedLinkImage

/-!
# The generalized framed link of a framed link over an open set

The proofs on the skein algebra of arcs and links take a framed link over an open subset of the
surface without punctures to a generalized framed link.  The official construction does this for
every embedding of a surface that misses the punctures.

## Main results

* `Published2.Links.RogerYang.ofFramedLink_subtype_val`
-/

open scoped Manifold ContDiff

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {U : TopologicalSpace.Opens Sbar}

/-- **The generalized framed link of a framed link** over an open subset `U` without punctures, as
the proofs form it, is the official one for the inclusion of `U` in the surface. -/
theorem ofFramedLink_subtype_val (hU : ∀ x : U, x.1 ∉ V)
    (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) :
    Published2.RogerYang.ofFramedLink (f := ((↑) : U → Sbar)) contMDiff_subtype_val
        Subtype.val_injective
        (fun x => by
          rw [Manifold.mfderiv_opens_subtype_val]
          exact Function.injective_id) hU K =
      Skein.RogerYang.pushLink hU K :=
  rfl

end Published2.Links.RogerYang
