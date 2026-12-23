import Canon.Bridge.Proofs.Export.TQFT.StandardHandlebodySpace
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic

/-!
# The state space of the surface that bounds standard handlebodies

`Canon.bhmvStateSpace` and the official `Export.StandardStateSpace` are the Blanchet–Habegger–
Masbaum–Vogel space of the surface that bounds standard handlebodies of given genera in `ℝ³`: the
skein module of the handlebodies modulo the skeins that pair to zero with the links outside.  They
are isomorphic for every list of genera, every ring and every value of `A`.

## Main results

* `Published2.Links.BHMV.stateSpaceEquiv`: the isomorphism.
* `Published2.Links.BHMV.stateSpaceEquiv_vector`: it takes the vector of a framed link to that of
  the annuli that thicken it.
* `Published2.Links.BHMV.eq_stateSpaceEquiv`: no other linear map does.
-/

open Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable (genera : List ℕ) (R : Type*) [CommRing R] (A : Rˣ)

/-- The two state spaces of the surface that bounds standard handlebodies are isomorphic. -/
def stateSpaceEquiv : bhmvStateSpace R A genera ≃ₗ[R] Export.StandardStateSpace genera R A :=
  (Export.exists_linearEquiv_standardStateSpace genera R A).choose

variable {genera}

/-- The isomorphism of the state spaces takes the vector of a framed link, given by curves with a
vector field, to the vector of the link of annuli `W` that occupies the same set of space as annuli
`V` isotopic to a thickening of it. -/
theorem stateSpaceEquiv_vector_of_linkClass_eq
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    {V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hV : Skein.OtherBridge.linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid _ _) V)
    {W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)}
    (hW : Subtype.val '' (W : Set (Export.standardHandlebodies genera)) =
      Subtype.val '' (V : Set (standardHandlebodyUnion genera))) :
    stateSpaceEquiv genera R A (bhmvStateSpace.vector R A L) =
      Export.StandardStateSpace.ofLink R A W :=
  (Export.exists_linearEquiv_standardStateSpace genera R A).choose_spec L V W hV hW

/-- The isomorphism of the state spaces takes the vector of a framed link, given by curves with a
vector field, to the vector of the link of annuli `W` that occupies the same set of space as a
thickening `V` of it. -/
theorem stateSpaceEquiv_vector {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    {V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)} (hV : FramedLink.Thickens V L)
    {W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)}
    (hW : Subtype.val '' (W : Set (Export.standardHandlebodies genera)) =
      Subtype.val '' (V : Set (standardHandlebodyUnion genera))) :
    stateSpaceEquiv genera R A (bhmvStateSpace.vector R A L) =
      Export.StandardStateSpace.ofLink R A W :=
  stateSpaceEquiv_vector_of_linkClass_eq R A hV.linkClass_eq hW

/-- The isomorphism is the only linear map that takes the vectors of framed links to those of the
annuli that thicken them. -/
theorem eq_stateSpaceEquiv
    {T : bhmvStateSpace R A genera →ₗ[R] Export.StandardStateSpace genera R A}
    (hT : ∀ (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
      (V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)), FramedLink.Thickens V L →
      ∀ W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera),
        Subtype.val '' (W : Set (Export.standardHandlebodies genera)) =
          Subtype.val '' (V : Set (standardHandlebodyUnion genera)) →
        T (bhmvStateSpace.vector R A L) = Export.StandardStateSpace.ofLink R A W) :
    T = stateSpaceEquiv genera R A := by
  refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun L => ?_)
  obtain ⟨V, hV⟩ := FramedLink.exists_thickens L
  obtain ⟨W, hW⟩ := Export.exists_link_standardHandlebodies V
  exact (hT L V hV W hW).trans (stateSpaceEquiv_vector R A hV hW).symm

end Published2.Links.BHMV

end
