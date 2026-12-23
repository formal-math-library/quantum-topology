/-
The contact framing of a transverse link and its linking numbers: the definitions agree.
-/
import Canon.Lemmas.Knot.ContactPushoff
import Canon.Lemmas.Knot.GaussFormula
import Canon.Published.Contact.ContactFraming

/-!
# The contact framing of a transverse link

The section `∂_x + y ∂_z` of the standard contact planes of `ℝ³` frames a transverse link, and the
linking numbers of the components with the components pushed off along this section do not depend
on the distance, as long as it is small.  The framed link and the linking numbers are each defined
twice in the library, the numbers once for every distance and once as the value for all small
distances.

## Main results

* `Published.Links.ContactFraming.contactFramed_eq`: the framed links are equal.
* `Published.Links.ContactFraming.contactLinking_eq_lk`: the linking numbers for every distance are
  linking numbers of pairs of curves.
* `Published.Links.ContactFraming.eventually_contactLinking_eq`: the linking numbers for small
  distances are the linking numbers without a distance.
* `Published.Links.ContactFraming.contactLinkingNumber_eq_limUnder`: the latter are the limits of
  the former, for every link.
-/

open Filter Topology
open scoped Manifold

namespace Published.Links.ContactFraming

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- `Knot.Link.IsTransverse.contactFramed` is `Published.Contact.contactFraming`: for every
transverse link they are the same framed link. -/
theorem contactFramed_eq (h : L.IsTransverse) :
    h.contactFramed = Published.Contact.contactFraming L h :=
  rfl

/-- For every link and every distance `ε`, the number `Knot.Link.contactLinking` is the linking
number `Knot.lk` of the component `i` with the component `j` pushed off by `ε` along the section of
the contact planes. -/
theorem contactLinking_eq_lk (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ)
    (i j : Fin n) : L.contactLinking ε i j =
      Knot.lk (L i) fun t => L j t + ε • Knot.contactSection (L j t) := by
  simp only [Knot.lk, Knot.integral_det_eq_linkingIntegral, Knot.Link.contactLinking,
    Knot.curveLinkingNumber]

/-- For every link the number `Published.Contact.contactLinkingNumber` is the limit of the numbers
`Knot.Link.contactLinking` for push-offs by smaller and smaller distances. -/
theorem contactLinkingNumber_eq_limUnder (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : Fin n) : Published.Contact.contactLinkingNumber L i j =
      limUnder (𝓝[>] (0 : ℝ)) fun ε => L.contactLinking ε i j := by
  simp only [Published.Contact.contactLinkingNumber, contactLinking_eq_lk]

/-- The linking numbers `Knot.Link.contactLinking` of a transverse link, with the components pushed
off by a distance `ε`, are the numbers `Published.Contact.contactLinkingNumber` for all small
`ε > 0`. -/
theorem eventually_contactLinking_eq (h : L.IsTransverse) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
    L.contactLinking ε i j = Published.Contact.contactLinkingNumber L i j := by
  obtain ⟨k, ε₀, hε₀, hk⟩ := h.exists_contactLinking
  have hk' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      L.contactLinking ε i j = if i = j then k i else L.linkingNumber i j := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using hk ε hε.1 hε.2
  filter_upwards [hk'] with ε hε i j
  rw [hε, contactLinkingNumber_eq_limUnder]
  exact ((tendsto_const_nhds.congr' (hk'.mono fun _ h => (h i j).symm)).limUnder_eq).symm

end Published.Links.ContactFraming
