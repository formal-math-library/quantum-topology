import Canon.Lemmas.Virtual.Pairs
import Canon.Published2.VirtualLink.Hopf

/-!
# Links in the thickened torus

The proofs make links in the thickened torus into values of `Virtual.SurfaceLink` by
`Virtual.Witnesses.torusPair`. This is the official construction for links in a thickened connected
surface. The links of a meridian and a longitude at two different heights are the official virtual
Hopf links.

## Main results

* `Published2.Links.Virtual.torusPair_eq_ofConnected`: links in the thickened torus.
* `Published2.Links.Virtual.link_hopf_eq_hopfAt`, `Published2.Links.Virtual.hopfPairAt_eq_hopf`:
  a meridian and a longitude.
* `Published2.Links.Virtual.hopfPair_eq_hopf`, `Published2.Links.Virtual.hopfPairSwapped_eq_hopf`:
  the two links that the proofs use.
-/

open Virtual.Witnesses
open scoped Manifold

namespace Published2.Links.Virtual

/-- For every link with at least one component in the interior of the thickened torus, the pair of
the proofs is the official one for the torus with its standard orientation. -/
theorem torusPair_eq_ofConnected {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) :
    torusPair L h = VirtualLink.ofConnected finrank_torusModel Surface.torusOrientation L h :=
  rfl

variable {a b : unitInterval}

/-- For all different heights `a` and `b` strictly between `0` and `1`, the link of the meridian at
the height `a` and the longitude at the height `b` is that of the official virtual Hopf link. -/
theorem link_hopf_eq_hopfAt (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a ≠ b) :
    (VirtualLink.hopf ha hb hab).link = hopfAt a b hab :=
  Knot.Link.ext <| Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- For the same heights `Virtual.Witnesses.hopfPairAt`, the thickened torus with this link, is the
official virtual Hopf link. -/
theorem hopfPairAt_eq_hopf (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a ≠ b) :
    hopfPairAt a b hab ha hb = VirtualLink.hopf ha hb hab := by
  have key {L L' : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 2}
      (h : L = L') (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
      (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) :
      torusPair L hL = torusPair L' hL' := by
    subst h
    rfl
  exact key (link_hopf_eq_hopfAt ha hb hab).symm _ _

/-- The virtual Hopf link of the proofs is the official one with the meridian at the height `2/3`
and the longitude at the height `1/3`. -/
theorem hopfPair_eq_hopf :
    hopfPair = VirtualLink.hopf twoThirds_mem_Ioo third_mem_Ioo third_ne_twoThirds.symm :=
  hopfPairAt_eq_hopf _ _ _

/-- The virtual Hopf link with the other component on top is the official one with the meridian at
the height `1/3` and the longitude at the height `2/3`. -/
theorem hopfPairSwapped_eq_hopf :
    hopfPairSwapped = VirtualLink.hopf third_mem_Ioo twoThirds_mem_Ioo third_ne_twoThirds :=
  hopfPairAt_eq_hopf _ _ _

end Published2.Links.Virtual
