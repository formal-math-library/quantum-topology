/-
Enhanced knot contact homology and the knot group.
-/
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Isomorphic
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.KnotTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.KnotGroup
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant

/-!
# Enhanced knot contact homology knows the knot group

If each knot has data whose triple is the triple of cords, then an isomorphism of triples gives an
isomorphism of the knot groups that carries one peripheral pair to the other.

## Main results

* `KnotContact.exists_mulEquiv_of_hasCordTriple`
-/

noncomputable section

open scoped Manifold

namespace KnotContact

/-- Isotopic knots have isotopic images in the sphere. -/
theorem isotopicB_associatedSphereLink {K K' : SpaceKnot} (h : K.IsotopicB K') :
    K.associatedSphereLink.IsotopicB K'.associatedSphereLink := by
  rw [Lasagna.associatedSphereLink_eq, Lasagna.associatedSphereLink_eq]
  exact Knot.Link.isotopic_toSphere_iff.2 h

/-- **The triple of enhanced knot contact homology knows the knot group with its peripheral
system**, if each knot has choices with the triple of cords. -/
theorem exists_mulEquiv_of_hasCordTriple
    (hcord : ∀ K : SpaceKnot, ∃ K₁ : SpaceKnot, K₁.IsotopicB K ∧
      ∃ C : LinkChoices K₁, C.HasCordTriple) {K K' K₁ K₁' : SpaceKnot} {C : LinkChoices K₁}
    {C' : LinkChoices K₁'} (h : K₁.IsotopicB K) (h' : K₁'.IsotopicB K')
    (hCC' : C.IsomorphicFixingTorus C') {x : K.associatedSphereLink.complement}
    {x' : K'.associatedSphereLink.complement}
    {m l : FundamentalGroup K.associatedSphereLink.complement x}
    {m' l' : FundamentalGroup K'.associatedSphereLink.complement x'}
    (hp : Knot.IsPeripheralPair K.associatedSphereLink m l)
    (hp' : Knot.IsPeripheralPair K'.associatedSphereLink m' l') :
    ∃ φ : FundamentalGroup K.associatedSphereLink.complement x ≃*
        FundamentalGroup K'.associatedSphereLink.complement x',
      φ m = m' ∧ φ l = l' ∧
        (Subgroup.closure {m, l}).map φ.toMonoidHom = Subgroup.closure {m', l'} := by
  obtain ⟨K₀, hK₀, C₀, x₀, t, ht, hC₀⟩ := hcord K
  obtain ⟨K₀', hK₀', C₀', x₀', t', ht', hC₀'⟩ := hcord K'
  obtain ⟨φ, hφ⟩ := hC₀.exists_mulEquiv (Knot.Link.uniqueProds_fundamentalGroup _ _) hC₀'
    ((LinkChoices.IsomorphicFixingTorus.of_isotopicB (hK₀.trans h.symm) C₀ C).trans
      (hCC'.trans (.of_isotopicB (h'.trans hK₀'.symm) C' C₀')))
  obtain ⟨e, he, he'⟩ :=
    (isotopicB_associatedSphereLink hK₀.symm).exists_mulEquiv_of_isPeripheralPair hp ht
  obtain ⟨f, hf, hf'⟩ := (isotopicB_associatedSphereLink hK₀').exists_mulEquiv_of_isPeripheralPair
    ht' hp'
  have h1 : f (φ (e m)) = m' := by rw [he, hφ, hf]
  have h2 : f (φ (e l)) = l' := by rw [he', hφ, hf']
  refine ⟨(e.trans φ).trans f, h1, h2, ?_⟩
  rw [MonoidHom.map_closure, Set.image_pair]
  exact congrArg₂ (fun a b => Subgroup.closure {a, b}) h1 h2

end KnotContact

end
