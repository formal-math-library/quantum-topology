import Canon.InfinityCat.AccessibleFunctor
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Comparison

/-!
# Right adjoints that preserve filtered colimits

Let `F ⊣ G` be an adjunction of quasicategories and `S` a set of objects of the source that
detects invertible edges and consists of compact objects with compact images.  For a small
filtered diagram with a colimit in the target, composition with the edge from the colimit of the
image diagram to the image of the colimit is an equivalence on the mapping spaces out of each
member of `S`, so that edge is invertible: `G` preserves the colimit.

See more: Lurie, *Higher topos theory*, Propositions 5.4.7.7 and 5.5.7.2.

## Main results

* `InfinityCat.Adjunction.mapsToColimit_of_detectsInvertible`
* `InfinityCat.Adjunction.isAccessibleFunctor_right`: the right adjoint is accessible.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **A right adjoint preserves a filtered colimit** if a set of compact objects with compact
images detects invertible edges and the image diagram has a colimit. -/
theorem mapsToColimit_of_detectsInvertible (adj : InfinityCat.Adjunction F G)
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) {S : Set (C.obj _⦋0⦌)}
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hFS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ (F.hom.app _ s)) (hdet : DetectsInvertible S)
    {K : SSet.{u}} [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K)
    {p : K ⟶ D.obj} {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (hcol : ∃ c' : (coconeSpace (p ≫ G.hom)) _⦋0⦌, SSet.IsColimitCocone c') :
    MapsToColimit G.hom c := by
  obtain ⟨c', hc'⟩ := hcol
  obtain ⟨k⟩ := IsCardinalFiltered.nonempty_vertex hκ hK
  obtain ⟨u, σ, h₂, h₀, h₁, hcolim⟩ :=
    exists_comparisonEdge (d := (coconeSpaceMap G.hom p).app _ c) hc'
  refine (mapsToColimit_iff G.hom c).2 (hcolim (hdet u fun s hs => ?_))
  exact solvesBoxes_forget_of_witness s k h₂ h₀ h₁
    (isWeakEquivalence_legProj c' (hS s hs K inferInstance _ c' hK hc'))
    (adj.isWeakEquivalence_legProj_map c (hFS s hs K inferInstance p c hK hc))

/-- A right adjoint into a cocomplete quasicategory is accessible if compact objects with compact
images detect invertible edges there. -/
theorem isAccessibleFunctor_right (adj : InfinityCat.Adjunction F G) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hC : SSet.IsCocomplete.{w} C.obj) {S : Set (C.obj _⦋0⦌)}
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hFS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ (F.hom.app _ s)) (hdet : DetectsInvertible S) :
    IsAccessibleFunctor.{w} G.hom :=
  ⟨κ, hκ, fun K hKs p _ hK hc => by
    have := hKs
    exact adj.mapsToColimit_of_detectsInvertible hκ.aleph0_le hS hFS hdet hK hc
      (hC K hKs (p ≫ G.hom))⟩

end InfinityCat.Adjunction
