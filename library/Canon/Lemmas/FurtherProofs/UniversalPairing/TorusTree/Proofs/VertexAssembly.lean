/-
Recognition of a three-manifold over a surface by the marks of its torus tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.VertexGroups
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.VertexAssembly

/-!
# Recognition by the marks of the torus tree

Two irreducible three-manifolds have the same incompressible boundary and are cut along tori.  In a
common completion of their fundamental groups the components of the boundary are conjugate, and
marks of the inner vertices of their trees correspond.  Then the vertices of the trees are matched.
If every edge of the trees has a partner, then so are the edges.  If moreover the groups of the
inner vertices have isomorphisms that respect this matching, then the manifolds are equivalent
relative to their boundary.

## Main results

* `UniversalPairing.IsTorusSide.isVertexMatching`: the matching of the vertices.
* `UniversalPairing.IsTorusSide.isDartMatching`: the matching of the edges.
* `UniversalPairing.IsTorusSide.exists_isVertexIso`: the groups of the vertices.
* `UniversalPairing.IsTorusSide.equiv`: the equivalence.
-/

noncomputable section

open Set Function Topology MulAction FieldTheoryResults.UniversalPairing
open BordismB (SigmaManifold)
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}
  {W W' : Type} [MulAction (FundamentalGroup A.carrier a) W]
  {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
  {β : ∀ k, W' → OrbitQuotient W (permKernel (FundamentalGroup A.carrier a) k)}
  {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W'}

namespace IsTorusSide

/-- The matching of the vertices of two trees by marks and by the components of the boundary. -/
abbrev Matches (hA : IsTorusSide C g) (hB : IsTorusSide D d)
    (j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a))
    (q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a))
    (β : ∀ k, W' → OrbitQuotient W (permKernel (FundamentalGroup A.carrier a) k))
    (ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W)
    (ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W') :
    Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) →
      Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) →
        permLimit (FundamentalGroup A.carrier a) → Prop :=
  MatchesVertices j q β hA.inner hB.inner ν ν' hA.vertex hB.vertex

variable [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] (hA : IsTorusSide C g)
  (hB : IsTorusSide D d)

/-- The elements that carry one vertex at the boundary to another correspond. -/
theorem exists_smul_vertex_iff (hj : IsCompletionMap j)
    (hq : ∀ k c, j (peripheral (boundaryInclusion B) (d k) c) =
      q k * toPermLimit _ (peripheral (boundaryInclusion A) (g k) c) * (q k)⁻¹)
    (k l : ConnectedComponents S.carrier) (p : permLimit (FundamentalGroup A.carrier a)) :
    (∃ x, x • hA.vertex k = hA.vertex l ∧ toPermLimit _ x = p) ↔
      ∃ y, y • hB.vertex k = hB.vertex l ∧ j y = q l * p * (q k)⁻¹ :=
  exists_smul_boundaryVertex_iff hA.isIrreducible hB.isIrreducible hA.injective_map hB.injective_map
    hA.isLeastCut hB.isLeastCut hj g d hq _ _ k l p

variable [Nonempty S.carrier]

/-- **The vertices of the trees are matched**, when marks of the inner vertices are identified in a
common completion. -/
theorem isVertexMatching [MulAction (FundamentalGroup B.carrier b) W'] {O Q K : Type}
    {M : ConnectedComponents S.carrier → Type} {P : Marking O Q K (FundamentalGroup A.carrier a) W}
    {P' : Marking O Q K (FundamentalGroup B.carrier b) W'} {m : ∀ k, M k → W} {n : ∀ k, M k → W'}
    (h : IsMarkedCompletion P (fun k => peripheral (boundaryInclusion A) (g k)) m P'
      (fun k => peripheral (boundaryInclusion B) (d k)) n j q β)
    (hν : IsVertexMark (FundamentalGroup A.carrier a) hA.inner ν)
    (hν' : IsVertexMark (FundamentalGroup B.carrier b) hB.inner ν') :
    IsVertexMatching j hA.tree hB.tree
      (hA.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) hA.vertex)
      (hB.inner ∪ boundaryVertices (FundamentalGroup B.carrier b) hB.vertex)
      (hA.Matches hB j q β ν ν') := by
  have key := hA.exists_smul_vertex_iff hB h.isCompletionMap fun k c =>
    Subtype.ext <| funext fun i => (h.isMarkedExtension i).map_hom k c
  refine h.isVertexMatching hν hν' (fun k l x hx => (key k l _).1 ⟨x, hx, rfl⟩) (fun k l y hy => ?_)
    (disjoint_left.2 fun _ h => h.1) (disjoint_left.2 fun _ h => h.1)
    (fun _ => hA.separatesEdges isCompletionMap_toPermLimit)
    (fun _ => hB.separatesEdges h.isCompletionMap) (fun _ _ => hA.mem_or_mem) fun _ _ hvw _ _ =>
      hA.isTorusTree.commute hvw
  obtain ⟨x, hx, hxy⟩ := (key k l ((q l)⁻¹ * j y * q k)).2 ⟨y, hy, by group⟩
  exact ⟨x, hx, by rw [hxy]; group⟩

variable (h : IsVertexMatching j hA.tree hB.tree
    (hA.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) hA.vertex)
    (hB.inner ∪ boundaryVertices (FundamentalGroup B.carrier b) hB.vertex)
    (hA.Matches hB j q β ν ν'))
  (hex' : ∀ e, hB.tree.Adj e.1 e.2 → ∃ c p,
    MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν') c e p)
include h hex'

/-- **The edges of the trees are matched**, if every edge of the second tree has a partner. -/
theorem isDartMatching :
    IsDartMatching (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree hB.tree
      (MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν')) :=
  h.isDartMatching (fun x _ _ => hA.isTorusTree.smul_adj x) (fun y _ _ => hB.isTorusTree.smul_adj y)
    hex' fun _ hv => .inr fun _ _ => (hB.isKleinVertex hv).exists_smul_eq
      fun y _ _ => hB.isTorusTree.smul_adj y

/-- **Isomorphisms of the groups of the vertices.**  Let the vertices and edges of the trees of two
manifolds with the same boundary be matched in a common completion.  If the group of each lattice
vertex is carried to that of its partner, and the partners of the neighbours of a Klein vertex are
neighbours of one vertex, then the groups of all vertices that are not Seifert vertices have
isomorphisms that respect the matching. -/
theorem exists_isVertexIso (hj : IsCompletionMap j)
    (hq : ∀ k c, j (peripheral (boundaryInclusion B) (d k) c) =
      q k * toPermLimit _ (peripheral (boundaryInclusion A) (g k) c) * (q k)⁻¹)
    (hex : ∀ c, hA.tree.Adj c.1 c.2 → ∃ e p,
      MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν') c e p)
    (hlattice : ∀ v ∈ hA.inner, IsLatticeVertex (FundamentalGroup A.carrier a) hA.tree v →
      ∃ v' p, MatchesMarks β hA.inner hB.inner ν ν' v v' p ∧
        CarriesStabilizer (toPermLimit (FundamentalGroup A.carrier a)) j v v' p)
    (hklein : ∀ v u w, IsKleinVertex (FundamentalGroup A.carrier a) hA.tree v →
      hA.tree.Adj v u → hA.tree.Adj v w → u ≠ w → ∃ v' u' w' p,
        MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν') (v, u) (v', u') p ∧
          hB.tree.Adj v' w' ∧ u' ≠ w' ∧ hA.Matches hB j q β ν ν' w w' p)
    {w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hseifert : w ∈ hA.inner → ∀ t : FundamentalGroup A.carrier a, IsSeifertVertex hA.tree w t →
      ∃ (w' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
        (φ : stabilizer (FundamentalGroup A.carrier a) w ≃*
          stabilizer (FundamentalGroup B.carrier b) w'),
        RespectsMatching (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree
          (MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν')) φ) :
    ∃ (w' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
      (φ : stabilizer (FundamentalGroup A.carrier a) w ≃*
        stabilizer (FundamentalGroup B.carrier b) w'),
      IsVertexIso (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree
        (MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν'))
        (fun k => peripheral (boundaryInclusion A) (g k))
        (fun k => peripheral (boundaryInclusion B) (d k)) hA.vertex hB.vertex φ := by
  have := residuallyFinite_of_isIrreducible_carrier hA.isIrreducible a
  have := residuallyFinite_of_isIrreducible_carrier hB.isIrreducible b
  have hi := (isCompletionMap_toPermLimit (X := FundamentalGroup A.carrier a)).injective
  have hD := hA.isDartMatching hB h hex'
  have key := hA.exists_smul_vertex_iff hB hj hq
  refine h.exists_isVertexIso (fun x _ _ => hA.isTorusTree.smul_adj x)
    (fun y _ _ => hB.isTorusTree.smul_adj y) hex hi hj.injective hq
    (fun k l x hx => (key k l _).1 ⟨x, hx, rfl⟩) (fun k l y hy => ?_)
    (fun k => .inl (.inr (matchesBoundary_self k))) subset_union_right (fun _ => hA.isCuspVertex)
    (fun k => hB.isCuspVertex ⟨k, 1, one_smul _ _⟩) fun hv => ?_
  · obtain ⟨x, hx, hxy⟩ := (key k l ((q l)⁻¹ * j y * q k)).2 ⟨y, hy, by group⟩
    exact ⟨x, hx, by rw [hxy]; group⟩
  by_cases hK : IsKleinVertex (FundamentalGroup A.carrier a) hA.tree w
  · have hvS : w ∉ hA.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) hA.vertex := fun h1 =>
      h1.elim (fun h1 => h1.2 hK) hv
    obtain ⟨k, u, hk, hu, hku, -⟩ := id hK
    have hw := hA.isTorusTree.smul_adj k hu
    rw [hk] at hw
    obtain ⟨v', u', w', p, hp, hw', huw', hN⟩ := hklein w u (k • u) hK hu hw hku.symm
    exact ⟨v', h.exists_respectsMatching_of_isKleinVertex hD hi hj.injective hA.isTorusTree
      hB.isTorusTree hvS hK (hB.isKleinVertex ((h.mem_iff hp.2.2.1).not.1 hvS)) hp
      (.inl ⟨_, w', hw, hku, hw', huw'.symm, hN⟩)⟩
  rcases hA.isLatticeVertex_or ⟨hv, hK⟩ with h1 | ⟨t, h1⟩
  · obtain ⟨v', p, hp, hvp⟩ := hlattice w ⟨hv, hK⟩ h1
    have h2 : IsLatticeVertex (FundamentalGroup B.carrier b) hB.tree v' := by
      refine (hB.isLatticeVertex_or hp.2.1).resolve_right fun ⟨t, h2⟩ => ?_
      obtain ⟨φ, -⟩ := hvp.exists_mulEquiv hi hj.injective
      obtain ⟨c, -⟩ := h2.exists_fibreClass
      exact (isEmpty_fibreClass_congr φ.symm h1.isEmpty_fibreClass).false c
    obtain ⟨φ, -, hφ⟩ := h.exists_respectsMatching (fun x _ _ => hA.isTorusTree.smul_adj x)
      (fun y _ _ => hB.isTorusTree.smul_adj y) hex hi hj.injective (.inl hp.1) (.inl (.inl hp)) hvp
      (h1.isCuspVertex hA.isTorusTree) (h2.isCuspVertex hB.isTorusTree)
    exact ⟨v', φ, hφ⟩
  · exact hseifert ⟨hv, hK⟩ t h1

omit h hex' in
/-- **Recognition by the groups of the vertices.**  If the groups of all vertices have isomorphisms
that respect a matching of the edges and the groups of the boundary components, then the manifolds
are equivalent relative to their boundary. -/
theorem equiv {P : Type} [Group P] {i : FundamentalGroup A.carrier a →* P}
    {j : FundamentalGroup B.carrier b →* P} (hj : Injective j) {r}
    (hD : IsDartMatching i j hA.tree hB.tree r)
    (hφ : ∀ w, ∃ (w' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
      (φ : stabilizer (FundamentalGroup A.carrier a) w ≃*
        stabilizer (FundamentalGroup B.carrier b) w'),
      IsVertexIso i j hA.tree r (fun k => peripheral (boundaryInclusion A) (g k))
        (fun k => peripheral (boundaryInclusion B) (d k)) hA.vertex hB.vertex φ) : A.Equiv B :=
  hD.equiv hA.isIrreducible hB.isIrreducible hA.isEmpty_sphere hA.exists_mem hA.injective g d
    hA.isTorusTree hB.isTorusTree hj hA.vertex hA.peripheral_smul_vertex fun w =>
      (hφ w).imp fun _ => Exists.imp fun _ h => ⟨h.respectsMatching, fun _ _ hx =>
        (h.exists_conj hx).imp fun _ => And.right⟩

end IsTorusSide

end UniversalPairing
