/-
The fundamental classes of the boundary detect stable sets in the groups of the outer pieces.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Atoroidal
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Arcs

/-!
# Detection of stable sets in the outer pieces

Let `A` be an irreducible three-manifold with incompressible boundary `S`, cut along tori, and let
an outer piece be geometrically atoroidal.  Then generating two-cycles of the groups of those
components of `S` in the piece which are no tori detect stable sets in the group of the piece.

## Main results

* `UniversalPairing.detectsStableSets_componentHom`
-/

open BordismB Canon.ProfiniteBoundary Function NormalSurfaces.TorusUniqueness Set Topology
  FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {F : TopBandFamily A.carrier}
  {a : A.carrier}

/-- A component of the boundary is embedded in a part that contains it. -/
theorem isEmbedding_componentMap {s : S.carrier} {P : Set A.carrier}
    (h : ∀ t ∈ connectedComponent s, boundaryInclusion A t ∈ P) :
    IsEmbedding (componentMap (boundaryInclusion A) h) :=
  .of_comp (ContinuousMap.continuous _) continuous_subtype_val
    (A.isBoundary_boundaryMap.2.1.comp .subtypeVal)

/-- The group of a boundary component embeds in that of its piece if it embeds in that of the
manifold. -/
theorem componentHom_injective
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s)) (Γ : OuterArcs A F a)
    (v : OuterPiece A F) (i : {i // outerPiece A F i = v}) : Injective (Γ.componentHom v i) := by
  refine .of_comp (f := Γ.pieceHom v) ?_
  rw [funext (Γ.pieceHom_componentHom v i) (f := Γ.pieceHom v ∘ Γ.componentHom v i)]
  exact (peripheral_injective_iff _ _).2 (hinj _)

/-- The image of the group of a boundary component. -/
theorem range_componentHom (Γ : OuterArcs A F a) (v : OuterPiece A F)
    (i : {i // outerPiece A F i = v}) :
    (Γ.componentHom v i).range = (peripheral (outerMap i) (Γ.inner v i)).range := by
  rw [OuterArcs.componentHom, MonoidHom.range_comp, MonoidHom.range_eq_top.2
    (MulEquiv.surjective _), ← MonoidHom.range_eq_map]

/-- A component of the boundary of an outer piece which is no torus is one of the surface. -/
theorem exists_mem_range_outerMap {v : OuterPiece A F} {y : v.1}
    (hy : y ∈ TopManifold.boundary 3 v.1)
    (h : IsEmpty (connectedComponentIn (TopManifold.boundary 3 v.1) y ≃ₜ Circle × Circle)) :
    ∃ i : {i // outerPiece A F i = v}, y ∈ range (outerMap i) := by
  obtain ⟨_, i₀, rfl⟩ := v
  have hx := boundaryInclusion_mem_cut A F (Quotient.out i₀.1)
  obtain ⟨s, hs⟩ := exists_boundaryInclusion_eq A hx hy h
  let c := ConnectedComponents.mk s
  have hc : s ∈ connectedComponent (Quotient.out c) :=
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq c).symm
  have hmem : ∀ t ∈ connectedComponent (Quotient.out c), boundaryInclusion A t ∈
      F.piece (boundaryInclusion A (Quotient.out i₀.1)) := fun t ht => by
    have h1 := boundaryInclusion_mem_piece A F (s := s) (connectedComponent_eq hc ▸ ht)
    rwa [hs, TopBandFamily.piece, ← connectedComponentIn_eq y.2] at h1
  have hyr : y ∈ range (componentMap (boundaryInclusion A) hmem) := ⟨⟨s, hc⟩, Subtype.ext hs⟩
  have hcT := connectedComponentIn_boundary_piece A hx hmem
  rw [← hcT] at hyr
  have hnt : c ∈ nonTori S := ⟨fun e => h.false <|
    (Homeomorph.setCongr ((connectedComponentIn_eq hyr).symm.trans hcT)).trans
      ((isEmbedding_componentMap hmem).toHomeomorph.symm.trans e)⟩
  have hv : outerPiece A F ⟨c, hnt⟩ = ⟨_, i₀, rfl⟩ :=
    Subtype.ext (connectedComponentIn_eq (hmem _ mem_connectedComponent)).symm
  exact ⟨⟨⟨c, hnt⟩, hv⟩, ⟨s, hc⟩, Subtype.ext hs⟩

/-- The boundary components of an outer piece that come from the surface. -/
theorem connectedComponentIn_outerMap {v : OuterPiece A F} (i : {i // outerPiece A F i = v}) :
    connectedComponentIn (TopManifold.boundary 3 v.1) (outerMap i (componentPoint _)) =
      range (outerMap i) := by
  obtain ⟨i, rfl⟩ := i
  exact connectedComponentIn_boundary_piece A (boundaryInclusion_mem_cut A F _) _

/-- They are disjoint. -/
theorem disjoint_range_outerMap {v : OuterPiece A F} {i j : {i // outerPiece A F i = v}}
    (hij : i ≠ j) : Disjoint (range (outerMap i)) (range (outerMap j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ ⟨t', ht⟩
  refine hij (Subtype.ext (Subtype.ext ?_))
  have htt : (t' : S.carrier) = t :=
    A.isBoundary_boundaryMap.2.1.injective (congrArg Subtype.val ht)
  rw [← Quotient.out_eq i.1.1, ← Quotient.out_eq j.1.1]
  exact ConnectedComponents.coe_eq_coe.2
    ((connectedComponent_eq t.2).trans (connectedComponent_eq (htt ▸ t'.2)).symm)

/-- The components of a surface are path connected, and locally so. -/
theorem pathConnectedSpace_component (s : S.carrier) :
    PathConnectedSpace (connectedComponent s) ∧
      LocallyPathConnectedSpace (connectedComponent s) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  exact ⟨isPathConnected_iff_pathConnectedSpace.1
    (pathComponent_eq_connectedComponent s ▸ isPathConnected_pathComponent),
    isOpen_connectedComponent.locallyPathConnectedSpace⟩

/-- **An outer piece of an irreducible manifold** is a compact connected orientable irreducible
manifold. -/
theorem isOrientableManifold_outerPiece (hA : Manifold3.IsIrreducible A.carrier)
    (v : OuterPiece A F) : Canon.IsOrientableManifold 3 v.1 ∧ Manifold3.IsIrreducible v.1 ∧
      CompactSpace v.1 ∧ ConnectedSpace v.1 := by
  have := secondCountableTopology_carrier A
  have hor : Canon.IsOrientableManifold 3 A.carrier := by
    have : IsManifold (𝓡∂ 3) 1 A.carrier := .of_le (n := ∞) (by simp)
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨A.orientation⟩
  obtain ⟨_, i, rfl⟩ := v
  have hx := boundaryInclusion_mem_cut A F (Quotient.out i.1)
  exact ⟨F.isOrientableManifold_piece hx hor,
    (Manifold3.isIrreducible_iff_other (isTopologicalManifold_piece A hx)).2
      (F.isIrreducible_piece hx ((Manifold3.isIrreducible_iff_other (.ofOther hor.1)).1 hA)),
    compactSpace_piece A hx, connectedSpace_piece A hx⟩

/-- **The boundary detects stable sets in the outer pieces.**  For a geometrically atoroidal outer
piece of an irreducible manifold with incompressible boundary, two-cycles on the groups of the
boundary components of which all two-cycles are multiples detect stable sets. -/
theorem detectsStableSets_componentHom (hA : Manifold3.IsIrreducible A.carrier)
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s)) {v : OuterPiece A F}
    (hv : IsGeomAtoroidal v.1) (Γ : OuterArcs A F a)
    {z : ∀ c : ConnectedComponents S.carrier, FundamentalGroup S.carrier (Quotient.out c) ×
      FundamentalGroup S.carrier (Quotient.out c) →₀ ℝ}
    (hz : ∀ c (d : FundamentalGroup S.carrier (Quotient.out c) ×
        FundamentalGroup S.carrier (Quotient.out c) →₀ ℝ),
      (∀ h : FundamentalGroup S.carrier (Quotient.out c) → ℝ,
        Finsupp.linearCombination ℝ (fun gh => h gh.1 + h gh.2 - h (gh.1 * gh.2)) d = 0) →
      ∃ t : ℝ, ∀ f : FundamentalGroup S.carrier (Quotient.out c) →
          FundamentalGroup S.carrier (Quotient.out c) → ℝ,
        (∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) →
        Finsupp.linearCombination ℝ (fun gh => f gh.1 gh.2) d =
          t * Finsupp.linearCombination ℝ (fun gh => f gh.1 gh.2) (z c))
    [Fintype {i // outerPiece A F i = v}] :
    DetectsStableSets (Γ.componentHom v) fun i => z i.1 := by
  obtain ⟨hV, hirr, _, _⟩ := isOrientableManifold_outerPiece hA v
  have hpc (i : {i // outerPiece A F i = v}) := pathConnectedSpace_component (Quotient.out i.1.1)
  have (i : {i // outerPiece A F i = v}) := (hpc i).1
  have (i : {i // outerPiece A F i = v}) := (hpc i).2
  exact detectsStableSets_of_isGeomAtoroidal hV hirr hv
    (fun i => isEmbedding_componentMap (boundaryInclusion_mem_outerPiece i))
    connectedComponentIn_outerMap (fun i j => disjoint_range_outerMap) (fun i => i.1.2)
    (fun y hy h => exists_mem_range_outerMap hy h) (Γ.inner v) (componentHom_injective hinj Γ v)
    (range_componentHom Γ v) fun i => hz i.1.1

end UniversalPairing
