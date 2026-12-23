/-
The even symmetries of the chambers over a geometrically atoroidal manifold form a lattice.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.CompleteInterior
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Extension
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Reflections
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Squares

/-!
# The lattice of a colour pattern

The colour cover of a compact orientable irreducible geometrically atoroidal 3-manifold with a
boundary component that is not a torus has an interior with a complete hyperbolic structure of
finite volume.  Its group is that of the even symmetries of the chambers, which has finite index
in the group of all symmetries; so all symmetries act on hyperbolic space, faithfully and properly
discontinuously, and the reflections in the lifted discs act as reflections in planes.

## Main results

* `Canon.CirclePattern.exists_mulEquiv_even`
* `Canon.CirclePattern.injective_and_exists_refl_eq`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Function Topology Manifold3 Hyperbolic CoxeterExtension
open scoped Manifold
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace Canon.CirclePattern

variable {X W : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [TopologicalSpace W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {P : ColourPattern X} {p : W → X}

/-- **The lattice.** -/
theorem exists_mulEquiv_even (hX : Canon.IsOrientableManifold 3 X)
    (hirr : Manifold3.IsIrreducible X) (hg : IsGeomAtoroidal X)
    (hsh : ∀ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) →
        ∃ f, P.colour f = true ∧
          (connectedComponentIn (TopManifold.boundary 3 X) x ∩ P.face f).Nonempty)
    (hmiss : ∀ x ∈ TopManifold.boundary 3 X,
      Nonempty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) →
        ∀ f, Disjoint (connectedComponentIn (TopManifold.boundary 3 X) x) (P.face f))
    (hnt : ∃ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle))
    (hp : IsCoveringMap p) (hps : Surjective p) :
    ∃ S : CompleteStructure ↥(TopManifold.boundary 3 P.Cover)ᶜ, S.volume < ⊤ ∧
      S.Γ ≤ orientationPreserving ∧ Nonempty (P.Even p ≃* S.Γ) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have := hM.t2Space
  have := hM.secondCountableTopology
  have := IsCoveringMap.t2Space hp
  obtain ⟨x₀, hx₀, hx₀n⟩ := hnt
  obtain ⟨f, hf, -⟩ := hsh x₀ hx₀ hx₀n
  have hcol : ∀ b, ∃ g, P.colour g = b := fun b => P.exists_face_of_colour hf b
  have := ColourPattern.simplyConnectedSpace_chambers_of_irreducible hM hX hirr hp hps hcol
  have hq := ColourPattern.isQuotientCoveringMap_toCover (P := P) hp hps hcol
  obtain ⟨c, hc, hch⟩ :=
    ColourPattern.exists_coveringMap_interior_of_irreducible hM hX hirr hp hps hcol
  have hmiss' : ∀ x ∈ TopManifold.boundary 3 X,
      (∀ g, Disjoint (connectedComponentIn (TopManifold.boundary 3 X) x) (P.face g)) →
        Nonempty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) :=
    fun x hx hd => by
      by_contra hne
      obtain ⟨g, -, y, hy, hyg⟩ := hsh x hx (not_nonempty_iff.1 hne)
      exact disjoint_left.1 (hd g) hy hyg
  have hP : IsToralPiece P.Cover := ColourPattern.isToralPiece_cover hX hirr hp hps hf hmiss'
  have htf := ColourPattern.eq_one_of_pow_eq_one_deckTransformations hX hirr ⟨x₀, hx₀⟩ hp hps
  have hsquare : ∀ a v w v', IsMedialSquare (P.faceGraph p) (ColourPattern.LiftedFace.colour P)
      a v w v' → ColourPattern.HasSquareLoops hq a v w v' := fun a v w v' hs => by
    obtain ⟨Q, hQ, hb, hsd, ha, hv, hw, hv'⟩ :=
      ColourPattern.exists_square_of_isMedialSquare P hp hs
    exact ColourPattern.hasSquareLoops hM hq hQ.continuous hb hsd hs.plain_left hs.plain_right
      hs.shaded_left hs.shaded_right ha hv hw hv'
  -- the interiors in the other part of the library's form
  have hi : ∀ {Y : Type} [TopologicalSpace Y], Canon.IsTopologicalManifoldWithBoundary 3 Y →
      (TopManifold.boundary 3 Y)ᶜ = Canon.manifoldInterior 3 Y := fun h =>
    (TopManifold.IsTopologicalManifold.ofOther h).compl_boundary_eq_other
  let eX := Homeomorph.setCongr (hi hX.1)
  let eD := Homeomorph.setCongr (hi (Y := P.Cover) hP.isIrreducible.1)
  let c₀ : C(Canon.manifoldInterior 3 X, Canon.manifoldInterior 3 P.Cover) :=
    (eD : C(↥(TopManifold.boundary 3 P.Cover)ᶜ, Canon.manifoldInterior 3 P.Cover)).comp
      (c.comp (eX.symm : C(Canon.manifoldInterior 3 X, ↥(TopManifold.boundary 3 X)ᶜ)))
  have hatoroidal : IsGeomAtoroidal P.Cover := by
    refine ColourPattern.isGeomAtoroidal_cover hp hps hq htf hsquare hX.1 hP hg ?_ c₀
      ((hc.comp_homeomorph eX.symm).homeomorph_comp eD) ?_
    · intro x hx hT g
      rw [← TopManifold.boundary_eq_other_of_other hX.1] at hx hT ⊢
      exact hmiss x hx hT g
    · exact hch.comp (ContinuousMap.Homotopic.refl
        (eX.symm : C(Canon.manifoldInterior 3 X, ↥(TopManifold.boundary 3 X)ᶜ)))
  obtain ⟨hS, -⟩ := ColourPattern.not_isVirtuallyBoundary_cover hp hq hP htf hsquare
    (ColourPattern.exists_two_isMedialSquare P hM hp hps ⟨f, hf⟩)
  rcases seifert_or_finiteVolume_of_isGeomAtoroidal hP hatoroidal with h | ⟨S, hvol⟩
  · exact absurd h (not_nonempty_iff.2 hS)
  have hD := TopManifold.IsTopologicalManifold.ofOther hP.isIrreducible.1
  have : ConnectedSpace P.Cover := hq.surjective.connectedSpace hq.isCoveringMap.continuous
  obtain ⟨h⟩ := TopManifold.nonempty_homotopyEquiv_preimage_compl_boundary hD IsCoveringMap.id
  have := hD.pathConnectedSpace
  let y := S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  have : IsIsometricSMul S.Γ Hyperbolic.UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  obtain ⟨z, hz⟩ := hq.surjective (h y)
  have : Nonempty ↥(TopManifold.boundary 3 P.Cover)ᶜ := ⟨y⟩
  have ho : Canon.IsOrientableManifold 3 ↥(TopManifold.boundary 3 P.Cover)ᶜ :=
    hP.isOrientableManifold.of_isOpenEmbedding
      hD.isClosed_boundary.isOpen_compl.isOpenEmbedding_subtypeVal
  exact ⟨S, hvol, S.le_orientationPreserving_of_isOrientableManifold ho,
    ⟨MulEquiv.op.symm ((hq.fundamentalGroupEquiv (x := h y) ⟨z, hz⟩).symm.trans
      ((FundamentalGroup.mulEquivOfHomotopyEquiv h y).symm.trans
        (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv (x := y) ⟨_, rfl⟩)))⟩⟩

omit [LocallyPathConnectedSpace W] in
/-- **The reflections in the lifted discs act as reflections**, and all symmetries act
faithfully. -/
theorem injective_and_exists_refl_eq (hX : Canon.IsOrientableManifold 3 X)
    (hirr : Manifold3.IsIrreducible X)
    (hsh : ∀ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) →
        ∃ f, P.colour f = true ∧
          (connectedComponentIn (TopManifold.boundary 3 X) x ∩ P.face f).Nonempty)
    (hmiss : ∀ x ∈ TopManifold.boundary 3 X,
      Nonempty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) →
        ∀ f, Disjoint (connectedComponentIn (TopManifold.boundary 3 X) x) (P.face f))
    (hnt : ∃ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle))
    (hp : IsCoveringMap p) (hps : Surjective p) {Y : Type*} [TopologicalSpace Y]
    (S : CompleteStructure Y) (e : P.Even p ≃* S.Γ)
    {ρ : P.Symmetry p →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (hρ : ∀ h : P.Even p, ρ h = e h) :
    Injective ρ ∧ ∀ u, ∃ w : Wall, w.refl = ρ (gen (P.isInvariant_faceGraph p) u) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have := hM.t2Space
  have hG := P.isMedialGraph_faceGraph hp
  obtain ⟨x₀, hx₀, hx₀n⟩ := hnt
  constructor
  · obtain ⟨f, hf, -⟩ := hsh x₀ hx₀ hx₀n
    obtain ⟨a, c, v, v', -, -, -, -, hs, -⟩ :=
      ColourPattern.exists_two_isMedialSquare P hM hp hps ⟨f, hf⟩
    exact injective_of_isMedialSquare hG S e hρ hs
      (ColourPattern.eq_one_of_pow_eq_one_deckTransformations hX hirr ⟨x₀, hx₀⟩ hp hps)
  · intro u
    obtain ⟨v, huv⟩ := exists_adj_liftedFace P hM hp (fun g x hx => by
      by_contra hne
      have hxb := P.face_subset g hx
      rcases isEmpty_or_nonempty
        (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) with h | h
      · exact hne (hsh x hxb h)
      · exact disjoint_left.1 (hmiss x hxb h g) (mem_connectedComponentIn hxb) hx) u
    rcases hu : P.colour u.1.1 with _ | _
    · obtain ⟨c, v', hs⟩ := exists_isMedialSquare_of_adj P hM hp huv hu
      exact (exists_refl_eq_gen hG S e hρ hs).1
    · obtain ⟨c, v', hs⟩ := exists_isMedialSquare_of_adj P hM hp huv.symm
        (Bool.eq_false_of_not_eq_true fun h => huv.1 (hu.trans h.symm))
      exact (exists_refl_eq_gen hG S e hρ hs).2

end Canon.CirclePattern

end
