/-
The groups of irreducible three-manifolds with boundary are residually finite.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.CompleteInterior
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.AtoroidalPiece
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.CutPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.Rigidity
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Families
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Residual finiteness for irreducible manifolds with boundary

An irreducible manifold with incompressible toral boundary is cut along tori into pieces which are
Seifert fibred or hyperbolic, and its group is residually finite.  An irreducible manifold with
another boundary component is a retract of its colour cover, which is of this kind.  So the closed
case of geometrisation is not needed.

## Main results

* `UniversalPairing.residuallyFinite_of_isToralPiece`: toral boundary.
* `UniversalPairing.residuallyFinite_of_isIrreducible`: any non-empty boundary.
* `UniversalPairing.residuallyFinite_of_isIrreducible_carrier`: manifolds bounded by a surface.
-/

open Function Set
open NormalSurfaces.TorusUniqueness (IsToralPiece)

open scoped Manifold ContDiff

namespace UniversalPairing

/-- The group of an irreducible manifold with incompressible toral boundary is residually
finite. -/
theorem residuallyFinite_of_isToralPiece {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (x₀ : X) : Group.ResiduallyFinite (FundamentalGroup X x₀) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hor := TorusTheorem.manifold3_isOrientableManifold hX
  have hm : TopManifold.IsTopologicalManifold 3 X := .ofOther hX.isIrreducible.1
  have := hm.pathConnectedSpace
  have := hm.t2Space
  have := hm.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hm
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ X := hsm
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hirr := (Manifold3.isIrreducible_iff_other hm).2 hX.isIrreducible
  have hb := hm.boundary_eq_other
  have htor : Manifold3.HasToroidalBoundary X :=
    Manifold3.hasToroidalBoundary_of_forall_component hm fun y hy => by
      rw [hb] at hy ⊢
      exact hX.nonempty_torus y hy
  have hpiece := fun (Y : Type) [TopologicalSpace Y] (hY : IsToralPiece Y)
      (hk : Nonempty (Manifold3.SeifertFibration Y) ∨ Manifold3.IsAtoroidal Y) =>
    Manifold3.exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal (fun M =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
      hY hk
  obtain ⟨𝒯, h⟩ := Manifold3.GromovThurston.exists_isTorusDecomposition_of_boundary_nonempty
    hor.isOrientable hirr htor (hb ▸ hX.boundary_nonempty)
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨-, -, -, N, hN, hNk⟩ := h
    have hall : N = univ := by
      obtain ⟨c, -, -, -, rfl⟩ := hN
      rw [compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro ⟨⟨z, hz⟩, t⟩
      simp at hz
    subst hall
    have hcomp : connectedComponentIn (univ : Set X) x₀ = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn (univ : Set X) x₀) ≃ₜ X :=
      (Homeomorph.setCongr hcomp).trans (Homeomorph.Set.univ _)
    obtain ⟨x, hx⟩ := hpiece _ (TorusTheorem.isToralPiece_of_homeomorph hX e.symm) (hNk x₀ trivial)
    have := hx.residuallyFinite
    exact Group.residuallyFinite_of_mulEquiv
      ((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e x) x₀)))
  · refine Manifold3.residuallyFinite_of_isTorusDecomposition hor.isOrientable hirr (fun y hy => ?_)
      h hne (fun Y _ _ _ hY hk => hpiece Y hY hk) x₀
    have hb' : (𝓡∂ 3).boundary X = Canon.manifoldBoundary 3 X :=
      Canon.manifoldBoundary_eq_boundary.symm
    rw [hb'] at hy ⊢
    exact hX.nonempty_torus y hy

/-- **The group of an irreducible manifold with boundary is residually finite.** -/
theorem residuallyFinite_of_isIrreducible {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : Canon.IsOrientableManifold 3 X) (hirr : Manifold3.IsIrreducible X)
    (hb : (TopManifold.boundary 3 X).Nonempty) (x₀ : X) :
    Group.ResiduallyFinite (FundamentalGroup X x₀) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ X := hsm
  by_cases htor : ∀ x ∈ TopManifold.boundary 3 X,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 X) x) ≃ₜ Circle × Circle)
  · -- only tori
    have hirr' : Canon.IsIrreducible X := hirr.toOther (.ofOther hX.1)
    rw [TopManifold.boundary_eq_other_of_other hX.1] at hb htor
    rcases NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus hirr' htor
      with hinj | ⟨⟨e⟩⟩
    · exact residuallyFinite_of_isToralPiece
        ⟨inferInstance, inferInstance, hX, hirr', hb, htor, hinj⟩ x₀
    · exact Manifold3.residuallyFinite_of_homeomorph_solidTorus e x₀
  -- the colour cover
  push Not at htor
  obtain ⟨y, hy, hyt⟩ := htor
  obtain ⟨P, hsh, -⟩ := Manifold3.exists_colourPattern X hM
  obtain ⟨f, hf, -⟩ := hsh y hy hyt
  obtain ⟨W, _, p, hp, hps, _, _, -⟩ := Manifold3.ColourPattern.exists_simplyConnected_cover hM
  have hP : IsToralPiece P.Cover := Manifold3.ColourPattern.isToralPiece_cover hX hirr hp hps hf
    fun x hx hd => by
      by_contra hne
      obtain ⟨g, -, z, hz, hzg⟩ := hsh x hx (not_nonempty_iff.1 hne)
      exact disjoint_left.1 (hd g) hz hzg
  have := residuallyFinite_of_isToralPiece hP (P.copy (fun _ => false) x₀)
  exact Group.residuallyFinite_of_mulEquiv
    (MonoidHom.ofInjective (P.injective_map_copy (fun _ => false) x₀)).symm

/-- The same for an irreducible manifold bounded by a surface. -/
theorem residuallyFinite_of_isIrreducible_carrier {S : BordismB.ClosedOrientedManifold 2}
    [Nonempty S.carrier] {A : BordismB.SigmaManifold S} [ConnectedSpace A.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) (a : A.carrier) :
    Group.ResiduallyFinite (FundamentalGroup A.carrier a) := by
  refine residuallyFinite_of_isIrreducible isOrientableManifold_carrier hA ?_ a
  rw [TopManifold.boundary_eq_other_of_other isOrientableManifold_carrier.1, ← range_boundaryMap A]
  exact range_nonempty _

end UniversalPairing
