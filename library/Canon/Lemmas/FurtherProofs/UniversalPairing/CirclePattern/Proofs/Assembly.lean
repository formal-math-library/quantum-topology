/-
The circle pattern of a colour pattern on a geometrically atoroidal manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Automorphisms
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Lattice
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Walls

/-!
# The circle pattern of an atoroidal manifold

The lifted discs of a colour pattern on a compact orientable irreducible geometrically atoroidal
3-manifold, whose boundary is not only tori, have planes in hyperbolic space that the fundamental
group moves: all symmetries of the chambers act on hyperbolic space, the reflections in the lifted
discs as reflections in planes, and by rigidity these planes bound a chamber.

## Main results

* `UniversalPairing.exists_isReflectionRep`: the action.
* `UniversalPairing.nonempty_circlePattern`: the circle pattern.
-/

noncomputable section

open Set Function CoxeterExtension Manifold3
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal)

namespace UniversalPairing

variable {V W : Type} [TopologicalSpace V] [CompactSpace V] [ConnectedSpace V] [TopologicalSpace W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {P : ColourPattern V} {p : W → V}

section

variable (hV : Canon.IsOrientableManifold 3 V) (hirr : Manifold3.IsIrreducible V)
  (hg : IsGeomAtoroidal V)
  (hsh : ∀ x ∈ TopManifold.boundary 3 V,
    IsEmpty (connectedComponentIn (TopManifold.boundary 3 V) x ≃ₜ Circle × Circle) →
      ∃ f, P.colour f = true ∧
        (connectedComponentIn (TopManifold.boundary 3 V) x ∩ P.face f).Nonempty)
  (hmiss : ∀ x ∈ TopManifold.boundary 3 V,
    Nonempty (connectedComponentIn (TopManifold.boundary 3 V) x ≃ₜ Circle × Circle) →
      ∀ f, Disjoint (connectedComponentIn (TopManifold.boundary 3 V) x) (P.face f))
  (hnt : ∃ x ∈ TopManifold.boundary 3 V,
    IsEmpty (connectedComponentIn (TopManifold.boundary 3 V) x ≃ₜ Circle × Circle))
  (hp : IsCoveringMap p) (hps : Surjective p)
include hV hirr hg hsh hmiss hnt hp hps

/-- **The symmetries of the chambers act on hyperbolic space**, the reflections in the lifted discs
as reflections in planes, and all automorphisms of their group are induced by isometries. -/
theorem exists_isReflectionRep :
    ∃ ρ : P.Symmetry p →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      IsReflectionRep ρ ∧ (∀ α : P.Symmetry p ≃* P.Symmetry p, ∃ T, ∀ z,
        ρ (α z) = T * ρ z * T⁻¹) ∧
      ∀ g, ρ (incl (P.isInvariant_faceGraph p) g) ∈ Hyperbolic.orientationPreserving := by
  obtain ⟨S, hvol, ho, ⟨e⟩⟩ :=
    Canon.CirclePattern.exists_mulEquiv_even hV hirr hg hsh hmiss hnt hp hps
  obtain ⟨ρ, hρ⟩ := Canon.CirclePattern.exists_hom_extension S hvol.ne e
  obtain ⟨hinj, hrefl⟩ :=
    Canon.CirclePattern.injective_and_exists_refl_eq hV hirr hsh hmiss hnt hp hps S e hρ
  obtain ⟨x₀, hx₀, -⟩ := hnt
  refine ⟨ρ, isReflectionRep_of_colour (ColourPattern.LiftedFace.colour P)
    (P.colour_smul_liftedFace p) ColourPattern.colour_ne_of_adj
    (ColourPattern.eq_one_of_pow_eq_one_deckTransformations hV hirr ⟨x₀, hx₀⟩ hp hps) hinj
    (Canon.CirclePattern.finite_dist_le_of_finiteIndex S e hρ) hrefl,
    Canon.CirclePattern.exists_conj_of_mulAut S hvol.ne e hρ, fun g => ?_⟩
  have hg := ColourPattern.rootGroup_le_Even (P := P) ⟨g, rfl⟩
  rw [hρ ⟨_, hg⟩]
  exact ho (e _).2

/-- **The circle pattern** of the lifted discs.  The discs lie on the boundary components other
than tori, and there is such a component. -/
theorem nonempty_circlePattern :
    Nonempty (CirclePattern (Port.deckTransformations p) (P.faceGraph p)) := by
  obtain ⟨ρ, h, hα, ho⟩ := exists_isReflectionRep hV hirr hg hsh hmiss hnt hp hps
  exact h.nonempty_circlePattern hα ho

end

end UniversalPairing

end
