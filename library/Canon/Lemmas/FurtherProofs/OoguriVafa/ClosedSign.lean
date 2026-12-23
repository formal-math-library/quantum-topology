/-
The sign of the closed components of a curve.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.FurtherProofs.OoguriVafa.TotalCount

/-!
# The sign of the closed components of a curve

In the skein-valued count of all curves a closed component of genus `g` has the sign
`(-1) ^ (g - 1)`, and the signs of the components are multiplied.

## Main results

* `FurtherProofs.OoguriVafa.closedSign_eq_finprod`: the sign as a product over all components.
* `FurtherProofs.OoguriVafa.closedSign_of_mem_reduced`: curves without closed components.
* `FurtherProofs.OoguriVafa.closedSign_of_boundary_eq_empty`: closed curves.
* `FurtherProofs.OoguriVafa.closedSign_congr`: diffeomorphic domains.
-/

open AlgebraicTopology Set SkeinCount
open scoped Manifold ContDiff

namespace FurtherProofs.OoguriVafa

variable {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}

/-- The sign of the closed components is the product over all components. -/
theorem closedSign_eq_finprod (u : BareMap L) : IsTotalCount.closedSign u =
    ∏ᶠ K : ConnectedComponents u.carrier, BareCurves.closedSign (Quotient.out K) := by
  classical
  refine finprod_congr fun K => ?_
  have hK : ConnectedComponents.mk ⁻¹' {K} = connectedComponent (Quotient.out K) := by
    rw [← connectedComponents_preimage_singleton]
    exact congrArg (fun K => ConnectedComponents.mk ⁻¹' {K}) (Quotient.out_eq K).symm
  rw [finprod_eq_if, hK, BareCurves.closedSign]
  simp only [← not_disjoint_iff_nonempty_inter, ite_not]

/-- Curves without closed components have the sign `1`. -/
theorem closedSign_of_mem_reduced (hu : u ∈ BareMap.reduced L) : IsTotalCount.closedSign u = 1 :=
  (closedSign_eq_finprod u).trans (finprod_eq_one_of_forall_eq_one fun _ => if_pos (hu _))

/-- A closed curve, connected or not, has the sign `(-1) ^ (χ / 2)`: each component of genus `g` has
`χ = 2 - 2 * g`. -/
theorem closedSign_of_boundary_eq_empty (hu : (𝓡∂ 2).boundary u.carrier = ∅) :
    IsTotalCount.closedSign u = (-1) ^ (eulerCharacteristic u.carrier / 2) := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents u.carrier)
  have : IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary u.carrier)) :=
    ⟨fun k => (ConnectedComponents.surjective_coe k).elim fun p _ => hu.le p.2⟩
  choose g hg using OpenClosedTFT.exists_genus_component
    (BorderedRiemannSurface.orientation u.carrier)
  have hg' (K : ConnectedComponents u.carrier) :
      eulerCharacteristic (ConnectedComponents.mk ⁻¹' {K}) = 2 * (1 - g K : ℤ) := by
    rw [hg, Nat.card_of_isEmpty]
    push_cast
    ring
  have hfin (K : ConnectedComponents u.carrier) :
      ∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {K}) N := by
    let U : TopologicalSpace.Opens u.carrier :=
      ⟨_, (isOpen_discrete {K}).preimage ConnectedComponents.continuous_coe⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1
      (((isClosed_discrete {K}).preimage ConnectedComponents.continuous_coe).isCompact)
    exact exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) U
  choose N hN using hfin
  rw [eulerCharacteristic_eq_sum_components (N := ∑ K, N K) fun K =>
    (hN K).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)),
    IsTotalCount.closedSign, finprod_eq_prod_of_fintype]
  simp only [hg', ← Finset.mul_sum, hu, disjoint_empty, finprod_true,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  exact (map_prod (zpowersHom ℤˣ (-1)) (fun K => .ofAdd (1 - g K : ℤ)) Finset.univ).symm

/-- Bare maps of diffeomorphic surfaces have the same sign. -/
theorem closedSign_congr (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) :
    IsTotalCount.closedSign u = IsTotalCount.closedSign v := by
  have he := e.toHomeomorph.isQuotientMap.isCoinducing
  have hc : he.continuous.connectedComponentsMap.Bijective :=
    he.connectedComponentsMap_bijective fun p => by
      rw [← e.toHomeomorph.image_symm, image_singleton]
      exact isConnected_singleton
  refine finprod_eq_of_bijective _ hc fun K => ?_
  have hK : ConnectedComponents.mk ⁻¹' {K} =
      e.toHomeomorph ⁻¹' (ConnectedComponents.mk ⁻¹' {he.continuous.connectedComponentsMap K}) := by
    ext p
    exact (hc.injective.eq_iff (a := ConnectedComponents.mk p)).symm
  have hb : (𝓡∂ 2).boundary u.carrier = e.toHomeomorph ⁻¹' (𝓡∂ 2).boundary v.carrier :=
    (e.preimage_boundary (by simp)).symm
  rw [eulerCharacteristic_congr (e.toHomeomorph.sets hK), hb, hK,
    disjoint_preimage_iff e.toHomeomorph.surjective]

/-- Isomorphic bare maps have the same sign. -/
theorem closedSign_eq_of_isIsomorphic (h : u.IsIsomorphic v) :
    IsTotalCount.closedSign u = IsTotalCount.closedSign v :=
  closedSign_congr h.choose

end FurtherProofs.OoguriVafa
