/-
The groups of the edges of the tree of a union are those of the components of its surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceGroups

/-!
# The groups of the edges of a union

Let a closed three-manifold be the union of `A` and of the reverse of `B` along an incompressible
surface `S`.  The elements of its fundamental group that fix both ends of an edge of the tree of `S`
are the group of a component of `S`.  So this is the group of a torus, or its commutative subgroups
are cyclic.

## Main results

* `UniversalPairing.exists_range_eq_inf_stabilizer`: the groups of the edges.
* `UniversalPairing.isTorusGroup_or_of_adj`: they are torus groups, or their commutative subgroups
  are cyclic.
-/

open BordismB Function MulAction Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold

open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  [ConnectedSpace X.carrier] (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {x₀ : X.carrier}
  {v w : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
  (hvw : (seamGraph (range i) (range j) x₀).Adj v w)
include h hSA hSB hvw

/-- **The group of an edge** is the group of a component of the surface. -/
theorem exists_range_eq_inf_stabilizer :
    ∃ (s : S.carrier) (f : FundamentalGroup S.carrier s →* FundamentalGroup X.carrier x₀),
      Injective f ∧ f.range = stabilizer (FundamentalGroup X.carrier x₀) v ⊓
        stabilizer (FundamentalGroup X.carrier x₀) w := by
  wlog hv : ∃ P, v = .inl P generalizing v w
  · rcases v with P | Q
    · exact (hv ⟨P, rfl⟩).elim
    rcases w with P | Q'
    · rw [inf_comm]
      exact this hvw.symm ⟨P, rfl⟩
    · exact (not_seamGraph_adj_inr_inr hvw).elim
  obtain ⟨P, rfl⟩ := hv
  obtain ⟨x, ⟨p, rfl⟩, hL, r, rfl, rfl⟩ := seamGraph_adj_inl.1 hvw
  obtain ⟨s, rfl⟩ := (unionLeft_mem_range h).1 hL
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  have V := isVertexModel_left h hSA hSB (p := boundaryInclusion A s) γ
  let κ : Path (boundaryInclusion A s) (boundaryInclusion A s) := .refl _
  let e := Piece.of (mem_range_self (f := boundaryInclusion A) s) (qmk κ)
  have he : Sum.inr (Piece.of hL (qmk γ)) = edgeLeft h γ e :=
    congrArg Sum.inr (Piece.of_trans hL hL (qmk γ) (κ.map (unionLeft h).continuous)
      fun _ => hL).symm
  refine ⟨s, (peripheral (unionLeft h) γ).comp (peripheral (boundaryInclusion A) κ),
    V.injective.comp ((peripheral_injective_iff _ κ).2 (hSA s)), ?_⟩
  rw [he, MonoidHom.range_comp]
  have h1 := V.map_inf_stabilizer e e
  rw [inf_idem, inf_assoc, inf_idem] at h1
  rw [← h1]
  exact congrArg _ (stabilizer_of_range A.isBoundary_boundaryMap.2.1 s κ).symm

/-- **The group of an edge** is that of a torus, or its commutative subgroups are cyclic. -/
theorem isTorusGroup_or_of_adj :
    IsTorusGroup (stabilizer (FundamentalGroup X.carrier x₀) v ⊓ stabilizer _ w) ∨
      ∀ H ≤ stabilizer (FundamentalGroup X.carrier x₀) v ⊓ stabilizer _ w,
        (∀ x ∈ H, ∀ y ∈ H, Commute x y) → IsCyclic H := by
  obtain ⟨s, f, hf, hr⟩ := exists_range_eq_inf_stabilizer h hSA hSB hvw
  rw [← hr]
  exact isTorusGroup_range_or hf

end UniversalPairing
