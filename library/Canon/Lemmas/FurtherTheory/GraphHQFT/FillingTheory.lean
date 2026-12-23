/-
The surgery HQFT by its vectors on fillings.
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation
import Canon.Topology.EilenbergMacLane

/-!
# The surgery HQFT by its vectors on fillings

The proofs on the surgery HQFT are about fillings whose graphs have an arc for every input of a
coupon and whose colourings are given by finitely many tracks.  The conditions on the vectors of a
theory, for these fillings, are stated here; `DefectTQFT.IsSurgeryHQFT` has them for all coloured
`G`-graphs that fill a surface.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT`: the conditions on a theory, for fillings.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The theory `H` with target a `K(G, 1)` is the **surgery HQFT** `τ_B` of the `G`-modular
category `S`, anomaly free with canonical rank `D`: there is a vector `v P` in the space of the
surface of every filling `P` with a coloured graph such that

* these vectors, carried along X-homeomorphisms, span the space of every X-surface;
* gluing a cobordism without graph to a filling applies the map of the cobordism to its vector;
* the vector of a disjoint union of fillings is the tensor product;
* a closed connected filling has a surgery presentation, and its vector is the scalar that the
  surgery formula gives for every presentation and all representatives of the simple objects.

Two such theories are isomorphic (`FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT`),
and each is the surgery HQFT in the sense of `DefectTQFT.IsSurgeryHQFT`
(`FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings`).

See more: turaev-virelizier-3-dimensional-homotopy p.26
See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: of the non-degenerate surgery graph HQFT only the vectors of fillings of surfaces without marked points are asked for; on closed manifolds the formula is asked for connected ones, the others by the tensor product; that every closed graph has a presentation is asked. -/
def IsSurgeryHQFT (S : BraidedGCrossed k G C) (D : k) (φ : FundamentalGroup.Concat X x ≃* G)
    (H : HQFT.{0} X x 2 k) : Prop :=
  IsEilenbergMacLaneOneB G X ∧ S.IsGModular ∧ IsNeutralRank S D ∧
  (∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
    neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) ∧
  ∃ v : ∀ P : Filling S φ, H.space P.surface,
    (∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤) ∧
    (∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) → v Q = H.act e (H.τ W (H.act f (v P)))) ∧
    (∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      H.tensorIso D₁ (v Q) = v P ⊗ₜ v P') ∧
    ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem

end FieldTheoryResults.SurgeryHQFT

section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The conditions on a theory for fillings, in the lemmas on their vectors. -/
abbrev FieldTheoryResults.HQFTUnique.IsSurgeryHQFT (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{0} X x 2 k) : Prop :=
  FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S D φ H

/-- The conditions on a theory for fillings, in the comparison with the state sum theory. -/
abbrev FurtherProofs.HQFTComparison.IsSurgeryHQFT (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{0} X x 2 k) : Prop :=
  FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S D φ H

/-- The conditions on a theory for fillings, in the construction of the theory with anomaly. -/
abbrev ShortProofs.SurgeryHQFT.IsSurgeryHQFT (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{0} X x 2 k) : Prop :=
  FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S D φ H

end

end
