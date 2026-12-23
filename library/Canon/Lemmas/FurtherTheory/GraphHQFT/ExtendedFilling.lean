/-
Extended fillings whose graphs are given by the inputs of their coupons.
-/
import Canon.DefectTQFT.HQFT.Surgery
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation
import Canon.Topology.EilenbergMacLane

/-!
# Extended fillings

The surgery theory with gluing anomaly is constructed from fillings whose coloured graphs have an
arc for every input of a coupon.  With these the conditions that make a theory the surgery theory
are about finite lists of group elements instead of tracks.

## Main definitions

* `DefectTQFT.ExtendedFilling`: fillings with a Lagrangian subspace and a weight.
* `DefectTQFT.linkSignature`: the signature of the surgery link of a presentation.
* `DefectTQFT.ExtendedFilling.presentedValue`: the surgery formula with anomaly.
* `ShortProofs.SurgeryHQFT.IsSurgeryExtendedHQFT`: the conditions on a theory, for these fillings.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.SurgeryHQFT
open AlgebraicTopology
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

namespace WeightedXCobordism

/-- A weighted X-cobordism with its map to the target forgotten. -/
def forgetTarget (W : WeightedXCobordism X x) :
    WeightedXCobordism PUnit.{1} PUnit.unit where
  toXCobordism := W.toXCobordism.map (ContinuousMap.const X PUnit.unit) rfl
  lagrangian₀ := W.lagrangian₀
  isLagrangian₀ := W.isLagrangian₀
  lagrangian₁ := W.lagrangian₁
  isLagrangian₁ := W.isLagrangian₁
  weight := W.weight

end WeightedXCobordism

/-- An **extended filling**: an extended manifold with a coloured `G`-graph, as a morphism from
the empty surface to an extended X-surface without marked points.  It is a filling together with a
Lagrangian subspace for its boundary and an integer, its weight.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: turaev-virelizier-3-dimensional-homotopy p.25
Convention: only fillings, out of the empty surface into surfaces without marked points; graphs, colourings and smooth manifolds as for `SurgeryHQFT.Filling`; Lagrangian subspaces in first cohomology as for `ExtendedXSurface`; the extension data of CMRSS p.12 on Turaev–Virelizier `G`-cobordisms. -/
structure ExtendedFilling (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The manifold with its coloured graph. -/
  toFilling : Filling S φ
  /-- The Lagrangian subspace of the boundary. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ toFilling.surface.M ℝ 1)
  /-- It is Lagrangian. -/
  isLagrangian : (toClosedSurface toFilling.surface).IsLagrangianB lagrangian
  /-- The weight. -/
  weight : ℤ

namespace ExtendedFilling

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The extended X-surface that an extended filling fills. -/
def surface (P : ExtendedFilling S φ) : ExtendedXSurface X x :=
  ⟨P.toFilling.surface, P.lagrangian, P.isLagrangian⟩

/-- The weighted manifold under an extended filling: graph and map are forgotten. -/
def bare (P : ExtendedFilling S φ) : WeightedXCobordism PUnit.{1} PUnit.unit where
  toXCobordism := P.toFilling.bare
  lagrangian₀ := ⊥
  isLagrangian₀ :=
    have : IsEmpty (toClosedSurface P.toFilling.bare.xBase₀).carrier := P.toFilling.isEmpty₀
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  lagrangian₁ := P.lagrangian
  isLagrangian₁ := P.isLagrangian
  weight := P.weight

/-- An isomorphism from the surface of an extended filling onto the incoming base of a weighted
X-cobordism, seen without the maps to the target. -/
def attachIso (P : ExtendedFilling S φ) (W : WeightedXCobordism X x)
    (f : P.surface.Iso W.base₀) : P.bare.base₁.Iso W.forgetTarget.base₀ :=
  ⟨P.toFilling.attachIso W.toXCobordism f.toXHomeomorph, f.map_lagrangian⟩

end ExtendedFilling

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The signature `σ(L)` of the linking matrix of the surgery link of a presentation, with the
linking numbers of the blackboard framed closure of its word. -/
def linkSignature {P : Filling S φ} (Q : SurgeryPresentation P) : ℤ :=
  ((Matrix.of fun a b => ReshetikhinTuraev.linkingMatrix Q.word
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot a))
      (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot b))).map
    (Int.cast : ℤ → ℝ)).signature

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The surgery formula with gluing anomaly for a presentation of an extended filling:
`δ ^ (n - σ(L)) D ^ (-m - 1) ∑_λ (∏ dim λ(c)) F(L_λ ∪ Ω)`, where `n` is the weight, `m` the number
of components of the link `L` and `δ = D / Δ₋`. -/
def ExtendedFilling.presentedValue (P : ExtendedFilling S φ)
    (Q : SurgeryPresentation P.toFilling) (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) : k :=
  (D / neutralGaussSum S (R 1) (hR 1) false) ^ (P.weight - linkSignature Q) * Q.value D N R hR

end DefectTQFT

namespace ShortProofs.SurgeryHQFT

open DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The theory `E` has a vector for every extended filling such that these vectors span its spaces,
follow weighted cobordisms and disjoint unions, and are given by the surgery formula on closed
connected fillings. -/
def IsSurgeryExtendedHQFT (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (E : ExtendedHQFT X x k) : Prop :=
  IsEilenbergMacLaneOneB G X ∧ S.IsGModular ∧ IsNeutralRank S D ∧
  ∃ v : ∀ P : ExtendedFilling S φ, E.space P.surface,
    (∀ M : ExtendedXSurface X x, Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤) ∧
    (∀ (P : ExtendedFilling S φ) (W : WeightedXCobordism X x) (Q : ExtendedFilling S φ)
      (f : P.surface.Iso W.base₀)
      (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (P.attachIso W f).toXHomeomorph)
      (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) →
      Function.Bijective F.index →
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) →
      WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g →
      v Q = E.act e (E.τ W (E.act f (v P)))) ∧
    (∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P') ∧
    ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        E.unitIso P.surface h (v P) = P.presentedValue Q D N R fun a => (hR a).mem

end ShortProofs.SurgeryHQFT

end
