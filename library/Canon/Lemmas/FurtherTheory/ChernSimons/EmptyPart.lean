/-
The empty bordered field, and the two trivial parts of a surface.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Mathlib.Topology.Sets.Closeds

/-!
# The empty field and the trivial parts

A surface is its whole part, and the empty surface is its empty part.

## Main definitions

* `FurtherTheory.EmptyPart.field`: the product field over the empty surface.
* `FurtherTheory.EmptyPart.whole`, `FurtherTheory.EmptyPart.empty`: the diffeomorphisms onto the
  whole and onto the empty part of a surface.
-/

open Set TopologicalSpace ChernSimons ChernSimons.TrivialisedFields
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.EmptyPart

attribute [local instance] PrincipalBundle.rightMulAction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The product field over the empty surface. -/
@[reducible] def field [IsTopologicalGroup G] : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanSpace ℝ (Fin 2)
  IY := 𝓡 2
  carrier := (BordismB.ClosedOrientedManifold.empty 2).carrier
  finrank_eq := finrank_euclideanSpace_fin
  orientation := (BordismB.ClosedOrientedManifold.empty 2).orientation
  circles := BordismB.ClosedOrientedManifold.empty 1
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    by rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty],
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) H
  IQ := (𝓡 2).prod I
  bundle := product G (BordismB.ClosedOrientedManifold.empty 2).carrier
  isSmooth := isSmooth_product I G (𝓡 2)
  connection := form I (𝓡 2) fun _ => (1 : G)
  isConnection := isConnection_form I (𝓡 2) contMDiff_const
  boundarySection x := isEmptyElim x
  contMDiff_boundarySection x := isEmptyElim x
  proj_boundarySection x := isEmptyElim x

/-- The total space over the empty surface is empty. -/
theorem isEmpty_total [IsTopologicalGroup G] : IsEmpty (field I G).bundle.E :=
  ⟨fun q => isEmptyElim ((field I G).bundle.proj q)⟩

variable {I G} (W : BorderedField I G)

/-- A surface is its whole part. -/
def whole : W.carrier ≃ₘ⟮W.IY, W.IY⟯ (⊤ : Clopens W.carrier).toOpens :=
  Manifold.diffeomorphOpensTop W.IY W.carrier ∞

/-- An empty surface is the empty part of every surface. -/
def empty {W' : BorderedField I G} [IsEmpty W'.carrier] :
    W'.carrier ≃ₘ⟮W'.IY, W.IY⟯ (⊥ : Clopens W.carrier).toOpens where
  toFun x := isEmptyElim x
  invFun x := x.2.elim
  left_inv x := isEmptyElim x
  right_inv x := x.2.elim
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := x.2.elim

end FurtherTheory.EmptyPart
