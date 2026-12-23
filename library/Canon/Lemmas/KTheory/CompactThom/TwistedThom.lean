/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.Lemmas.KTheory.CompactThom.ThomIsomorphism
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.FurtherProofs.PushForward.ThomImage

/-!
# The Thom isomorphism in twisted `K`-theory

Exterior multiplication by the Thom class of spinors of a representation `V` is an isomorphism of
the twisted `K`-group of a space `Y` with that of `Y × V`, for every compact group, every twisting
and every Hausdorff space.

## Main results

* `KTheory.CompactOperatorBundle.isThomImage_thomHom`: values are products with the Thom class.
* `KTheory.CompactOperatorBundle.thomHom_bijective`: the Thom isomorphism.
* `KTheory.CompactOperatorBundle.thomEquiv`: the Thom homomorphism as an isomorphism of groups.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G V X Y H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X) (S : SpinorModule G V q)

omit [T2Space Y] in
/-- The value of the Thom homomorphism is the exterior product with the Thom class. -/
theorem isThomImage_thomHom (x : (τ.pullback f).twistedK) :
    τ.IsThomImage f S x.1 (τ.thomHom f S x).1 :=
  (τ.scalarPairing (V := V) f).isProduct_exteriorProduct IsHomeomorph.id x S.compactThomClass

/-- **The Thom isomorphism in twisted `K`-theory**, for every compact group and every twisting. -/
theorem thomHom_bijective : Function.Bijective (τ.thomHom f S) := by
  have hS := S.isClosedEmbedding_clifford
  have := hS.isEmbedding.t2Space
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  refine (Function.bijective_iff_existsUnique _).2 fun z => ?_
  obtain ⟨x, hx, hu⟩ := τ.existsUnique_isThomImage f S (S.thomHom_bijective_of_compact _) z
  refine ⟨x, Subtype.ext ?_, fun y hy => hu y (hy ▸ τ.isThomImage_thomHom f S y)⟩
  exact (τ.isThomImage_thomHom f S x).unique hx

/-- The Thom homomorphism as an isomorphism of groups. -/
def thomEquiv : (τ.pullback f).twistedK ≃+ (τ.pullback (compFst (V := V) f)).twistedK :=
  AddEquiv.ofBijective (τ.thomHom f S) (τ.thomHom_bijective f S)

/-- The isomorphism is the Thom homomorphism. -/
@[simp]
theorem thomEquiv_apply (x : (τ.pullback f).twistedK) : τ.thomEquiv f S x = τ.thomHom f S x :=
  rfl

end KTheory.CompactOperatorBundle

end
