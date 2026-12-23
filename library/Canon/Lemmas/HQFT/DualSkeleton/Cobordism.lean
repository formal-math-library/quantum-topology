/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.HQFT.DualSkeleton.Bases
import Canon.Lemmas.HQFT.DualSkeleton.Sum
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The state sum of a triangulated cobordism is the state sum on its dual skeleton

The matrix that a spherical fusion category, with or without a grading, gives a triangulated
cobordism through the `6j`-symbols of Barrett and Westbury is the sum over the colourings of the
dual skeleton in which the graphs round its vertices are contracted along the rims.

## Main results

* `DefectTQFT.CobordismTriangulation.labelledStateSum_eq_skeletonSum`: the two sums agree.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB HQFT HQFT.DualSkeleton
open PreAbstractSimplicialComplex ColouredRegions.ContractionVectors
open FurtherTheory (IsGradedColours)

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT.CobordismTriangulation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {G : Type w'} [Group G]

/-- **The state sum of a triangulated cobordism is the state sum on its dual skeleton.**

The skeleton has a ball round every vertex, a region for every edge, a rim for every triangle and a
vertex in every tetrahedron `σ`, and meets the two bases of `W` in the graphs dual to `T₀` and `T₁`.
A colouring `c` gives a region a simple object of the degree of the loop that crosses it positively,
and a rim a vector of the standard basis of its multiplicity module; on the bases it is `c₀` and
`c₁`.  The graph on the sphere round the vertex in `σ`, at the vectors of its four rims that `c`
selects, has the number `linkGraphValue m σ (π σ)`.  The two ends of a rim have dual bases, so
the sum over `c` contracts the graphs along the rims inside `W`.  The balls and the regions that
meet the outgoing base have no weight, as in the normalisation of the source for cobordisms.

As in `HQFT.isGradedStateSum_iff_skeletonSum`, the spheres are oriented inwards and `π σ` is a
positive numbering of the vertices of `σ`: this is the sum of Turaev and Virelizier for the opposite
orientation of `W`. -/
theorem labelledStateSum_eq_skeletonSum {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁)
    (φ : FundamentalGroup.Concat X x →* G) (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    {J : Type*} (S : J → {Y : C // IsSimpleObject k Y}) (I : G → Finset J)
    (hI : IsGradedColours k S I) {π : F.T.complex.OrdTetrahedron → Equiv.Perm (Fin 4)}
    (hπ : ∀ σ, σ.toFun ∘ π σ ∈ F.T.signedOrderings F.sign) (c₁ c₀) :
    F.labelledStateSum φ δ S I c₁ c₀ =
      (colourDim k S (I 1))⁻¹ ^ (F.T.numVertices - T₁.numVertices) *
        ∑ᶠ (c : Colouring k S F.T.complex.1 fun e => I (edgeLabel φ F.T W.charMap δ e)⁻¹)
          (_ : Restricts F.ι₀ c c₀ ∧ Restricts F.ι₁ c c₁)
          (m : F.T.complex.OrdTriangle → Fin (standard (colouredRegions
            (fun e => (S (c.1 e) : C)) fun _ => false) F.T.complex.1 hI.1.2.1).card)
          (_ : ∀ t, (m t : ℕ) = c.2 t),
          (∏ᶠ (e) (_ : e ∉ Set.range F.isSubtriangulation₁.edge), scalarDim k (S (c.1 e) : C)) *
            ∏ᶠ σ, (standard (colouredRegions (fun e => (S (c.1 e) : C)) fun _ => false)
              F.T.complex.1 hI.1.2.1).linkGraphValue m σ (π σ) := by
  classical
  have hZ : ∀ (ℓ : F.T.complex.OrdEdge → J) e, (S (ℓ e) : C) = edgeObj
      (colouredRegions (fun e => (S (ℓ e) : C)) fun _ => false) e := fun ℓ e => by
    rw [edgeObj, ColouredRegions.obj, cross_colouredRegions]
    rfl
  have hsign : ∀ σ : F.T.complex.OrdTetrahedron,
      σ.toFun ∈ (F.T.signedOrderings fun t => -F.sign t) ↔ Equiv.Perm.sign (π σ) = -1 := by
    intro σ
    obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun σ
    have hv : σ.toFun = s.vertex := Finset.orderEmbOfFin_unique s.2.2 (fun i => by simp [hs])
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1])
    have h := (TriangulationB.vertex_comp_mem_signedOrderings_iff F.sign s (π σ)).1 (hv ▸ hπ σ)
    rw [TriangulationB.toFun_mem_signedOrderings_iff _ σ s hs, h, neg_eq_iff_eq_neg]
  rw [labelledStateSum, if_pos hI, Fintype.card_fin, Fintype.card_fin, finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [finsum_eq_if]
  refine if_congr Iff.rfl ?_ rfl
  obtain ⟨m, hm⟩ := exists_index_standard hI.1.2.1 (hZ fun e => (c.1 e).1) c.2
  rw [finsum_eq_single _ m fun m' hm' => ?_, finsum_eq_if, if_pos hm, mul_comm]
  · refine congrArg₂ _ (finprod_congr fun e => ?_) (finprod_congr fun σ =>
      tetrahedronWeight_eq_linkGraphValue hI.1.2.1 (hZ fun e => (c.1 e).1) c.2 hm (hsign σ))
    have he : e ∉ Set.range F.isSubtriangulation₁.edge ↔
        ¬ ∃ e₁ : T₁.complex.OrdEdge, e.1 = (F.ι₁ e₁.1.1, F.ι₁ e₁.1.2) :=
      not_congr (exists_congr fun e₁ => ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩)
    rw [finprod_eq_if, if_congr he rfl rfl, ite_not, StateSum.sphericalTrace_id]
  · rw [finsum_eq_if, if_neg fun h => hm' (funext fun t => Fin.ext ((h t).trans (hm t).symm))]

end DefectTQFT.CobordismTriangulation

end
