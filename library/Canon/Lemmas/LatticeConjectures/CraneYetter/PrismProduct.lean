/-
The state sum of the prism is the product of the stages of its vertices.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismStages
import Canon.Lemmas.LatticeConjectures.ProdMapSMul

/-!
# The product of the stages

The slab between the levels `0` and `n` is the whole prism, and every edge is at two vertices, so
the Crane–Yetter operator of the prism over a triangulation with `n` vertices and no simplex of
more than four vertices is the product of the stages of its vertices, in increasing order.

## Main results

* `LatticeConjectures.sum_vertexDegree`: the degrees add up to twice the number of edges.
* `LatticeConjectures.cylinderOperator_prism_eq_prod`: the product.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex TriangulationB

universe w v u

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The degrees of the vertices add up to twice the number of edges. -/
theorem sum_vertexDegree :
    ∑ v, vertexDegree T v = 2 * Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  classical
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  simp only [vertexDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.card_filter]
  rw [show (Finset.univ.filter fun v => e.1.1 = v ∨ e.1.2 = v) = {e.1.1, e.1.2} by
    ext v
    simp [eq_comm]]
  exact Finset.card_pair e.2.1.ne

/-- The slab between the levels `0` and `n` is the prism. -/
theorem prismSlab_zero_numVertices :
    prismSlab T 0 T.numVertices =
      T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.ext (Set.ext fun _ =>
    ⟨fun h => h.1, fun h => ⟨h, fun a _ => a.isLt, fun _ _ => Nat.zero_le _⟩⟩)

/-- A triangulation whose simplices have at most four vertices has no four-simplex. -/
theorem isEmpty_ordFourSimplex (hT : ∀ s ∈ T.faces, s.card ≤ 4) :
    IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := ⟨fun ξ => by
  obtain ⟨⟨a, b, c, d, e⟩, hab, hbc, hcd, hde, h⟩ := ξ
  have h5 : ({a, b, c, d, e} : Finset _).card = 5 := by
    simp [hab.ne, hbc.ne, hcd.ne, hde.ne, (hab.trans hbc).ne, (hbc.trans hcd).ne,
      (hcd.trans hde).ne, (hab.trans (hbc.trans hcd)).ne, (hbc.trans (hcd.trans hde)).ne,
      (hab.trans (hbc.trans (hcd.trans hde))).ne]
  simp only at h
  have := hT _ h
  omega⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} {S : I → C} {ι : I → I → I → I → Type*}
  {B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d)}

open Classical in
/-- **The prism operator is the product of the stages**: the Crane–Yetter state sum of the prism
over `T` is the product of the stages of the vertices of `T`, the first vertex on the left. -/
theorem cylinderOperator_prism_eq_prod [Finite I] [∀ a b c d, Finite (ι a b c d)]
    (hT : ∀ s ∈ T.faces, s.card ≤ 4) {o : T.Orientation 3} (ε : T.prism.Orientation o) :
    CraneYetter.cylinderOperator k θ S B T.prism ε =
      (List.ofFn (stageMatrix k θ S B ε)).prod := by
  have := isEmpty_ordFourSimplex hT
  rw [cylinderOperator_eq_relStateSum, prism_exponent, List.ofFn_eq_map]
  refine Eq.trans ?_ (prod_map_smul (fun v => (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
    (-(vertexDegree T v : ℤ))) (fun v => slabMatrix k θ S B ε (v : ℕ)) _).symm
  congr 1
  · rw [← List.ofFn_eq_map, List.prod_ofFn]
    simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      sum_vertexDegree]
    rw [neg_mul, zpow_neg, ← zpow_natCast]
    rfl
  · have hl : (List.finRange T.numVertices).map
        (fun v : Fin T.numVertices => slabMatrix k θ S B ε (v : ℕ)) =
        (List.range' 0 T.numVertices).map (slabMatrix k θ S B ε) := by
      rw [← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    rw [hl, ← relStateSum_prismSlab ε T.numVertices 0 T.numVertices (Nat.zero_add _)]
    exact relStateSum_congr prismSlab_zero_numVertices.symm (sectionEmb_numVertices T).symm
      (sectionEmb_zero T).symm _ _ _ _

end LatticeConjectures
