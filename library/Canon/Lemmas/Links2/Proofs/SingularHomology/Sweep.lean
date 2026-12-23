/-
Degrees swept along edges: the notion of the proofs and the official intersection number.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainDegree
import Canon.Lemmas.Links2.Proofs.SingularHomology.Prism
import Canon.Lemmas.Links2.SingularHomology.DifferenceChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sweep
import Canon.Published2.SingularHomology.IntersectionNumber

/-!
# Degrees swept along edges

The proofs measure how a chain of triangles in space is swept along an edge by the degree of the
difference map on the prism over the chain.  With the opposite sign this is the official
intersection number of the chain and the edge.

## Main results

* `Published2.Links.EuclideanDegree.sweepEdge_eq`: for one edge, without conditions.
* `Published2.Links.EuclideanDegree.sweepDegree_eq`: for a chain of edges each of which avoids the
  boundary of the chain of triangles and has its ends off the chain.
-/

open CategoryTheory Opposite Simplicial Finset
open Canon.FieldDegree Published2.SingularHomology Published2.Links.SingularHomology

noncomputable section

namespace Published2.Links.EuclideanDegree

/-- The Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

open ChainFactorization.EilenbergZilber in
/-- The shuffles of a triangle and an edge are the simplices of the prism over the triangle. -/
private theorem crossProduct_triangle_edge :
    Shuffle.crossProduct (id : Fin (2 + 1) → _) (id : Fin (1 + 1) → _) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (fun t : Fin (2 + 1 + 1) =>
        (Prism.vertices (n := 2) (fun k => ((0 : Fin 2), k)) (fun k => (1, k)) i t).swap) 1 := by
  rw [Shuffle.crossProduct_eq_sum,
    show (range (2 + 1)).powersetCard 2 = {{1, 2}, {0, 2}, {0, 1}} by decide,
    sum_insert (by decide), sum_pair (by decide), Fin.sum_univ_three,
    show EZ.sgn 2 {0, 1} = 1 from rfl, show EZ.sgn 2 {0, 2} = -1 from rfl,
    show EZ.sgn 2 {1, 2} = 1 from rfl, ← add_assoc]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 3 <;> funext t <;> fin_cases t <;> rfl

variable (S : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 2)

/-- The difference map `(x, y) ↦ x - y`. -/
private abbrev diff : C(Space × Space, Space) := ContinuousMap.fst - ContinuousMap.snd

/-- The image of the cross product under the difference map, additively in both chains. -/
private def difference : Canon.singularChains Space 2 →+ Canon.singularChains Space 1 →+
    OverChains Space ℤ 3 :=
  .mk' (fun S => .mk' (fun η =>
      push ℤ diff 3 (crossTo ℤ Space Space rfl (intEquiv _ 2 S) (intEquiv _ 1 η)))
    fun a b => (congrArg (push ℤ diff 3) ((congrArg _ (map_add (intEquiv _ 1) a b)).trans
      (map_add (crossTo ℤ Space Space rfl (intEquiv _ 2 S)) _ _))).trans
        (map_add (push ℤ diff 3) _ _))
    fun a b => AddMonoidHom.ext fun _ => (congrArg (push ℤ diff 3) (LinearMap.congr_fun
      ((congrArg (crossTo ℤ Space Space rfl) (map_add (intEquiv _ 2) a b)).trans
        (map_add (crossTo ℤ Space Space rfl) _ _)) _)).trans (map_add (push ℤ diff 3) _ _)

/-- The chain that sweeps is the difference of the chain and the edge. -/
private theorem difference_toChain (e : Canon.SingularSimplex Space 1) :
    difference S e.toChain = intEquiv _ 3 (Canon.pushChain (sweepMap e) 3
      (Canon.prismChain _ 1 2 S)) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext (f := difference.flip e.toChain)
    (g := (intEquiv _ 3).toAddMonoidHom.comp
      ((Canon.pushChain (sweepMap e) 3).comp (Canon.prismChain _ 1 2))) fun σ => ?_) S
  change push ℤ diff 3 (crossTo ℤ Space Space rfl (intEquiv _ 2 σ.toChain)
      (intEquiv _ 1 e.toChain)) =
    intEquiv _ 3 (Canon.pushChain (sweepMap e) 3 (Canon.prismChain _ 1 2 σ.toChain))
  rw [Canon.prismChain_toChain, intEquiv_toChain, intEquiv_toChain]
  simp only [Canon.FiniteGauge.prismSum, map_sum, map_zsmul, Canon.pushChain_toChain,
    intEquiv_toChain]
  refine (congrArg (push ℤ diff 3) (crossTo_single ℤ _ _ 1 1 rfl)).trans ?_
  rw [Shuffle.cross_rfl, crossProduct_triangle_edge, mul_one, one_smul, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, readProduct_single, map_smul, push, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  refine (congrArg _ (congrArg₂ Finsupp.single ?_ Int.cast_one)).trans (int_smul_eq_zsmul _ _ _)
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)
  refine Eq.trans ?_ (congrArg (sweepMap e) (prismSimplex_apply 1 σ i z)).symm
  refine congrArg (σ (prismPiece 2 i z).2 - e ·) ?_
  rw [mul_one]
  exact ((congrArg stdSimplexHomeomorphUnitInterval.symm (Set.projIcc_val zero_le_one _)).trans
    (stdSimplexHomeomorphUnitInterval.symm_apply_apply _)).symm

/-- The official intersection number as a local degree. -/
private theorem neg_intersectionNumber (η : Canon.singularChains Space 1)
    (h : difference S η ∈ relativeCycles ℤ {0}ᶜ 3) :
    -intersectionNumber (p := 2) (q := 1) (intEquiv _ 2 S) (intEquiv _ 1 η) =
      localDegree 0 ⟨difference S η, h⟩ := by
  refine (congrArg Neg.neg (dif_pos h)).trans ?_
  rw [pow_one, neg_one_mul, neg_neg]
  rfl

/-- **The degree swept along an edge.**  For every chain `S` of triangles in space and every edge
`e`, the degree that `S` sweeps along `e` is minus the official intersection number of `S` and
`e`. -/
theorem sweepEdge_eq (e : Canon.SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    sweepEdge S e =
      -intersectionNumber (p := 2) (q := 1) (intEquiv _ 2 S) (intEquiv _ 1 e.toChain) := by
  obtain ⟨h1, h2⟩ := chainDegree_eq 0 (Canon.pushChain (sweepMap e) 3 (Canon.prismChain _ 1 2 S))
  rw [← difference_toChain] at h2
  by_cases h : difference S e.toChain ∈ relativeCycles ℤ {0}ᶜ 3
  · rw [neg_intersectionNumber S _ h]
    refine (h1 (difference_toChain S e ▸ h)).trans ?_
    exact congrArg (localDegree 0) (Subtype.ext (difference_toChain S e).symm)
  · exact (h2 h).trans (neg_eq_zero.2 (dif_neg h)).symm

/-- **The degree swept along a chain of edges.**  Let `S` be a chain of triangles in `A` whose
boundary lies in `K`, and `η` a chain of edges that avoid `K` and have their ends off `A`.  The
degree that `S` sweeps along `η` is minus the official intersection number of `S` and `η`. -/
theorem sweepDegree_eq {A K : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ∈ Canon.chainsWithin A 2)
    (hK : Canon.singularBoundary _ 1 S ∈ Canon.chainsWithin K 1)
    {η : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ Canon.chainsOf (IsSweepEdge A K)) :
    sweepDegree S η = -intersectionNumber (p := 2) (q := 1) (intEquiv _ 2 S) (intEquiv _ 1 η) := by
  suffices h : ∃ z : relativeCycles ℤ {0}ᶜ 3, z.1 = difference S η ∧
      sweepDegree S η = localDegree 0 z by
    obtain ⟨⟨z, hz⟩, rfl, h⟩ := h
    exact h.trans (neg_intersectionNumber S η hz).symm
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨e, he, rfl⟩
    have h : difference S e.toChain ∈ relativeCycles ℤ {0}ᶜ 3 := by
      rw [difference_toChain]
      exact isCycleAway_iff.1 (isCycleAway_sweep hS hK he)
    exact ⟨⟨_, h⟩, rfl, ((sweepDegree_toChain S e).trans (sweepEdge_eq S e)).trans
      (neg_intersectionNumber S _ h)⟩
  · exact ⟨0, (map_zero _).symm, (map_zero _).trans (map_zero _).symm⟩
  · rintro a b _ _ ⟨z, hz, h⟩ ⟨w, hw, h'⟩
    exact ⟨z + w, (congrArg₂ (· + ·) hz hw).trans (map_add _ a b).symm,
      (map_add _ a b).trans ((congrArg₂ (· + ·) h h').trans (map_add _ z w).symm)⟩
  · rintro a _ ⟨z, hz, h⟩
    exact ⟨-z, (congrArg Neg.neg hz).trans (map_neg _ a).symm,
      (map_neg _ a).trans ((congrArg Neg.neg h).trans (map_neg _ z).symm)⟩

end Published2.Links.EuclideanDegree

end
