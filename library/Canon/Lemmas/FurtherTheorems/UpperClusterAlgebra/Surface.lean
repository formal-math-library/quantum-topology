/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Lemmas.Cluster.MutationFinite.Extension.Negation
import Canon.Lemmas.FurtherTheorems.UpperClusterAlgebra.Criterion
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.LaurentRings
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Surface

/-!
# The cluster algebra of an unpunctured surface is its upper cluster algebra

Let a surface have at least two marked points, all on the boundary. At every seed whose exchange
matrix is that of an ideal triangulation the cluster algebra equals the upper cluster algebra, with
coefficients in any semifield, and also if the exchange matrix is singular, as without coefficients
for the hexagon.

## Main results

* `FurtherTheorems.UpperClusterAlgebra.clusterAlgebra_eq_upperClusterAlgebra`
-/

open Set Function Surface Surface.DartPattern MarkedSurface ClusterAlgebra Cluster
open StatementNotions StatementNotions.UpperClusterAlgebra
open scoped Manifold

namespace FurtherTheorems.UpperClusterAlgebra

universe uF uE

/-- Opposite matrices of one exchange type have one exchange type. -/
theorem sameExchangeType_neg {n n' : Type*} [DecidableEq n'] {A : Matrix n n ℤ}
    {A' : Matrix n' n' ℤ} (h : SameExchangeType A A') :
    SameExchangeType (-A) (-A') :=
  h.imp fun _ he => Quiv.Reach.neg he

/-- The skew-adjacency matrix of a labelling without interior vertex and with two vertices in every
component, restricted to the labels of the interior edges, is of surface type. -/
theorem surfaceType_skewAdjacency {F : Type uF} {E : Type uE} [Fintype F]
    [DecidableEq E] (side : F → Fin 3 → E)
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    (h1 : ∀ c : F × Fin 3, ∃ (f : F) (k : Fin 3),
      (∃! p : F × Fin 3, side p.1 p.2 = side f k) ∧
      (Relation.EqvGen (CornerGlued side) (f, k) c ∨
        Relation.EqvGen (CornerGlued side) (f, k + 1) c))
    (h2 : ∀ f : F, ∃ (g g' : F) (k l : Fin 3), Relation.ReflTransGen (FaceLinked side) f g ∧
      Relation.ReflTransGen (FaceLinked side) f g' ∧
      ¬ Relation.EqvGen (CornerGlued side) (g, k) (g', l)) :
    SurfaceType.{uF, uE, uE} ((skewAdjacency side).submatrix
      (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))
      (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))) := by
  classical
  have hP := noPuncture_ofSide side h0 h1
  refine ⟨F × Fin 3, inferInstance, inferInstance, E, inferInstance, ofSide side h0,
    fun p => side p.1 p.2, hP, twoBdry_ofSide side h0 hP h2, fun d e => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases hed : e = d
    · exact Or.inl hed
    · exact Or.inr (sideTwin_eq_of side h0 hed h.symm).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (side_sideTwin side d).symm
  · have hadj : adj (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) = skewAdjacency side := by
      ext i j
      simp only [adj, skewAdjacency, Matrix.of_apply, ofSide_nx]
      rw [Fintype.sum_prod_type]
      rfl
    rw [intAdj, hadj]
    exact SameExchangeType.refl _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]

/-- **The cluster algebra is the upper cluster algebra**, with coefficients in any semifield and
without a condition on the rank: at a seed whose exchange matrix is that of an ideal triangulation
of a surface with at least two marked points, all on the boundary. -/
theorem clusterAlgebra_eq_upperClusterAlgebra {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M}
    (R : Realisation o T) {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F ι} (hB₀ : S₀.B = R.matrix) :
    S₀.clusterAlgebra = upperClusterAlgebra (MonoidAlgebra.of ℤ P) S₀.algebraicIndependent
      S₀.generates S₀.y S₀.skewSymmetrizable := by
  classical
  have hB : ∀ i j, S₀.B i j = -R.triangulation.skewAdjacency (Sum.inl i) (Sum.inl j) :=
    fun i j => by
      rw [hB₀, ← R.labelMatrix_inl (R.not_isFolded_of_boundary hbd)]
      rfl
  refine le_antisymm (Algebra.adjoin_le fun z hz => mem_upperClusterAlgebra_iff.2 fun V hV => ?_)
    fun z hz => ?_
  · obtain ⟨U, hU, i, rfl⟩ := SemifieldSeed.mem_clusterVariables.1 hz
    exact SemifieldSeed.mem_laurentRing_of_reachable (hV.symm.trans hU) i
  have hST := surfaceType_skewAdjacency R.triangulation.side
    R.triangulation.side_le_two
    (R.triangulation.exists_boundary_end_of_isBoundaryVertex (R.isBoundaryVertex hbd)) fun f => by
      obtain ⟨g, g', k, l, hg, hg', hne⟩ := exists_vertex_ne hM R f
      exact ⟨g, g', k, l, hg, hg', fun h => hne (R.triangulation.vertex_eq_vertex_iff.2 h)⟩
  -- the labels of the interior edges are those of the seed
  have hin : ∀ i : ι, ¬ R.triangulation.IsBoundaryEdge (Sum.inl i) := fun i h => by
    simpa using (R.isBoundaryEdge_iff _).1 h
  let d : {i : ι // i ∈ Finset.univ} → {e // ¬ R.triangulation.IsBoundaryEdge e} :=
    fun i => ⟨Sum.inl i, hin i⟩
  have hd : Bijective d := by
    refine ⟨fun i j h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨i | s, h⟩
    · exact ⟨⟨i, Finset.mem_univ i⟩, rfl⟩
    · exact absurd ((R.isBoundaryEdge_iff _).2 rfl) h
  let _ : Fintype {e // ¬ R.triangulation.IsBoundaryEdge e} :=
    Fintype.ofEquiv _ (Equiv.ofBijective d hd)
  refine frozenAlgebra_univ_le S₀ (mem_frozenAlgebra_of_criterion
    (fun _ _ _ X => SurfaceType (-X)) (fun n _ _ A hA hA0 => ?_)
    (A := -(skewAdjacency R.triangulation.side).submatrix
      (fun e : {e // ¬ R.triangulation.IsBoundaryEdge e} => e.1) (fun e => e.1)) ?_
    Finset.univ S₀ ?_ fun U hU => mem_upperClusterAlgebra_iff.1 hz U ?_)
  · obtain ⟨m, _, _, A', i, j, h, hij, hs, hi, hj⟩ :=
      hA.exists_sink_or_source (neg_ne_zero.2 hA0)
    exact ⟨m, inferInstance, inferInstance, -A', i, j, by simpa using sameExchangeType_neg h,
      by simpa using hij, by simpa using hs.symm, by simpa [Matrix.submatrix_neg] using hi,
      by simpa [Matrix.submatrix_neg] using hj⟩
  · rw [neg_neg]
    exact hST
  · refine sameExchangeType_of_bijective _
      (Equiv.ofBijective d hd).symm.bijective _ _ fun a b => ?_
    obtain ⟨i, rfl⟩ := hd.2 a
    obtain ⟨j, rfl⟩ := hd.2 b
    have hs : ∀ i, (Equiv.ofBijective d hd).symm (d i) = i :=
      (Equiv.ofBijective d hd).symm_apply_apply
    rw [hs, hs]
    exact hB i j
  · exact Relation.ReflTransGen.mono (fun _ _ ⟨k, _, e⟩ => ⟨k, e⟩) _ _ hU

end FurtherTheorems.UpperClusterAlgebra
