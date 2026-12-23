/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Goldman.Symplectic.EdgePairing

/-!
# The pairing of two cocycles on a surface with boundary

On a singular triangle the pairing of two cocycles of a path transport is that of their values on
the loops of the edges, up to the coboundary of a function of the edges.  For a cocycle which
vanishes along the boundary of a surface, the value on a chain of the relative fundamental class is
therefore the parabolic pairing of the cocycles of loops.

## Main results

* `Goldman.IsTwistedCocycle.loopValue_edgeLoop`: the value on the loop of an edge.
* `Goldman.linearCombination_edgePairing_eq`: the pairing in terms of loops.
* `Goldman.IsRelativeFundamentalGroupCycle.exists_edgePairing_eq`: the parabolic pairing.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite SingularSimplex
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] {k : Type} [CommRing k]
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} {τ : PathTransport X G}
  {B : LinearMap.BilinForm k V} {z za zb : ∀ ⦃x y : X⦄, Path x y → V} {x : X}

/-- The path of a singular simplex of dimension one joins its vertices. -/
theorem simplexPath_apply_eq_vertexPath (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌)
    (t : unitInterval) : Hurewicz.simplexPath e t = vertexPath e 0 1 t := by
  refine congrArg (toMap e) ?_
  show _ = stdSimplex.map ![(0 : Fin 2), 1] _
  rw [show ![(0 : Fin 2), 1] = id from funext fun i => by fin_cases i <;> rfl,
    stdSimplex.map_id_apply]

/-- The loop of an edge in terms of the path that joins its vertices. -/
theorem edgeLoop_eq (q : ∀ y, Path x y) (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    edgeLoop q e = classElem (Path.Homotopic.Quotient.mk ((q (toMap e (stdSimplex.vertex 0))).trans
      ((vertexPath e 0 1).trans (q (toMap e (stdSimplex.vertex 1))).symm))) :=
  congrArg op (closedUp_congr q (Hurewicz.simplexPath e) (vertexPath e 0 1)
    (simplexPath_apply_eq_vertexPath e))

/-- The transport of the loop of an edge. -/
theorem transportHom_edgeLoop (q : ∀ y, Path x y) (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    transportHom τ x (edgeLoop q e) = τ.toFun (q (toMap e (stdSimplex.vertex 0))) *
      (τ.edgeValue e 0 1 * (τ.toFun (q (toMap e (stdSimplex.vertex 1))))⁻¹) := by
  rw [edgeLoop_eq]
  exact (τ.map_trans _ _).trans (by rw [τ.map_trans, τ.toFun_symm]; rfl)

/-- The value of a cocycle on the loop of an edge: the transport along the first of the chosen
paths carries to it the value on the edge, corrected at both ends. -/
theorem IsTwistedCocycle.loopValue_edgeLoop (hz : IsTwistedCocycle ρ τ z) (q : ∀ y, Path x y)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) {w : X → V}
    (hw : ∀ y, ρ (τ.toFun (q y)) (w y) = z (q y)) :
    hz.loopValue x (edgeLoop q e) = ρ (τ.toFun (q (toMap e (stdSimplex.vertex 0))))
      (w (toMap e (stdSimplex.vertex 0)) + z (vertexPath e 0 1) -
        ρ (τ.edgeValue e 0 1) (w (toMap e (stdSimplex.vertex 1)))) := by
  have h : ∀ y, z (q y).symm = -w y := fun y => by
    rw [hz.apply_symm, ← hw, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  rw [edgeLoop_eq]
  show z _ = _
  rw [hz.trans, hz.trans, h, ← hw, map_neg, map_sub, map_add, map_add, map_neg]
  simp only [PathTransport.edgeValue]
  abel

/-- **The pairing in terms of loops**: on a chain of singular triangles it is the pairing of the
values on the loops of the edges, and a term that only depends on the boundary of the chain. -/
theorem linearCombination_edgePairing_eq (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b)
    (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb) (q : ∀ y, Path x y)
    (c : singularChain X 2) :
    Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) c =
      Finsupp.linearCombination ℤ (fun s => B (hza.loopValue x (edgePair q s).1)
        (ρ (transportHom τ x (edgePair q s).1) (hzb.loopValue x (edgePair q s).2))) c +
      Finsupp.linearCombination ℤ (fun e => B (za (q (toMap e (stdSimplex.vertex 0))))
          (hzb.loopValue x (edgeLoop q e)) +
        B (za (vertexPath e 0 1)) (ρ (τ.edgeValue e 0 1)
          (zb (q (toMap e (stdSimplex.vertex 1))).symm))) (singularChainBoundary X 2 c) := by
  obtain ⟨T, hT⟩ : ∃ T : X → G, ∀ y, τ.toFun (q y) = T y := ⟨_, fun _ => rfl⟩
  have hw : ∀ {z : ∀ ⦃x y : X⦄, Path x y → V}, IsTwistedCocycle ρ τ z →
      ∃ w : X → V, (∀ y, z (q y) = ρ (T y) (w y)) ∧ ∀ y, z (q y).symm = -w y := fun {z} hz =>
    ⟨fun y => -z (q y).symm, fun y => by
      beta_reduce
      rw [hz.apply_symm, neg_neg, hT, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply], fun y => (neg_neg _).symm⟩
  obtain ⟨wa, ha, -⟩ := hw hza
  obtain ⟨wb, hb, hb'⟩ := hw hzb
  rw [← linearCombination_singularCoboundary_eq (R := k)]
  simp only [Finsupp.linearCombination_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [← smul_add]
  congr 1
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp only [edgePair, transportHom_edgeLoop, hT, ha, hb',
    hza.loopValue_edgeLoop q _ fun y => by rw [hT, ha],
    hzb.loopValue_edgeLoop q _ fun y => by rw [hT, hb], apply_vertexPath_δ za,
    apply_vertexPath_δ zb, PathTransport.edgeValue_δ, toMap_δ_vertex, edgePairing]
  have h00 : ((0 : Fin 3).succAbove (0 : Fin 2)) = 1 := rfl
  have h01 : ((0 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
  have h10 : ((1 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
  have h11 : ((1 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
  have h20 : ((2 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
  have h21 : ((2 : Fin 3).succAbove (1 : Fin 2)) = 1 := rfl
  rw [h00, h01, h10, h11, h20, h21]
  have hinv : ∀ g a, ρ g⁻¹ (ρ g a) = a := fun g a => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hza.apply_vertexPath s 0 1 2, hzb.apply_vertexPath s 0 1 2, ← τ.edgeValue_mul s 0 1 2]
  simp only [map_mul, Module.End.mul_apply, hinv, hB]
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply, hB, Fin.val_zero,
    Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq]
  ring

variable {k : Type} [Field k] [Module k V] {ρ : Representation k G V} {B : LinearMap.BilinForm k V}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {r : ℕ}
  {ℓ : Fin r → FundamentalGroup.Concat S x}
  {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ} {τ : PathTransport S G}
  {za zb : ∀ ⦃x y : S⦄, Path x y → V}

/-- **The pairing on the relative fundamental class**: when the first cocycle vanishes along the
boundary, its values on the loops are parabolic, and the pairing on some chain of the relative
fundamental class is the parabolic pairing of the values on the loops. -/
theorem IsRelativeFundamentalGroupCycle.exists_edgePairing_eq
    (h : IsRelativeFundamentalGroupCycle o x ℓ c) (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b)
    (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb)
    (h0 : ∀ ⦃a b : S⦄ (p : Path a b), (∀ t, p t ∈ (𝓡∂ 2).boundary S) → za p = 0) :
    ∃ (w : singularChain S 2) (ξ : Fin r → V), Manifold.IsFundamentalCycle o w ∧
      (∀ j, hza.loopValue x (ℓ j) = ξ j - ρ (transportHom τ x (ℓ j)) (ξ j)) ∧
      Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) w =
        Finsupp.linearCombination ℤ (fun ab => B (hza.loopValue x ab.1)
          (ρ (transportHom τ x ab.1) (hzb.loopValue x ab.2))) c +
            ∑ j, B (ξ j) (hzb.loopValue x (ℓ j)) := by
  obtain ⟨γ, l, w, q, hγ, hd, hU, hl, hw, hdw, hℓ, hz⟩ := h
  have hv : ∀ j t, vertexPath (Hurewicz.pathSimplex (l j)) 0 1 t = l j t := fun j t =>
    (simplexPath_apply_eq_vertexPath _ t).symm.trans (Hurewicz.simplexPath_pathSimplex_apply _ t)
  have hl0 : ∀ j, za (l j) = 0 := fun j => h0 _ fun t => by
    rw [hl, ← hU]
    exact Set.mem_iUnion.2 ⟨j, Set.mem_range_self _⟩
  have hz0 : ∀ j, za (vertexPath (Hurewicz.pathSimplex (l j)) 0 1) = 0 := fun j =>
    (apply_path_congr za _ _ (hv j)).trans (hl0 j)
  have hγ0 : ∀ j, toMap (Hurewicz.pathSimplex (l j)) (stdSimplex.vertex 0) = γ j 0 := fun j => by
    rw [← (vertexPath (Hurewicz.pathSimplex (l j)) 0 1).source, hv, (l j).source]
  refine ⟨w, fun j => za (q (γ j 0)), hw, fun j => ?_, ?_⟩
  · rw [← hℓ, FurtherNotions.edgeLoop_pathSimplex]
    show za _ = _ - ρ (τ.toFun ((q (γ j 0)).trans ((l j).trans (q (γ j 0)).symm))) _
    rw [hza.trans, hza.trans, hl0, zero_add, hza.apply_symm, τ.map_trans, τ.map_trans,
      τ.toFun_symm]
    simp only [map_mul, Module.End.mul_apply, map_neg, sub_eq_add_neg]
  · rw [linearCombination_edgePairing_eq hB hza hzb q, hdw, map_sum]
    congr 1
    · have hc := linearCombination_eq_zero_of_mem_boundaries₂ (f := fun γ δ =>
        B (hza.loopValue x γ) (ρ (transportHom τ x γ) (hzb.loopValue x δ)))
        (cupProduct_cocycle (ρ := ρ.comp (transportHom τ x)) (fun _ => hB _) (hza.loopValue_mul x)
          (hzb.loopValue_mul x)) hz
      rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at hc
      exact hc.symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.linearCombination_single, one_smul, hz0, map_zero, LinearMap.zero_apply, add_zero,
        hℓ, hγ0]

end Goldman
