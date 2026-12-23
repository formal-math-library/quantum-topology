/-
The linking cochain of a component of a link on paths.
-/
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Published2.LinkHomology

/-!
# The linking cochain

## Main results

* `Published2.LinkHomology.linkingCochain_ofPath`: the value of the linking cochain on the singular
  simplex of a path.
* `Published2.LinkHomology.linkingCochain_ofPath_eq_of_homotopic`,
  `Published2.LinkHomology.linkingCochain_ofPath_trans`: it takes the same value on homotopic paths
  and is additive on paths.
* `Published2.LinkHomology.linkingCochain_mem_oneCocycles`: it is a cocycle.
-/

open scoped Manifold Simplicial
open Metric AlgebraicTopology FundamentalGroup SingularSimplex SingularCochain

namespace Published2.LinkHomology

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
  {x : L.complement} (p : ∀ y, Path x y)

/-- The class of a path closed up at the base point depends only on the path as a function. -/
private theorem closed_congr {X : Type} [TopologicalSpace X] {x : X} (p : ∀ y, Path x y)
    {a b a' b' : X} (γ : Path a b) (γ' : Path a' b') (ha : a = a') (hb : b = b')
    (h : ∀ t, γ t = γ' t) :
    fromPath (Path.Homotopic.Quotient.mk (((p a).trans γ).trans (p b).symm)) =
      fromPath (Path.Homotopic.Quotient.mk (((p a').trans γ').trans (p b').symm)) := by
  subst ha hb
  rw [show γ = γ' from Path.ext (funext h)]

/-- The value of the linking cochain on the singular simplex of a path. -/
theorem linkingCochain_ofPath {a b : L.complement} (γ : Path a b) :
    linkingCochain L i p (ofPath γ) = linkingEquiv L (Homology.hurewiczMap x (fromPath
      (Path.Homotopic.Quotient.mk (((p a).trans γ).trans (p b).symm)))).toAdd i := by
  have h : ∀ t, toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t := fun t => by
    rw [toMap_ofPath]
    congr 1
  refine congrArg (fun g => linkingEquiv L (Homology.hurewiczMap x g).toAdd i)
    (closed_congr p _ γ ?_ ?_ h)
  · exact (h 0).trans γ.source
  · exact (h 1).trans γ.target

/-- The linking cochain takes the same value on homotopic paths. -/
theorem linkingCochain_ofPath_eq_of_homotopic {a b : L.complement} {γ γ' : Path a b}
    (h : γ.Homotopic γ') : linkingCochain L i p (ofPath γ) = linkingCochain L i p (ofPath γ') := by
  rw [linkingCochain_ofPath, linkingCochain_ofPath]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h]

/-- The linking cochain is additive on paths. -/
theorem linkingCochain_ofPath_trans {a b c : L.complement} (γ : Path a b) (δ : Path b c) :
    linkingCochain L i p (ofPath (γ.trans δ)) =
      linkingCochain L i p (ofPath γ) + linkingCochain L i p (ofPath δ) := by
  have h : fromPath (Path.Homotopic.Quotient.mk (((p a).trans (γ.trans δ)).trans (p c).symm)) =
      fromPath (Path.Homotopic.Quotient.mk (((p b).trans δ).trans (p c).symm)) *
        fromPath (Path.Homotopic.Quotient.mk (((p a).trans γ).trans (p b).symm)) := by
    rw [FundamentalGroup.mul_def]
    change _ = Path.Homotopic.Quotient.trans _ _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [linkingCochain_ofPath, linkingCochain_ofPath, linkingCochain_ofPath, h, map_mul, toAdd_mul,
    map_add, Pi.add_apply, add_comm]

/-- The value of the linking cochain on a closed path, at any base point, is its linking number. -/
theorem linkingCochain_ofPath_loop {a : L.complement} (γ : Path a a) :
    linkingCochain L i p (ofPath γ) = linkingEquiv L (Homology.hurewiczMap a
      (fromPath (Path.Homotopic.Quotient.mk γ))).toAdd i := by
  rw [linkingCochain_ofPath]
  have h : fromPath (Path.Homotopic.Quotient.mk (((p a).trans γ).trans (p a).symm)) =
      fundamentalGroupMulEquivOfPath (p a).symm (fromPath (Path.Homotopic.Quotient.mk γ)) := by
    change _ = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (p a).symm).symm
      ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (p a).symm))
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [h]
  refine congrArg (fun c => linkingEquiv L c i) ?_
  refine (Homology.toAdd_hurewiczMap x _).trans ?_
  exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ (p a).symm _).trans
    (Homology.toAdd_hurewiczMap a _).symm

/-- The linking cochain is a cocycle. -/
theorem linkingCochain_mem_oneCocycles : linkingCochain L i p ∈ oneCocycles L.complement ℤ := by
  intro s
  rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl),
    linkingCochain_ofPath_eq_of_homotopic L i p (stdEdge_homotopic.map (toMap s)), Path.map_trans,
    linkingCochain_ofPath_trans]
  abel

end Published2.LinkHomology
