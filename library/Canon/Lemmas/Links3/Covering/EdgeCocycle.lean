import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Links3.PiecewiseLinear.CocycleCover
import Canon.Lemmas.SingularCohomology.Reindex
import Canon.Published3.Covering.CocycleCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The coverings of simplicial and of singular cocycles

A function on the total space of a covering with a commutative deck group that changes by `s` under
the deck translation by `s` labels the covering, and there is a singular cocycle whose covering this
is. For the covering of an ordered gluing of tetrahedra that belongs to a simplicial 1-cocycle, the
singular cocycle can be chosen to have the values of the simplicial one on the edges.

## Main definitions

* `Published3.Links.EdgeCocycle.edge`: the singular simplex along an edge of a tetrahedron.

## Main results

* `Published3.Links.EdgeCocycle.exists_isCocycleCover`
* `Published3.Links.EdgeCocycle.exists_isCocycleCover_proj`
-/

open AlgebraicTopology SingularSimplex Topology
open scoped Simplicial

namespace Published3.Links.EdgeCocycle

section

variable {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [AddCommGroup G] [AddAction G E]

/-- The coboundary of a function on the points is the difference of its values at the ends of an
edge. -/
theorem singularCoboundary_apply {G : Type*} [AddCommGroup G] (b : E → G)
    (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌) :
    singularCoboundary ℤ E G 0 (b ∘ TopCat.toSSetObj₀Equiv) e =
      b (toMap e (stdSimplex.vertex 1)) - b (toMap e (stdSimplex.vertex 0)) := by
  have h (i : Fin 2) : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of E)).δ i e) =
      toMap e (stdSimplex.vertex (i.succAbove 0)) := by
    have hr : toMap (reindex i.succAbove e) (stdSimplex.vertex 0) =
        toMap e (stdSimplex.vertex (i.succAbove 0)) := by
      rw [reindex, toMap_ofMap]
      exact congrArg (toMap e) (stdSimplex.map_vertex i.succAbove 0)
    rw [← hr, ← δ_eq_reindex]
    exact congrArg (toMap ((TopCat.toSSet.obj (TopCat.of E)).δ i e))
      (Subsingleton.elim default (stdSimplex.vertex 0))
  change ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • b (TopCat.toSSetObj₀Equiv
    ((TopCat.toSSet.obj (TopCat.of E)).δ i e)) = _
  simp [Fin.sum_univ_two, h, sub_eq_add_neg]

/-- A covering with a commutative deck group, with a label on its total space that grows by `s`
under the deck translation by `s`, is the covering of a singular cocycle. -/
theorem exists_isCocycleCover (p : C(E, X)) (hp : IsAddQuotientCoveringMap p G) (b : E → G)
    (hb : ∀ (s : G) e, b (s +ᵥ e) = s + b e) : ∃ a, IsCocycleCover p a b := by
  have := hp.toContinuousConstVAdd
  have : ContractibleSpace (stdSimplex ℝ (Fin 2)) :=
    (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
    (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace
  have hL (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
      ∃ F : C(stdSimplex ℝ (Fin 2), E), p ∘ F = toMap e := by
    obtain ⟨y, hy⟩ := hp.surjective (toMap e (stdSimplex.vertex 0))
    obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts (toMap e)
      (stdSimplex.vertex 0) y hy
    exact ⟨F, hF⟩
  choose L hL using hL
  refine ⟨fun e => b (L e (stdSimplex.vertex 1)) - b (L e (stdSimplex.vertex 0)),
    hp.isCoveringMap, fun x => ⟨fun _ _ => trivial, fun y hy z hz h => ?_, fun s _ => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (hy.trans hz.symm)
    have hs : s = 0 := by simpa [hb] using h
    simp [hs]
  · obtain ⟨y, hy⟩ := hp.surjective x
    exact ⟨(s - b y) +ᵥ y, (hp.apply_eq_iff_mem_orbit.2 ⟨_, rfl⟩).trans hy, by simp [hb]⟩
  · funext e
    rw [singularCoboundary_apply]
    let F := L (singularSimplexMap 1 p e)
    have hF (z) : p (F z) = p (toMap e z) := congrFun (hL (singularSimplexMap 1 p e)) z
    obtain ⟨s, hs⟩ := hp.apply_eq_iff_mem_orbit.1 (hF (stdSimplex.vertex 0))
    have h : ⇑F = fun z => s +ᵥ toMap e z := by
      refine hp.isCoveringMap.eq_of_comp_eq F.continuous (by fun_prop) (funext fun z => ?_)
        (stdSimplex.vertex 0) hs.symm
      exact (hF z).trans (hp.apply_eq_iff_mem_orbit.2 ⟨s, rfl⟩).symm
    change b (F _) - b (F _) = _
    simp [h, hb]

end

variable {τ A : Type} [AddCommGroup A] {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A}

/-- The singular simplex in the tetrahedron `t` that runs along the edge from the corner `i` to the
corner `j`. -/
noncomputable def edge (g : TetrahedralGluing τ) (t : τ) (i j : Fin 4) :
    (TopCat.toSSet.obj (TopCat.of g.space)) _⦋1⦌ :=
  ofMap ⟨fun x => Quot.mk _ ⟨t, stdSimplex.map ![i, j] x⟩, continuous_quot_mk.comp <|
    continuous_sigmaMk.comp <| stdSimplex.continuous_map _⟩

/-- **The covering of an ordered gluing that belongs to a simplicial 1-cocycle** is the covering of
a singular cocycle with the same values on the edges. -/
theorem exists_isCocycleCover_proj (hc : IsEdgeCocycle g c) (hg : g.IsOrdered) :
    ∃ (p : C(hc.cover.space, g.space)) (a : singularCochain g.space A 1) (b : hc.cover.space → A),
      ⇑p = hc.proj ∧ IsCocycleCover p a b ∧ (∀ s x, b (hc.translate s x) = s + b x) ∧
        ∀ t i j, a (edge g t i j) = c t i j := by
  have hp := hc.isAddQuotientCoveringMap_proj_of_isOrdered hg
  have := hp.isCancelVAdd
  obtain ⟨h, hh, hv⟩ := hc.exists_primitive
  have hvertex (s : A) (t : τ × A) (i : Fin 4) :
      s +ᵥ hc.cover.vertex t i = hc.cover.vertex (t.1, s + t.2) i := rfl
  have hσ (q : g.space) : ∃ y, hc.proj y = q ∧ ∀ t i, y = hc.cover.vertex t i → h y = 0 := by
    obtain ⟨y, rfl⟩ := hp.surjective q
    by_cases hy : ∃ t i, y = hc.cover.vertex t i
    · obtain ⟨t, i, rfl⟩ := hy
      exact ⟨-h (hc.cover.vertex t i) +ᵥ hc.cover.vertex t i, hc.proj_vadd _ _, fun _ _ _ =>
        (hv _ t i).trans (neg_add_cancel _)⟩
    · exact ⟨y, rfl, fun t i hi => absurd ⟨t, i, hi⟩ hy⟩
  choose σ hσ hσ0 using hσ
  have hb (x) : ∃ s : A, s +ᵥ σ (hc.proj x) = x := hp.apply_eq_iff_mem_orbit.1 (hσ _).symm
  choose b hb using hb
  have hbv (s : A) (x) : b (s +ᵥ x) = s + b x := by
    refine IsCancelVAdd.right_cancel _ _ (σ (hc.proj x)) ?_
    rw [add_vadd, hb x]
    conv_lhs => rw [← hc.proj_vadd s x, hb]
  have hbh (t i) : b (hc.cover.vertex t i) = h (hc.cover.vertex t i) := by
    have h1 : σ (hc.proj (hc.cover.vertex t i)) =
        -b (hc.cover.vertex t i) +ᵥ hc.cover.vertex t i := eq_neg_vadd_iff.2 (hb _)
    have h2 := hσ0 (hc.proj (hc.cover.vertex t i)) _ _ (h1.trans (hvertex _ t i))
    rw [h1] at h2
    exact neg_add_eq_zero.1 ((hv _ t i).symm.trans h2)
  let p : C(hc.cover.space, g.space) := ⟨hc.proj, hp.isCoveringMap.continuous⟩
  obtain ⟨a, ha⟩ := exists_isCocycleCover p hp b hbv
  refine ⟨p, a, b, rfl, ha, hbv, fun t i j => ?_⟩
  have h1 := congrFun ha.coboundary (edge hc.cover (t, 0) i j)
  have h2 (k : Fin 2) : toMap (edge hc.cover (t, 0) i j) (stdSimplex.vertex k) =
      hc.cover.vertex (t, 0) (![i, j] k) := by
    rw [edge, toMap_ofMap]
    exact congrArg (fun x => (Quot.mk _ ⟨(t, 0), x⟩ : hc.cover.space)) (stdSimplex.map_vertex _ _)
  rw [singularCoboundary_apply, h2, h2, hbh, hbh] at h1
  exact h1.trans (hh (t, 0) i j).symm

end Published3.Links.EdgeCocycle
