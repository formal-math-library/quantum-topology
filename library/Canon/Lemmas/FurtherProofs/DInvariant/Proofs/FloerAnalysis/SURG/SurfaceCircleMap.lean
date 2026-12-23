import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Maps to the circle on the surfaces of surgery diagrams

On the complement of a knot in the three-sphere a map to the circle winds once about the meridian
of a positively oriented zero-framed tube and not at all along its parallel, so `p` times along a
closed curve of the torus that goes `p` times round the meridian.  A map to the circle on a
compact surface whose degree is zero on some disjoint circles can be changed, without changing
any degree, to be `1` on all of them.  Together these give the map that labels the generators of
the diagrams of the surgeries.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.exists_circleMap_eq_one`: making a map equal to
  `1` on circles.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.degree_comp_eq_zero_of_disc`: degree zero round
  a disc. -/

open Set Function Topology Metric Bruschlinsky

open scoped Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S]

/-- A map to the circle has degree zero round the boundary of a disc in its domain. -/
theorem degree_comp_eq_zero_of_disc (u : C(S, Circle)) {c : C(Circle, S)}
    {D : C(closedBall (0 : ℂ) 1, S)}
    (h : ∀ (x : closedBall (0 : ℂ) 1) (v : Circle), (x : ℂ) = v → D x = c v) :
    Circle.degree (u.comp c) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  rw [show c = D.comp e from ContinuousMap.ext fun v => (h (e v) v rfl).symm]
  exact isNull_iff_degree_eq_zero.1 ((isNull_of_contractibleSpace (u.comp D)).comp e)

/-- **A map with degree zero on disjoint circles can be made `1` on them.**  On a compact
Hausdorff space the new map differs from the old one by a map with a logarithm, so it has the
same degree on every closed curve. -/
theorem exists_circleMap_eq_one [T2Space S] [CompactSpace S] {ι : Type*} [Finite ι]
    (u : C(S, Circle)) (a : ι → C(Circle, S)) (ha : ∀ i, Injective (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (h0 : ∀ i, Circle.degree (u.comp (a i)) = 0) :
    ∃ f : C(S, Circle), (∀ i v, f (a i v) = 1) ∧
      ∀ c : C(Circle, S), Circle.degree (f.comp c) = Circle.degree (u.comp c) := by
  classical
  choose L hL using fun i => isNull_iff_degree_eq_zero.2 (h0 i)
  have : Fintype ι := Fintype.ofFinite ι
  set U : Set S := ⋃ i, range (a i) with hU
  have hcl : ∀ i, IsClosedEmbedding (a i) := fun i => (a i).continuous.isClosedEmbedding (ha i)
  -- the logarithms on the union of the circles
  let g : S → ℝ := fun x => ∑ i, if h : x ∈ range (a i) then
    L i ((hcl i).isEmbedding.toHomeomorph.symm ⟨x, h⟩) else 0
  have hg : ∀ i v, g (a i v) = L i v := fun i v => by
    rw [show g (a i v) = _ from Finset.sum_eq_single i (fun j _ hji => dif_neg fun hmem =>
      disjoint_left.1 (hd hji) hmem (mem_range_self v)) (by simp), dif_pos (mem_range_self v)]
    congr 1
    exact (hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  have hgc : ContinuousOn g U := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hcl i).isClosed_range)
      fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((L i).continuous.comp
      (hcl i).isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, v, rfl⟩ := x
    exact (congrArg (L i)
      ((hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl))).trans (hg i v).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension
    (isClosed_iUnion_of_finite fun i => (hcl i).isClosed_range).isClosedEmbedding_subtypeVal
    (⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hgc⟩ : C(U, ℝ))
  let ω : C(S, Circle) := ⟨fun x => Circle.exp (-G x), by fun_prop⟩
  refine ⟨u * ω, fun i v => ?_, fun c => ?_⟩
  · have hv : G (a i v) = L i v :=
      (DFunLike.congr_fun hG ⟨a i v, mem_iUnion.2 ⟨i, mem_range_self v⟩⟩).trans (hg i v)
    have hu : u (a i v) = Circle.exp (L i v) := hL i v
    simp [ω, hv, hu, Circle.exp_neg]
  · rw [show (u * ω).comp c = u.comp c * ω.comp c from rfl, Circle.degree_mul,
      isNull_iff_degree_eq_zero.1 (⟨(-G).comp c, fun _ => rfl⟩ : IsNull (ω.comp c)), add_zero]

end FurtherProofs.DInvariant.FloerAnalysis.Surgery
