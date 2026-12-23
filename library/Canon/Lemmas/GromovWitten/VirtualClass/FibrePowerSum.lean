/-
The power sums of the branch points of a map with marked fibres.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PowerSum
import Canon.Lemmas.GromovWitten.VirtualClass.FibreBranch

/-!
# Power sums of the branch points

A map of a stable curve whose fibres over three points are the marked points has the same branch
points as every function with simple poles that is its coordinate off the poles, but for a multiset
that depends on the three points only.

## Main results

* `GromovWitten.HasMarkPoles.branchDivisor_congr_off`: the values at the poles do not matter.
* `GromovWitten.FixedMaps.StableMap.IsFibreMap.powerSum_branchPoints`.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

namespace HasMarkPoles

variable {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ} {f f' : C.carrier → ℂ}
  (hf : HasMarkPoles C μ u f) (hf' : HasMarkPoles C μ u f')
  (h : ∀ x, (∀ i, u i ≠ 0 → C.mark i ≠ x) → f' x = f x)
include hf hf' h

/-- The part of a component does not depend on the values at the poles. -/
theorem componentBranch_congr (x : C.carrier) :
    componentBranch C u f' x = componentBranch C u f x := by
  have hoff : ∀ y ∉ poles C u, f' y = f y := fun y hy =>
    h y fun i hi he => hy (mem_poles.2 ⟨i, hi, he⟩)
  have hord : ∀ y ∉ poles C u, RiemannSurface.order (fun z => f' z - f' y) y =
      RiemannSurface.order (fun z => f z - f y) y := fun y hy => by
    have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
    refine meromorphicOrderAt_congr (nhdsWithin_le_nhds ?_)
    filter_upwards [hc ((poles C u).finite_toSet.isClosed.isOpen_compl.mem_nhds hy)] with w hw
    rw [comp_apply, comp_apply, hoff _ hw, hoff y hy]
  have htop : RiemannSurface.order (fun z => f' z - f' x) x = ⊤ ↔
      RiemannSurface.order (fun z => f z - f x) x = ⊤ := by
    by_cases hx : x ∈ poles C u
    · rw [order_sub_apply_of_neg (hf.order_neg x hx), order_sub_apply_of_neg (hf'.order_neg x hx)]
      exact iff_of_false (hf'.order_neg x hx).ne_top (hf.order_neg x hx).ne_top
    · rw [hord x hx]
  unfold componentBranch
  by_cases ht : RiemannSurface.order (fun z => f z - f x) x = ⊤
  · rw [if_pos ht, if_pos (htop.2 ht), hoff x (apply_eq_of_order_eq_top
      hf.mdifferentiableAt_of_notMem hf.order_neg ht mem_connectedComponent).1]
  · rw [if_neg ht, if_neg (htop.not.2 ht)]
    refine finsum_mem_congr rfl fun y _ => ?_
    by_cases hy : y ∈ poles C u
    · have h0 {k : C.carrier → ℂ} (hk : HasMarkPoles C μ u k) : branchWeight C u k y = 0 := by
        rw [branchWeight, ramification_eq_zero (hk.order_neg y hy), if_neg fun hs =>
          disjoint_left.1 disjoint_finiteSpecial_poles hs (Finset.mem_coe.2 hy)]
      rw [h0 hf, h0 hf', Multiset.replicate_zero, Multiset.replicate_zero]
    · rw [branchWeight, branchWeight, ramification, ramification, hord y hy, hoff y hy]

/-- **The branch divisor** does not depend on the values at the poles. -/
theorem branchDivisor_congr_off (Q : Fin n → Polynomial ℂ) :
    branchDivisor C Q u f' = branchDivisor C Q u f := by
  unfold branchDivisor
  simp only [hf.componentBranch_congr hf' h]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [h _ fun j hj he => hj (C.injective_mark he ▸ (Finset.mem_filter.1 hi).2)]

end HasMarkPoles

namespace FixedMaps.StableMap

variable {d : ℕ}

/-- The number of the fibre to which a marked point belongs. -/
def fibreIndex (j : Fin (0 + 3 * d)) : Fin 3 :=
  (finProdFinEquiv.symm (Fin.cast (zero_add _) j)).1

namespace IsFibreMap

variable {C : StableNodalCurve g (0 + 3 * d)} {q : Fin 3 → OnePoint ℂ} {φ : C.carrier → OnePoint ℂ}
  (h : IsFibreMap C q φ)
include h

/-- The values at the marked points. -/
theorem apply_mark (j : Fin (0 + 3 * d)) : φ (C.mark j) = q (fibreIndex j) := by
  refine (h.preimage_eq _).ge ⟨(finProdFinEquiv.symm (Fin.cast (zero_add _) j)).2, ?_⟩
  refine congrArg C.mark (Fin.ext ?_)
  simp [fibreIndex, Nat.mod_add_div]

open scoped Classical in
/-- The power sums of the branch points, in terms of a function with simple poles. -/
theorem powerSum_branchPoints {i : Fin 3} (hq : q i = ∞) {s : Fin (0 + 3 * d) → ℂ}
    (hs : ∀ j, s j = 0 ↔ φ (C.mark j) ≠ ∞) {f : C.carrier → ℂ}
    (hf : HasMarkPoles C (fun _ => 1) s f)
    (hoff : ∀ x, φ x ≠ ∞ → f x = coordinate (φ x)) (m : ℕ) :
    powerSum m ((branchPoints (unmarked C) φ).map coordinate) =
      powerSum m (branchDivisor C (fun _ => Polynomial.X) s f) -
        2 * ∑ j : Fin (0 + 3 * d) with q (fibreIndex j) ≠ ∞, coordinate (q (fibreIndex j)) ^ m := by
  have h1 := (h.hasMarkPoles hq hs).branchDivisor_congr_off hf (fun x hx => hoff x fun h' => ?_)
    fun _ => Polynomial.X
  · have h2 : ∀ j, s j = 0 ↔ q (fibreIndex j) ≠ ∞ := fun j => by rw [hs, h.apply_mark]
    simp only [h1, h.branchDivisor_eq hq hs, map_add, map_nsmul, map_sum, h2, h.apply_mark,
      powerSum_apply, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat,
      add_sub_cancel_right]
  · obtain ⟨j, rfl⟩ := (h.preimage_eq i).le (h'.trans hq.symm)
    exact hx _ (fun h0 => (hs _).1 h0 h') rfl

end IsFibreMap

end FixedMaps.StableMap

end GromovWitten
