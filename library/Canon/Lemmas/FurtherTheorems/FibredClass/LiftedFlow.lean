/-
Flows at unit speed over the circle, on the universal covering.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Homotopy.Lifting

/-!
# Flows at unit speed over the circle, on the universal covering

Let a map to the circle turn at unit speed along a flow.  On a simply connected covering the flow
lifts to a flow that commutes with the deck transformations and raises the real lift of the map at
unit speed.  So the covering is the product of the line and a level of the lift, and the levels are
simply connected.

## Main results

* `FurtherTheorems.FibredClass.exists_flow_lift`
* `FurtherTheorems.FibredClass.simplyConnectedSpace_level`
* `FurtherTheorems.FibredClass.simplyConnectedSpace_connectedComponent_levels`
-/

open Set Topology
open scoped ContinuousMap Real

namespace FurtherTheorems.FibredClass

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] [SimplyConnectedSpace Y]

/-- On a simply connected covering a flow lifts to a flow that commutes with the deck
transformations, and if a map to the circle turns at unit speed along the flow, then its real lift
rises at unit speed. -/
theorem exists_flow_lift [LocallyPathConnectedSpace Y] {p : C(Y, N)} (hp : IsCoveringMap p)
    {f : C(N, Circle)} {Θ : ℝ → N → N} (hΘ : Continuous fun q : ℝ × N => Θ q.1 q.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) {L : C(Y, ℝ)}
    (hL : ∀ y, Circle.exp (2 * π * L y) = f (p y)) :
    ∃ Φ : Flow ℝ Y, (∀ t y, p (Φ t y) = Θ t (p y)) ∧ (∀ t y, L (Φ t y) = L y + t) ∧
      ∀ g : Y ≃ₜ Y, (∀ y, p (g y) = p y) → ∀ t y, Φ t (g y) = g (Φ t y) := by
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have : SimplyConnectedSpace (ℝ × Y) := SimplyConnectedSpace.prod
  obtain ⟨y₀⟩ : Nonempty Y := PathConnectedSpace.nonempty
  let θ : C(ℝ × Y, N) := ⟨fun q => Θ q.1 (p q.2),
    hΘ.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  obtain ⟨Φ, ⟨hΦ₀, hΦp⟩, -⟩ := hp.existsUnique_continuousMap_lifts θ (0, y₀) y₀ (hΘ0 _).symm
  replace hΦp : ∀ t y, p (Φ (t, y)) = Θ t (p y) := fun t y => congrFun hΦp (t, y)
  have h0 : ∀ y, Φ (0, y) = y := congrFun (hp.eq_of_comp_eq
    (Φ.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
    (funext fun y => (hΦp 0 y).trans (hΘ0 _)) y₀ hΦ₀)
  -- two lifts of an orbit with one starting point agree
  have huniq : ∀ c c' : ℝ → Y, Continuous c → Continuous c' → (∀ t, p (c t) = p (c' t)) →
      c 0 = c' 0 → ∀ t, c t = c' t := fun c c' hc hc' h h0 =>
    congrFun (hp.eq_of_comp_eq hc hc' (funext h) 0 h0)
  have hadd : ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y)) := fun s t y =>
    huniq (fun r => Φ (r + t, y)) (fun r => Φ (r, Φ (t, y))) (by fun_prop) (by fun_prop)
      (fun r => by simp only [hΦp, hΘadd]) (by rw [zero_add, h0]) s
  refine ⟨⟨fun t y => Φ (t, y), Φ.continuous, hadd, h0⟩, hΦp, fun t y => ?_, fun g hg t y =>
    huniq (fun t => Φ (t, g y)) (fun t => g (Φ (t, y))) (by fun_prop) (by fun_prop)
      (fun t => by rw [hg, hΦp, hΦp, hg]) (by rw [h0, h0]) t⟩
  have h1 : (fun t => 2 * π * L (Φ (t, y))) = fun t => 2 * π * (L y + t) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => by
      simp only [Function.comp_apply]
      rw [hL, hΦp, hΘf, ← hL, ← Circle.exp_add, ← mul_add]) 0 (by rw [h0, add_zero])
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (congrFun h1 t)

section Level

variable {L : C(Y, ℝ)} {Φ : Flow ℝ Y}

omit [SimplyConnectedSpace Y] in
/-- The flow retracts the space onto each level of a function that rises at unit speed. -/
theorem exists_retraction_level (hL : ∀ t y, L (Φ t y) = L y + t) (a : ℝ) :
    ∃ r : C(Y, ↥(L ⁻¹' {a})), (∀ y, (r y : Y) = Φ (a - L y) y) ∧
      Function.LeftInverse r Subtype.val :=
  ⟨⟨fun y => ⟨Φ (a - L y) y, by rw [mem_preimage, hL, add_sub_cancel, mem_singleton_iff]⟩,
    by fun_prop⟩, fun _ => rfl, fun y => Subtype.ext (by
      show Φ (a - L y) y = y
      rw [y.2, sub_self, Φ.map_zero_apply])⟩

/-- The levels of a function that rises at unit speed along a flow of a simply connected space are
simply connected. -/
theorem simplyConnectedSpace_level (hL : ∀ t y, L (Φ t y) = L y + t) (a : ℝ) :
    SimplyConnectedSpace ↥(L ⁻¹' {a}) := by
  obtain ⟨r, hr, hri⟩ := exists_retraction_level hL a
  let e : ↥(L ⁻¹' {a}) ≃ₕ Y :=
    { toFun := ⟨Subtype.val, continuous_subtype_val⟩
      invFun := r
      left_inv := by
        convert ContinuousMap.Homotopic.refl _
        exact ContinuousMap.ext fun y => (hri y).symm
      right_inv := ⟨{
        toFun := fun q => Φ ((1 - q.1) * (a - L q.2)) q.2
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by simp [hr]
        map_one_left := fun y => by simp }⟩ }
  exact e.simplyConnectedSpace

/-- The components of the integer levels of a function that rises at unit speed along a flow of a
simply connected space are simply connected. -/
theorem simplyConnectedSpace_connectedComponent_levels (hL : ∀ t y, L (Φ t y) = L y + t)
    {E : Type*} [TopologicalSpace E] {i : E → Y} (hi : IsEmbedding i)
    (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ)) (x : E) :
    SimplyConnectedSpace (connectedComponent x) := by
  obtain ⟨a, ha⟩ := hiL.subset (mem_range_self x)
  have h1 := simplyConnectedSpace_level hL a
  have h2 : i '' connectedComponent x = L ⁻¹' {(a : ℝ)} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (isPreconnected_connectedComponent.constant_of_mapsTo
        (image_univ ▸ IsDiscrete.univ.image Int.isClosedEmbedding_coe_real.isInducing)
        (L.continuous.comp hi.continuous).continuousOn (fun y _ => hiL.subset (mem_range_self y))
        hy mem_connectedComponent).trans ha.symm
    · obtain ⟨y, rfl⟩ : y ∈ range i := hiL ▸ ⟨a, hy.symm⟩
      have h3 : IsPreconnected (i ⁻¹' (L ⁻¹' {(a : ℝ)})) := by
        rw [← hi.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
        · exact isPreconnected_iff_preconnectedSpace.2 inferInstance
        · rw [hiL]
          exact preimage_mono (singleton_subset_iff.2 ⟨a, rfl⟩)
      exact mem_image_of_mem i (h3.subset_connectedComponent ha.symm hy)
  rw [← h2] at h1
  exact (hi.homeomorphImage _).toHomotopyEquiv.simplyConnectedSpace

end Level

end FurtherTheorems.FibredClass
