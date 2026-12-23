/-
A real lift of the solid angle on finitely many curves that do not link the knot.
-/
import Canon.Lemmas.Knot.LinkingPotential
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.TietzeExtension

/-!
# The solid angle on unlinked curves

If finitely many disjoint simple closed curves all have Gauss linking integral `0` with a closed
curve `C`, the solid angle of `C` has a continuous real lift on their union.

## Main results

* `Knot.exists_continuous_lift_solidAngleAt_of_linkingIntegral_eq_zero`: the lift, extended to the
  whole space.
-/

open scoped Topology
open Set

namespace Knot

/-- A periodic continuous function on the line gives a continuous function on the circle. -/
theorem _root_.Function.Periodic.continuous_lift {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {p : ℝ} (h : Function.Periodic f p) (hf : Continuous f) :
    Continuous (h.lift : AddCircle p → X) :=
  hf.quotient_liftOn' _

/-- On finitely many disjoint simple closed curves with linking integral `0` with `C`, the solid
angle of `C` is the class of a continuous real function. -/
theorem exists_continuous_lift_solidAngleAt_of_linkingIntegral_eq_zero {m : ℕ}
    {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ j, ContDiff ℝ 1 (γ j)) (hper : ∀ j, Function.Periodic (γ j) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ j u t, C u ≠ γ j t) (hlk : ∀ j, linkingIntegral C (γ j) = 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous Φ ∧
      ∀ j t, (Φ (γ j t) : AddCircle (4 * Real.pi)) = solidAngleAt C (γ j t) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  choose F hF hFΩ hFper using fun j =>
    exists_lift_solidAngleAt_of_periodic hC hp (hγ j) (hper j) (hne j)
  choose c hc using fun j => QuotientAddGroup.mk_surjective (solidAngleAt C (γ j 0))
  have hG : ∀ j, Function.Periodic (fun v => F j v + c j) (2 * Real.pi) := fun j v => by
    have := hFper j v
    rw [hlk j] at this
    show F j (v + 2 * Real.pi) + c j = F j v + c j
    linarith
  let e : Fin m × AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) :=
    fun z => (hper z.1).lift z.2
  let g : Fin m × AddCircle (2 * Real.pi) → ℝ := fun z => (hG z.1).lift z.2
  have hec : Continuous e :=
    continuous_prod_of_discrete_left.2 fun j => (hper j).continuous_lift (hγ j).continuous
  have hgc : Continuous g :=
    continuous_prod_of_discrete_left.2 fun j => (hG j).continuous_lift ((hF j).add continuous_const)
  have hei : Function.Injective e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨rfl, k, hk⟩ := hinj i j s t h
    refine Prod.ext rfl (sub_eq_zero.1 ?_)
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul, hk]⟩
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_extension' (hec.isClosedEmbedding hei) ⟨g, hgc⟩
  refine ⟨Φ, Φ.continuous, fun j t => ?_⟩
  have h1 : Φ (γ j t) = F j t + c j := congrFun hΦ (j, (t : AddCircle (2 * Real.pi)))
  rw [h1, AddCircle.coe_add, hFΩ, hc, add_assoc, neg_add_cancel, add_zero]

end Knot
