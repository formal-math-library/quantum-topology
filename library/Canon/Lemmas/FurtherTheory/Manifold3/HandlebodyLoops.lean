/-
The boundary of a handlebody carries a loop of infinite order.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.DiscCone

/-!
# Loops on the boundary of a handlebody

A circle around the first hole of the disc, on the top of the standard handlebody, winds once around
the axis of the hole.

## Main results

* `FurtherTheory.exists_loop_of_handlebody`.
-/

open Set Topology TopManifold Manifold3

namespace FurtherTheory

/-- A loop whose image in the circle is the standard loop has infinite order. -/
theorem not_isOfFinOrder_of_circle {X : Type*} [TopologicalSpace X] (r : C(X, Circle))
    (ℓ : C(Circle, X)) (h : ∀ z, r (ℓ z) = z) :
    ¬ IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Circle.loop 0 1).map ℓ.continuous))) := fun hord => by
  have hmap := (FundamentalGroup.mapOfEq r (h (Circle.exp 0))).isOfFinOrder hord
  have hval : FundamentalGroup.mapOfEq r (h (Circle.exp 0)) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).map ℓ.continuous))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp [h]
  rw [hval] at hmap
  have h1 := (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom.isOfFinOrder hmap
  rw [MulEquiv.coe_toMonoidHom, Circle.fundamentalGroupEquiv_loop] at h1
  exact not_isOfFinOrder_of_isMulTorsionFree (by decide) h1

/-- **The boundary of a handlebody of positive genus carries a loop of infinite order.** -/
theorem exists_loop_of_handlebody {M : Type*} [TopologicalSpace M] {g : ℕ}
    (e : M ≃ₜ handlebody (g + 1)) (x : boundary 3 M) :
    ∃ y ∈ connectedComponent x, ∃ γ : FundamentalGroup (boundary 3 M) y,
      ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ) := by
  have hbd (m : M) : m ∈ boundary 3 M ↔ (e m : ℂ × ℝ) ∈ frontier (handlebody (g + 1)) := by
    rw [← preimage_boundary e, mem_preimage, boundary_handlebody]
    exact Iff.rfl
  have hcl := (isClosed_handlebody (g + 1)).frontier_subset
  have hmem : ∀ p (hp : p ∈ frontier (handlebody (g + 1))), e.symm ⟨p, hcl hp⟩ ∈ boundary 3 M :=
    fun p hp => (hbd _).2 (by rwa [e.apply_symm_apply])
  let f : frontier (handlebody (g + 1)) → boundary 3 M := fun p => ⟨e.symm ⟨p, hcl p.2⟩, hmem p p.2⟩
  have hf : Continuous f := by fun_prop
  have hconn : PreconnectedSpace (boundary 3 M) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isConnected_frontier_handlebody (g + 1)).isPreconnected
    have hs : Function.Surjective f := fun m =>
      ⟨⟨e m, (hbd m).1 m.2⟩, Subtype.ext (e.symm_apply_apply _)⟩
    exact ⟨hs.range_eq ▸ isPreconnected_range hf⟩
  have hne (m : M) : (e m : ℂ × ℝ).1 ≠ 0 := ne_zero_of_mem_discWithHoles g.succ_pos (e m).2.1
  let r : C(M, Circle) := ⟨fun m => Circle.ofNormOne ((e m : ℂ × ℝ).1 / ‖(e m : ℂ × ℝ).1‖) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne m))]),
    Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun m =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne m))) _⟩
  have hfr : ∀ z : Circle, ((z : ℂ) / 2, (1 : ℝ)) ∈ frontier (handlebody (g + 1)) := fun z => by
    rw [frontier_handlebody]
    exact Or.inl ⟨half_circle_mem_discWithHoles _ z, Or.inr rfl⟩
  let ℓ : C(Circle, boundary 3 M) := ⟨fun z => f ⟨((z : ℂ) / 2, 1), hfr z⟩, by fun_prop⟩
  refine ⟨ℓ (Circle.exp 0), ?_, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((Circle.loop 0 1).map ℓ.continuous)), ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · refine not_isOfFinOrder_of_circle r ⟨fun z => (ℓ z).1, by fun_prop⟩ fun z => Circle.ext ?_
    show (e (e.symm _) : ℂ × ℝ).1 / ‖(e (e.symm _) : ℂ × ℝ).1‖ = (z : ℂ)
    rw [e.apply_symm_apply]
    show (z : ℂ) / 2 / ‖(z : ℂ) / 2‖ = z
    rw [norm_div, Circle.norm_coe]
    simp

end FurtherTheory
