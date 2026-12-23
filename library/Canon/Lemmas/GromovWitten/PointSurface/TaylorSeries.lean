/-
Taylor series of functions on a Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Taylor series on a Riemann surface

The Taylor series of the functions that are holomorphic near a point of a Riemann surface, in the
coordinate of the chart there, are compatible with products and sums.  They show the order.

## Main definitions

* `GromovWitten.taylorAt x F`: the Taylor series of `F` at `x`.

## Main results

* `GromovWitten.natCast_le_order_iff`: the order is that of the Taylor series.
-/

open Filter TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold Topology PowerSeries

noncomputable section

namespace GromovWitten

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {x : S} {F G : S → ℂ}

/-- The Taylor series of a function at a point of a Riemann surface, in the coordinate of the chart
there. -/
def taylorAt (x : S) (F : S → ℂ) : ℂ⟦X⟧ :=
  taylorSeries fun s => F ((chartAt ℂ x).symm (chartAt ℂ x x + s))

/-- The constant term is the value. -/
@[simp]
theorem constantCoeff_taylorAt : PowerSeries.constantCoeff (taylorAt x F) = F x := by
  simp [taylorAt]

/-- The Taylor series of a constant. -/
theorem taylorAt_const (c : ℂ) : taylorAt x (fun _ => c) = PowerSeries.C c :=
  taylorSeries_const c

/-- Functions that agree near the point have one Taylor series. -/
theorem taylorAt_congr (h : F =ᶠ[𝓝 x] G) : taylorAt x F = taylorAt x G := by
  refine taylorSeries_congr ?_
  have h1 : Tendsto (fun s => (chartAt ℂ x).symm (chartAt ℂ x x + s)) (𝓝 0) (𝓝 x) := by
    have := ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).comp_of_eq
      (f := fun s => chartAt ℂ x x + s) (x := 0) (by fun_prop) (add_zero _)
    simpa [ContinuousAt, Function.comp_def] using this
  exact h1.eventually h

variable [RiemannSurface S]

/-- A function that is holomorphic near a point is analytic in the coordinate. -/
theorem analyticAt_add_chart (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) :
    AnalyticAt ℂ (fun s => F ((chartAt ℂ x).symm (chartAt ℂ x x + s))) 0 :=
  (analyticAt_chart (mem_chart_source ℂ x) hF).comp_of_eq (by fun_prop) (add_zero _)

/-- The Taylor series of a product. -/
theorem taylorAt_mul (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y)
    (hG : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    taylorAt x (F * G) = taylorAt x F * taylorAt x G :=
  taylorSeries_mul (analyticAt_add_chart hF) (analyticAt_add_chart hG)

/-- The Taylor series of a sum. -/
theorem taylorAt_add (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y)
    (hG : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    taylorAt x (F + G) = taylorAt x F + taylorAt x G :=
  taylorSeries_add (analyticAt_add_chart hF) (analyticAt_add_chart hG)

/-- **The order of a function is that of its Taylor series.** -/
theorem natCast_le_order_iff (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ RiemannSurface.order F x ↔ PowerSeries.X ^ n ∣ taylorAt x F := by
  have h := analyticAt_chart (mem_chart_source ℂ x) hF
  have h1 : RiemannSurface.order F x = _ := h.meromorphicOrderAt_eq
  have h2 (i) : PowerSeries.coeff i (taylorAt x F) =
      iteratedDeriv i (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) / i.factorial := by
    have := congrFun (iteratedDeriv_comp_const_add i (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) 0
    rw [add_zero] at this
    rw [taylorAt, taylorSeries, PowerSeries.coeff_mk, ← this]
    rfl
  rw [h1, show ((n : ℤ) : WithTop ℤ) = ENat.map Nat.cast (n : ℕ∞) from rfl,
    PowerSeries.X_pow_dvd_iff]
  refine (WithTop.map_le_iff _ Nat.cast_le).trans
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).trans (forall₂_congr fun i _ => ?_))
  rw [h2, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 i.factorial_ne_zero)]

/-- A function vanishes near a point if its Taylor series there does. -/
theorem taylorAt_eq_zero_iff (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) :
    taylorAt x F = 0 ↔ RiemannSurface.order F x = ⊤ := by
  refine ⟨fun h => ?_, fun h => PowerSeries.ext fun n => ?_⟩
  · refine WithTop.eq_top_iff_forall_ge.2 fun k => (WithTop.coe_le_coe.2 k.self_le_toNat).trans ?_
    exact (natCast_le_order_iff hF _).2 (h ▸ dvd_zero _)
  · exact PowerSeries.X_pow_dvd_iff.1 ((natCast_le_order_iff hF (n + 1)).1 (h ▸ le_top)) n
      n.lt_succ_self

/-- A function that divides another one at a point has at most its order there. -/
theorem order_le_order (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y)
    (hG : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (h : taylorAt x F ∣ taylorAt x G) :
    RiemannSurface.order F x ≤ RiemannSurface.order G x := by
  cases h1 : RiemannSurface.order F x with
  | top =>
    rw [← taylorAt_eq_zero_iff hF] at h1
    exact ((taylorAt_eq_zero_iff hG).1 (zero_dvd_iff.1 (h1 ▸ h))).ge
  | coe k =>
    have h2 := (natCast_le_order_iff hF 0).2 (by simp)
    rw [h1] at h2
    lift k to ℕ using WithTop.coe_le_coe.1 h2
    exact (natCast_le_order_iff hG k).2 (((natCast_le_order_iff hF k).1 h1.ge).trans h)

end GromovWitten
