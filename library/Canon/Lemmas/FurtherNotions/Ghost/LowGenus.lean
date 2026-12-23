/-
The holomorphic one-forms of a sphere and of a torus with a point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Curves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Periods

/-!
# Holomorphic one-forms in low genus

A sphere has no holomorphic one-forms, and on a torus the invariant form is `(1 + O(u)) du` in the
coordinate `u` at the further point of `torusCurve`.

## Main results

* `FurtherNotions.Ghost.eq_zero_of_isCupLagrangian_bot`: the sphere.
* `FurtherNotions.Ghost.exists_isFormExpansion_differential`: the torus.
-/

open BordismB FarTopology.ConformalBlocks FarTopology.PlumbedTorus HahnSeries
open scoped Topology

noncomputable section

namespace FurtherNotions.Ghost

/-- Where the trivial subgroup is Lagrangian, as on a sphere, the only holomorphic one-form is
zero. -/
theorem eq_zero_of_isCupLagrangian_bot {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) (hL : S.IsCupLagrangian ⊥) {η : CovectorField S.carrier}
    (hη : letI := C.chartedSpace; η ∈ holomorphicForms S.carrier) : η = 0 := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  exact eq_zero_of_hasZeroPeriods_compl C hL Set.finite_empty hη
    (hasZeroPeriods_of_span C.hasRegularCharts C.contMDiffOn_chart hη (a := ![]) (γ := ![])
      (by simp) (fun i => i.elim0) (fun i => i.elim0) _)

/-- The invariant form of the torus in the coordinate at its point starts with the value `1`. -/
theorem exists_isFormExpansion_differential (k : ℤ) : ∃ d : LaurentSeries ℂ,
    IsFormExpansion (differential k) (midChart k) d ∧ d.coeff 0 = 1 := by
  have hf : AnalyticAt ℂ (fun u : ℂ => (1 + u)⁻¹) 0 :=
    (analyticAt_const.add analyticAt_id).inv (by simp)
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hf
  refine ⟨d, ⟨_, hd, ?_⟩, ?_⟩
  · have h0 := midChart_spec (k := k)
    have hsymm : (midChart k).symm 0 = SphereTorus.midPoint := by
      rw [← h0.2.2, (midChart k).left_inv h0.2.1]
    rw [hsymm]
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [(midChart k).open_source.mem_nhds h0.2.1] with y hy v
    have hy' : y ∈ (torusChart k !₂[1 / 2, 0]).source := hy.1
    have h1 : coordinateDifferential (midChart k) y v =
        Complex.exp (torusChart k !₂[1 / 2, 0] y) * differential k y v := by
      rw [differential_eq hy']
      refine (coordinateDifferential_comp (mdifferentiableAt_torusChart hy')
        (g := fun z => Complex.exp z + -1) (by fun_prop) (.of_forall fun _ => rfl) v).trans ?_
      simp
    have h2 : 1 + midChart k y = Complex.exp (torusChart k !₂[1 / 2, 0] y) := by
      show 1 + (Complex.exp (torusChart k !₂[1 / 2, 0] y) + -1) = _
      ring
    rw [h1, h2, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  · have h1 := hd.mul_series ((LaurentSeries.isExpansionAtZero_monomial 0 1).add_series
      (LaurentSeries.isExpansionAtZero_monomial 1 1))
    have hne : ∀ᶠ u : ℂ in 𝓝[≠] 0, 1 + u ≠ 0 := mem_nhdsWithin_of_mem_nhds
      ((continuous_const.add continuous_id).continuousAt.eventually_ne (by simp))
    have h2 := (h1.of_eventuallyEq (G := fun u => 1 * u ^ (0 : ℤ)) (hne.mono fun u hu => by
      simp [inv_mul_cancel₀ hu])).eq_series (LaurentSeries.isExpansionAtZero_monomial 0 1)
    have h3 := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) h2
    rw [mul_add] at h3
    simpa [HahnSeries.coeff_mul_single, hd0] using h3

end FurtherNotions.Ghost

end
