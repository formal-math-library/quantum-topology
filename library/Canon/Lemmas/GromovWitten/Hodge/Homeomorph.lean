/-
The topology of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.Hodge.ChartLimit
import Canon.Lemmas.GromovWitten.Hodge.Total
import Canon.FurtherNotions.HodgeBundle

/-!
# The topology of the Hodge bundle

The topology of the total space of the Hodge bundle by converging pairs of curves and differentials
is the one given by the frames of the curve bundle of regular differentials.

## Main definitions

* `GromovWitten.hodgeBundleHomeomorph`: the homeomorphism.

## Main results

* `GromovWitten.hodgeBundleHomeomorph_smul`, `GromovWitten.proj_hodgeBundleHomeomorph`.
-/

open Filter Set Topology StableMappingClass.Moduli StableNodalCurve

noncomputable section

namespace GromovWitten

variable (g n : ℕ)

/-- **Converging pairs** of curves and differentials: the curves converge by maps, and by these maps
the differentials. -/
theorem converges_iff {g n : ℕ} {C : StableNodalCurve g n} {θ : RiemannSurface.regularOneForms C.node}
    {D : ℕ → StableNodalCurve g n} {η : ∀ k, RiemannSurface.regularOneForms (D k).node} :
    HodgeBundle.Converges C θ D η ↔ ∃ h, IsNearLimit C D h ∧ RiemannSurface.TendsToForm atTop h
      (range (specialPoint C)) (fun k => (η k).1) θ.1 := by
  refine exists_congr fun h => and_congr_right fun H => ?_
  have H' : IsNearLimit C D h := H
  rw [RiemannSurface.tendsToForm_iff_exists_charts H'.isCurveLimit, range_specialPoint]

/-- **The total space of the Hodge bundle** is that of the curve bundle of regular differentials. -/
def hodgeBundleHomeomorph : HodgeBundle g n ≃ₜ (hodgeBundle g n).Total where
  toFun := Quot.lift (fun p => Quotient.mk _ p) fun _ _ h => Quotient.sound h
  invFun := Quot.lift (fun p => HodgeBundle.mk p.1 p.2) fun _ _ h => Quot.sound h
  left_inv := by
    rintro ⟨p⟩
    rfl
  right_inv := by
    rintro ⟨p⟩
    rfl
  continuous_toFun := continuous_def.2 fun S hS _ _ hC _ _ h => by
    obtain ⟨_, hD, hη⟩ := converges_iff.1 h
    exact Tendsto.eventually_mem (s := S) (hD.tendsto_total_mk hη) (hS.mem_nhds hC)
  continuous_invFun := CurveBundle.Total.continuous_iff.2 fun C F hN => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun x p hx => tendsto_nhds.2 fun S hS hpS => ?_
    have h1 := (continuous_subtype_val.tendsto p).comp hx
    obtain ⟨h, H⟩ := exists_isModelLimit hN p.2.1.2 h1.fst_nhds
    exact hS _ _ hpS _ _ (converges_iff.2
      ⟨h, H.isNearlyWithinBy, tendsToForm_hodgeFrame H p.2.1.1 h1.snd_nhds⟩)

variable {g n}

/-- The homeomorphism is compatible with the scalars. -/
theorem hodgeBundleHomeomorph_smul (a : ℂ) (x : HodgeBundle g n) :
    hodgeBundleHomeomorph g n (a • x) = a • hodgeBundleHomeomorph g n x := by
  obtain ⟨p⟩ := x
  rfl

/-- The homeomorphism is compatible with the projections. -/
theorem proj_hodgeBundleHomeomorph (x : HodgeBundle g n) :
    (hodgeBundleHomeomorph g n x).proj = HodgeBundle.proj g n x := by
  obtain ⟨p⟩ := x
  rfl

end GromovWitten
