/-
The right logarithmic derivative of a smooth loop.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Analysis.SobolevCircle.ValuedRegularity

/-!
# Smooth loops

The right logarithmic derivative of a loop of class `H^s` is a connection of class `H^(s-1)`, in
general a distribution, and is defined by the chain rule with the smooth functions on the group. On
a smooth loop it is the function `γ' γ⁻¹`, the derivative moved to the Lie algebra by right
translation.

## Main results

* `LieGroup.SobolevLoop.rightLogDeriv_of_contMDiff`: the derivative of a smooth loop.
-/

open Function SobolevCircle
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℝ E] in
/-- The chain rule for a curve that is moved to the unit by right translation. -/
theorem deriv_comp_eq_rightDifferential {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : G → V}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) (t : ℝ) :
    deriv (fun u => f (c u)) t =
      rightDifferential (E := E) f (c t)
        (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => c u * (c t)⁻¹) t (1 : ℝ)) := by
  have h1 : c t * (c t)⁻¹ = 1 := mul_inv_cancel _
  have hcur : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => c u * (c t)⁻¹) t :=
    (hc.mul contMDiff_const t).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) (fun g : G => f (g * c t)) (c t * (c t)⁻¹) :=
    ((hf.comp (contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := c t))) _).mdifferentiableAt
      (by simp)
  have hfac : (fun u => f (c u)) = (fun g : G => f (g * c t)) ∘ fun u => c u * (c t)⁻¹ :=
    funext fun u => by simp
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, hfac, mfderiv_comp t hg hcur,
    rightDifferential]
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun g : G => f (g * c t)) (c t * (c t)⁻¹) _ = _
  rw [h1]
  rfl

/-- **The right logarithmic derivative of a smooth loop `c` is the function `c' c⁻¹`**: at each time
`t` the velocity at `t` of the curve `u ↦ c u (c t)⁻¹` through the unit. -/
theorem SobolevLoop.rightLogDeriv_of_contMDiff {γ : SobolevLoop E G s} {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hγ : ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t) :
    ∃ A : LoopAlgebra E s, γ.rightLogDeriv = Vec.incl (sub_le_self s zero_le_one) A ∧
      ∀ t : ℝ, Vec.vals hs.out A (t : AddCircle (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => c u * (c t)⁻¹) t (1 : ℝ) := by
  have hper : Periodic c 1 := fun t => by
    rw [← hγ, ← hγ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let v : ℝ → E := fun t => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => c u * (c t)⁻¹) t (1 : ℝ)
  -- the velocity depends smoothly on the time
  obtain ⟨hv, hvp⟩ : ContDiff ℝ ∞ v ∧ Periodic v 1 := by
    obtain ⟨n, ι, 𝔤, e, hι, -, -, -, hsm, -, he, -⟩ := exists_unitary_lieAlgebra (E := E) (G := G)
    let Q : Matrix (Fin n) (Fin n) ℂ →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)
    have hD : ContDiff ℝ ∞ fun t => ι (c t) := contMDiff_iff_contDiff.1 (hsm.comp hc)
    have hD' : ContDiff ℝ ∞ fun t => ι (c t)⁻¹ := contMDiff_iff_contDiff.1 (hsm.comp hc.inv)
    have hvQ : v = fun t => Q (deriv (fun u => ι (c u)) t * ι (c t)⁻¹) := funext fun t => by
      have h2 : deriv (fun u => ι (c u)) t = repDeriv (E := E) ι (v t) * ι (c t) := by
        rw [deriv_comp_eq_rightDifferential hc hsm t]
        exact (DFunLike.congr_fun (rightDifferential_comp_rep (E := E) (F := id) hι contDiff_id
          (c t)) (v t)).trans (by simp)
      rw [h2, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, ← he]
      simp [Q, WittenVolume.proj_apply]
    rw [hvQ]
    refine ⟨Q.contDiff.comp ((contDiff_infty_iff_deriv.1 hD).2.mul hD'), fun t => ?_⟩
    have h1 : deriv (fun u => ι (c u)) (t + 1) = deriv (fun u => ι (c u)) t := by
      rw [← deriv_comp_add_const]
      simp only [hper _]
    simp only [h1, hper t]
  obtain ⟨A, hA⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := s) hv hvp hs.out
  refine ⟨A, (existsUnique_isRightLogDeriv γ).unique (existsUnique_isRightLogDeriv γ).choose_spec.1
    fun V _ _ _ f hf => ?_, hA⟩
  set h1 := LoopGauge.abs_sub_one_le hs.out
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨r, hr, hsr, hr1⟩ : ∃ r, 1 / 2 < r ∧ s ≤ r ∧ s ≤ r - 1 :=
    ⟨s + 1, by linarith [hs.out], by linarith, by linarith⟩
  have hfc : ContDiff ℝ ∞ fun t => f (c t) := contMDiff_iff_contDiff.1 (hf.comp hc)
  obtain ⟨w, hw⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := r) hfc (fun t => by simp [hper t]) hr
  have hcomp : γ.comp f hf = Vec.incl hsr w :=
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => QuotientAddGroup.induction_on x fun t => by
      rw [Vec.vals_incl hs.out hr, hw, SobolevLoop.vals_comp, hγ]
  rw [← Vec.incl_bilin _ hs.out h1 (LoopGauge.abs_self_le hs.out) hts, hcomp, Vec.deriv_incl,
    ← Vec.incl_incl hts hr1]
  refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x =>
    QuotientAddGroup.induction_on x fun t => ?_)
  have hr1' : 1 / 2 < r - 1 := lt_of_lt_of_le hs.out hr1
  have hd : HasDerivAt (fun z : ℝ => Vec.vals hr w (z : AddCircle (1 : ℝ)))
      (Vec.vals hr1' (Vec.deriv (1 : ℝ) w) (t : AddCircle (1 : ℝ))) t :=
    Vec.hasDerivAt_vals (T := (1 : ℝ)) hr1' hr w t
  have hw' : (fun u : ℝ => Vec.vals hr w (u : AddCircle (1 : ℝ))) = fun u => f (c u) := funext hw
  rw [Vec.vals_incl hs.out hr1', ← hd.deriv, hw', Vec.vals_bilin _ _ _ hs.out,
    SobolevLoop.vals_comp, hA, ContinuousLinearMap.id_apply, hγ,
    deriv_comp_eq_rightDifferential hc hf t]

end LieGroup
