/-
The generator of the rotations of an invariant disc.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscDeformations

/-!
# The generator of the rotations of a disc

The circle turns the disc `f(t) = (t^(Qμ), t^(Pμ), 0)` and so acts on the holomorphic sections of
`f^*TX`.  The derivative of this action at `1` is a differential operator.  It acts on the
deformations of the disc, and by characters on the modes of a section.

## Main definitions

* `GromovWitten.TorusKnotBrane.discGenerator`: the derivative of the action.

## Main results

* `GromovWitten.TorusKnotBrane.hasDerivAt_sectionRotation`: it is the derivative.
* `GromovWitten.TorusKnotBrane.discGenerator_mem`: the finite-dimensional spaces that it preserves.
* `GromovWitten.TorusKnotBrane.sectionMode_discGenerator`: the generator on the modes.
-/

open Complex Filter Metric FurtherNotions.TorusKnotBrane Set Topology

noncomputable section

namespace GromovWitten.TorusKnotBrane

variable {P Q μ : ℕ}

/-- The coordinates of a section over the punctured disc are holomorphic. -/
theorem differentiableAt_coord (s : puncturedSections) (i : Fin 3) {z : ℂ}
    (hz : z ∈ puncturedDisc) : DifferentiableAt ℂ (fun w => s.1 w i) z :=
  (differentiableOn_pi.1 s.2.1 i).differentiableAt (isOpen_puncturedDisc.mem_nhds hz)

theorem differentiableOn_generator (P Q μ : ℕ) (s : puncturedSections) : DifferentiableOn ℂ
    (fun z i => I * (discWeight P Q μ i * s.1 z i - z * deriv (fun w => s.1 w i) z))
      puncturedDisc :=
  differentiableOn_pi.2 fun i => (((differentiableOn_pi.1 s.2.1 i).const_mul _).sub
    (differentiableOn_id.mul
      ((differentiableOn_pi.1 s.2.1 i).deriv isOpen_puncturedDisc))).const_mul I

/-- Sections over the punctured disc are determined by their values there. -/
theorem ext_puncturedSections {s s' : puncturedSections}
    (h : ∀ z ∈ puncturedDisc, ∀ i, s.1 z i = s'.1 z i) : s = s' :=
  Subtype.ext (funext fun z => by
    by_cases hz : z ∈ puncturedDisc
    · exact funext (h z hz)
    · rw [s.2.2 z hz, s'.2.2 z hz])

/-- The **generator of the rotations** of the disc of winding `μ`: the derivative at `1` of the
action `sectionRotation` of the circle on the sections. -/
def discGenerator (P Q μ : ℕ) : Module.End ℝ puncturedSections where
  toFun s := sectionOf _ (differentiableOn_generator P Q μ s)
  map_add' s s' := ext_puncturedSections fun z hz i => by
    have h := deriv_fun_add (differentiableAt_coord s i hz) (differentiableAt_coord s' i hz)
    simp only [Submodule.coe_add, Pi.add_apply, sectionOf_apply _ hz, h]
    ring
  map_smul' a s := ext_puncturedSections fun z hz i => by
    have h := deriv_fun_const_smul (a : ℂ) (differentiableAt_coord s i hz)
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, sectionOf_apply _ hz,
      real_smul, ← smul_eq_mul (a : ℂ), h]
    simp only [smul_eq_mul]
    ring

theorem discGenerator_apply (s : puncturedSections) {z : ℂ} (hz : z ∈ puncturedDisc) (i : Fin 3) :
    (discGenerator P Q μ s).1 z i =
      I * (discWeight P Q μ i * s.1 z i - z * deriv (fun w => s.1 w i) z) :=
  congrFun (sectionOf_apply (differentiableOn_generator P Q μ s) hz) i

/-- **The generator is the derivative** of the action of the circle. -/
theorem hasDerivAt_sectionRotation (s : puncturedSections) (z : ℂ) (i : Fin 3) :
    HasDerivAt (fun θ : ℝ => (sectionRotation P Q μ (Circle.exp θ) s).1 z i)
      ((discGenerator P Q μ s).1 z i) 0 := by
  by_cases hz : z ∈ puncturedDisc
  · have h0 (θ : ℝ) : (sectionRotation P Q μ (Circle.exp θ) s).1 z i =
        cexp (θ * I) ^ discWeight P Q μ i * s.1 (cexp (-θ * I) * z) i := by
      refine (rotation_pow_apply P Q μ (Circle.exp θ) _ i).trans ?_
      rw [Circle.coe_exp, ← Circle.exp_neg, Circle.coe_exp, ofReal_neg]
    simp only [h0]
    rw [discGenerator_apply s hz]
    have h1 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
    have h2 : HasDerivAt (fun θ : ℝ => cexp (-θ * I) * z) (-I * z) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.neg).mul_const I).cexp.mul_const z)
    have h3 : cexp (-(0 : ℝ) * I) * z = z := by simp
    have h4 := HasDerivAt.comp (0 : ℝ) (h3.symm ▸ (differentiableAt_coord s i hz).hasDerivAt) h2
    have h5 := HasDerivAt.comp (0 : ℝ) (hasDerivAt_zpow (discWeight P Q μ i) (cexp ((0 : ℝ) * I))
      (.inl (exp_ne_zero _))) h1
    refine (h5.mul h4).congr_deriv ?_
    simp
    ring
  · have h0 (c : Circle) : (sectionRotation P Q μ c s).1 z i = 0 :=
      congrFun ((sectionRotation P Q μ c s).2.2 z hz) i
    simp only [h0, (discGenerator P Q μ s).2.2 z hz]
    exact hasDerivAt_const _ _

/-- **The generator preserves** the finite-dimensional spaces of sections that the circle
preserves. -/
theorem discGenerator_mem (σ : Subrepresentation (sectionRotation P Q μ))
    [FiniteDimensional ℝ σ.toSubmodule] {s : puncturedSections} (hs : s ∈ σ.toSubmodule) :
    discGenerator P Q μ s ∈ σ.toSubmodule := by
  have h1 : Tendsto (fun θ : ℝ => (θ⁻¹ • (sectionRotation P Q μ (Circle.exp θ) s - s)).1) (𝓝[≠] 0)
      (𝓝 (discGenerator P Q μ s).1) := by
    refine tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 fun i => ?_
    refine (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sectionRotation s z i)).congr fun θ => ?_
    rw [slope_def_module, sub_zero, Circle.exp_zero, map_one]
    rfl
  obtain ⟨r, hr, h2⟩ := (σ.toSubmodule.map puncturedSections.subtype).closed_of_finiteDimensional
    |>.mem_of_tendsto h1 (.of_forall fun θ => Submodule.mem_map_of_mem
      (σ.toSubmodule.smul_mem _ (σ.toSubmodule.sub_mem (σ.apply_mem_toSubmodule _ hs) hs)))
  exact Subtype.ext h2 ▸ hr

/-- The generator on the modes of a section. -/
theorem sectionMode_discGenerator (s : puncturedSections) (i : Fin 3) (k : ℤ) :
    sectionMode P Q μ i k (discGenerator P Q μ s) = -(k * I) * sectionMode P Q μ i k s := by
  set n := -(k + discWeight P Q μ i)
  set g : ℂ → ℂ := fun t => t ^ n * s.1 t i
  have hR : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hz {t : ℂ} (ht : t ∈ sphere (0 : ℂ) (1 / 2)) : t ≠ 0 ∧ t ∈ puncturedDisc := by
    rw [mem_sphere_zero_iff_norm] at ht
    have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
    exact ⟨h0, mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩⟩
  have hg {t : ℂ} (ht : t ∈ sphere (0 : ℂ) (1 / 2)) : HasDerivAt g
      (n * t ^ (n - 1) * s.1 t i + t ^ n * deriv (fun w => s.1 w i) t) t :=
    (hasDerivAt_zpow n t (.inl (hz ht).1)).mul (differentiableAt_coord s i (hz ht).2).hasDerivAt
  have h1 : Real.circleAverage (fun t => t * deriv g t) 0 (1 / 2) = 0 := by
    rw [Real.circleAverage_eq_circleIntegral hR]
    have h2 : (∮ t in C(0, 1 / 2), (t - 0)⁻¹ • (t * deriv g t)) = ∮ t in C(0, 1 / 2), deriv g t :=
      circleIntegral.integral_congr (by norm_num) fun t ht => by
        simp only [sub_zero, smul_eq_mul]
        rw [inv_mul_cancel_left₀ (hz ht).1]
    rw [h2, circleIntegral.integral_eq_zero_of_hasDerivWithinAt (by norm_num)
      fun t ht => (hg ht).differentiableAt.hasDerivAt.hasDerivWithinAt, smul_zero]
  have hc : ContinuousOn (deriv g) (sphere 0 (1 / 2)) := by
    have h3 : ContinuousOn (fun t => n * t ^ (n - 1) * s.1 t i + t ^ n * deriv (fun w => s.1 w i) t)
        (sphere 0 (1 / 2)) := by
      have h4 := differentiableOn_pi.1 s.2.1 i
      have h5 : sphere (0 : ℂ) (1 / 2) ⊆ puncturedDisc := fun t ht => (hz ht).2
      exact ((continuousOn_const.mul (continuousOn_id.zpow₀ _ fun t ht => .inl (hz ht).1)).mul
        (h4.continuousOn.mono h5)).add ((continuousOn_id.zpow₀ _ fun t ht => .inl (hz ht).1).mul
          ((h4.deriv isOpen_puncturedDisc).continuousOn.mono h5))
    exact h3.congr fun t ht => (hg ht).deriv
  have h2 : sectionMode P Q μ i k (discGenerator P Q μ s) =
      Real.circleAverage (fun t => -(k * I) • g t - I • (t * deriv g t)) 0 (1 / 2) := by
    change Real.circleAverage (fun t => t ^ n * (discGenerator P Q μ s).1 t i) 0 (1 / 2) = _
    refine Real.circleAverage_congr_sphere fun t ht => ?_
    rw [abs_of_pos (by norm_num)] at ht
    rw [discGenerator_apply s (hz ht).2, (hg ht).deriv, zpow_sub_one₀ (hz ht).1]
    have h3 := mul_inv_cancel₀ (hz ht).1
    simp only [g, n, smul_eq_mul]
    push_cast
    linear_combination
      (-I * (k + discWeight P Q μ i) * t ^ (-(k + discWeight P Q μ i)) * s.1 t i) * h3
  have h3 : CircleIntegrable g 0 (1 / 2) := circleIntegrable_mode s i n
  have h4 : CircleIntegrable (fun t => t * deriv g t) 0 (1 / 2) :=
    (continuousOn_id.mul hc).circleIntegrable (by norm_num)
  refine h2.trans ((Real.circleAverage_fun_sub (f₁ := fun t => -(k * I) • g t)
    (f₂ := fun t => I • (t * deriv g t)) h3.const_fun_smul h4.const_fun_smul).trans ?_)
  rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_smul, h1, smul_zero, sub_zero]
  rfl

end GromovWitten.TorusKnotBrane
