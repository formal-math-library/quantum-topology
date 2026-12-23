/-
Fans in another scale.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode

/-!
# Fans in another scale

A fan spreads a half space over a handlebody, and the half space may be run through in another
scale.  Then the fan starts in a smaller ball around the singular point of the combing.

## Main results

* `FurtherProofs.KuperbergFramed.fanVelocity_comp_smul`: the velocity of the lines.
* `FurtherProofs.KuperbergFramed.isFan_comp_smul`: the fan in another scale.
-/

open Set Filter Kuperberg
open IsPresentedFraming (IsFan fanInversion fanVelocity planeVelocity)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- The inversion in another scale. -/
theorem fanInversion_smul (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fanInversion (r • v) = r⁻¹ • fanInversion v := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [fanInversion]
  · ext i
    fin_cases i <;> simp [fanInversion, norm_smul, mul_pow] <;> field_simp

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H S : Set M} {g : ℕ}
  {γ : Fin g → Circle → M} {ε r : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- The differential of a map in another scale. -/
theorem mfderiv_comp_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → M} {v : EuclideanSpace ℝ (Fin n)}
    (hf : MDifferentiableAt (𝓡 n) I f (r • v)) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) I (fun v => f (r • v)) v w = r • mfderiv (𝓡 n) I f (r • v) w := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) => r • v)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v := (hasFDerivAt_id v).const_smul r
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (f (r • v)) => L w)
    (hf.hasMFDerivAt.comp v h1.hasMFDerivAt).mfderiv).trans
      (map_smul (mfderiv (𝓡 n) I f (r • v)) r w)

/-- The velocity of the lines of a fan in another scale. -/
theorem fanVelocity_comp_smul {v : EuclideanSpace ℝ (Fin 3)}
    (hΘ : MDifferentiableAt (𝓡 3) I Θ (r • v)) :
    fanVelocity F (fun v => Θ (r • v)) v = r • fanVelocity F Θ (r • v) :=
  (congrArg (F _).symm (mfderiv_comp_smul hΘ _)).trans (map_smul _ r _)

/-- **A fan in another scale is a fan**, which starts in a smaller ball. -/
theorem isFan_comp_smul (hΘ : IsFan F H S γ ε e Θ) (hr : 1 ≤ r) :
    IsFan F H S γ ε (fun q => e (r⁻¹ • q)) fun v => Θ (r • v) := by
  obtain ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, hopp, harr, hnear⟩ := hΘ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < ε * v 2} := isOpen_lt continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff (v : EuclideanSpace ℝ (Fin 3)) (hv : 0 < ε * v 2) : MDifferentiableAt (𝓡 3) I Θ v :=
    (hsm.contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp)
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : ε * (r • v) 2 = r * (ε * v 2) := by
    simp
    ring
  have hpos (v : EuclideanSpace ℝ (Fin 3)) : 0 < ε * (r • v) 2 ↔ 0 < ε * v 2 := by
    rw [h2, mul_pos_iff_of_pos_left hr0]
  have hvel (v : EuclideanSpace ℝ (Fin 3)) (hv : 0 < ε * v 2) :
      fanVelocity F (fun v => Θ (r • v)) v = r • fanVelocity F Θ (r • v) :=
    fanVelocity_comp_smul (hdiff _ ((hpos v).2 hv))
  have himage {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : ∀ v, r • v ∈ s ↔ v ∈ s) :
      (fun v => Θ (r • v)) '' s = Θ '' s := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, (hs v).2 hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨r⁻¹ • v, (hs _).1 ?_, ?_⟩ <;> simp only [smul_inv_smul₀ hr0.ne', hv]
  have hlim (x : EuclideanSpace ℝ (Fin 3)) : Tendsto (fun v : EuclideanSpace ℝ (Fin 3) => r • v)
      (𝓝[{v | 0 < ε * v 2}] x) (𝓝[{v | 0 < ε * v 2}] (r • x)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_smul r).tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun v hv => (hpos v).2 hv⟩
  refine ⟨hc.comp (continuous_const_smul r).continuousOn fun v hv => ?_,
    hsm.comp (contDiff_const_smul r).contMDiff.contMDiffOn fun v hv => (hpos v).2 hv,
    fun v hv w hw e => smul_right_injective _ hr0.ne' (hinj ((hpos v).2 hv) ((hpos w).2 hw) e),
    fun v hv => ?_, ⟨d, hd, hdd, by rwa [himage hpos], by
      rwa [himage fun v => by simp [hr0.ne']]⟩, fun v hv hv2 => ?_, fun v hv => ?_,
    fun x hx hxγ => ?_, fun j => ?_⟩
  · change 0 ≤ ε * (r • v) 2
    rw [h2]
    exact mul_nonneg hr0.le hv
  · have h3 : (mfderiv (𝓡 3) I (fun v => Θ (r • v)) v : EuclideanSpace ℝ (Fin 3) →
        TangentSpace I (Θ (r • v))) = (r • ·) ∘ mfderiv (𝓡 3) I Θ (r • v) :=
      funext fun w => mfderiv_comp_smul (hdiff _ ((hpos v).2 hv)) w
    rw [h3]
    exact (MulAction.bijective₀ hr0.ne').comp (hbij _ ((hpos v).2 hv))
  · change Θ (r • v) = e (r⁻¹ • fanInversion v)
    rw [← fanInversion_smul]
    refine hfar _ ?_ ?_
    · rw [h2]
      exact mul_nonneg hr0.le hv
    · rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact hv2.trans (le_mul_of_one_le_left (norm_nonneg v) hr)
  · rw [hvel v hv, norm_smul, Real.norm_of_nonneg hr0.le, PiLp.smul_apply, smul_eq_mul,
      mul_left_comm]
    exact mul_lt_mul_of_pos_left (hopp _ ((hpos v).2 hv)) hr0
  · have hrx : (r • x) 2 = 0 := by simp [hx]
    obtain ⟨ν, hν, hν1, hcurve, hpv⟩ := harr (r • x) hrx hxγ
    refine ⟨ν, (hν.comp (hlim x)).congr' ?_, hν1, hcurve, fun hxS => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hvel v hv, norm_smul, Real.norm_of_nonneg hr0.le, mul_inv, mul_smul, smul_comm,
        inv_smul_smul₀ hr0.ne']
      rfl
    · obtain ⟨hC, hT⟩ := hpv hxS
      let P : EuclideanSpace ℝ (Fin 2) → M := fun p => Θ !₂[p 0, p 1, 0]
      have hP : (fun p : EuclideanSpace ℝ (Fin 2) => Θ (r • !₂[p 0, p 1, 0])) =
          fun p => P (r • p) := by
        funext p
        refine congrArg Θ ?_
        ext i
        fin_cases i <;> simp
      have hx' : (!₂[(r • x) 0, (r • x) 1] : EuclideanSpace ℝ (Fin 2)) = r • !₂[x 0, x 1] := by
        ext i
        fin_cases i <;> simp
      rw [hx'] at hC
      refine ⟨?_, fun w t hw => ?_⟩
      · rw [hP]
        exact hC.comp _ (contDiff_const_smul r).contMDiff.contMDiffAt
      · have h3 : (mfderiv (𝓡 2) I (fun p : EuclideanSpace ℝ (Fin 2) => Θ (r • !₂[p 0, p 1, 0]))
            !₂[x 0, x 1] w : EuclideanSpace ℝ (Fin 3)) =
            r • (mfderiv (𝓡 2) I P !₂[(r • x) 0, (r • x) 1] w : EuclideanSpace ℝ (Fin 3)) := by
          rw [hP, hx']
          exact mfderiv_comp_smul (hC.mdifferentiableAt one_ne_zero) w
        refine hT w (r⁻¹ * t) ?_
        rw [mul_smul, ← hw]
        exact ((inv_smul_eq_iff₀ hr0.ne').2 ((congrArg (F (Θ (r • x))).symm h3).trans
          (map_smul _ r _))).symm
  · obtain ⟨f, hf, hf', hfd, hfan⟩ := hnear j
    refine ⟨f, hf, hf', by rwa [himage hpos], fun x hx hxp => ?_⟩
    filter_upwards [(hlim x).eventually (hfan (r • x) (by simp [hx]) hxp), self_mem_nhdsWithin]
      with v hv hv0
    rw [hvel v hv0]
    refine ⟨?_, fun a b ha hb => ?_⟩
    · rw [real_inner_smul_right, mul_left_comm]
      exact mul_nonneg hr0.le hv.1
    · rw [smul_smul, mul_right_comm]
      exact hv.2 (a * r) b (mul_nonneg ha hr0.le) hb

end FurtherProofs.KuperbergFramed
