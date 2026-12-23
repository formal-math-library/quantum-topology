/-
The derivative of the universal equation at a holomorphic map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Universal
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure

/-!
# The derivative of the universal equation

At a map that is holomorphic for one structure of a family, the equation of the near maps for all
structures is differentiable at each point: its derivative in the section is the linearised equation
of the map, and that in the structure is the change of the equation of the map, both multiplied by
the factor `1 - W` of the equation.

## Main results

* `KnotContact.differentiableAt_lowTerm`
* `KnotContact.hasDerivAt_variedEquation`: the derivative.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {N : Phase → Phase} {J J' W ν : Phase → Phase →L[ℝ] Phase} {x X Y : Phase}

private theorem tendsto_clm_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : ι → E →L[ℝ] F} {f₀ : E →L[ℝ] F}
    {g : ι → E} {g₀ : E} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (f₀ g₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

/-- The coefficient of order zero is differentiable in the section. -/
theorem differentiableAt_lowTerm (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) (hi : (complexFrame J x).IsInvertible)
    (X Y : Phase) (τ : ℂ) : DifferentiableAt ℝ (lowTerm N J x X Y τ) 0 := by
  have h0 : (x + complexFrame J x 0).2 ≠ 0 := by simpa using hx
  have hn : ContDiffAt ℝ ∞ (nearby N J x) 0 := ContDiffAt.comp (g := fun a : Phase × Vec =>
    nearby N J a.1 a.2) (f := fun v => (x, v)) 0 (contDiffAt_nearby hN hJ hx h0)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hn.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hi0 : (fderiv ℝ (nearby N J x) 0).IsInvertible := by
    rwa [(hasFDerivAt_nearby_zero hN hx).fderiv]
  have h1 : DifferentiableAt ℝ (fun v => J (nearby N J x v)) 0 :=
    DifferentiableAt.comp (g := J) 0 (by
      rw [nearby_zero]
      exact (hJ.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)).differentiableAt (by simp))
      (hn.differentiableAt (by simp))
  have h2 := fun a => (hasFDerivAt_fderiv_nearby hN hJ hx a).differentiableAt
  have h3 : DifferentiableAt ℝ (fun v => (fderiv ℝ (nearby N J x) v).inverse) 0 :=
    ((hi0.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp 0 hd
  exact h3.clm_apply ((h2 X).add (((differentiableAt_const _).add (h1.const_smul τ.im)).clm_apply
    (h2 Y)))

/-- The equation in terms of the structure of `W`. -/
theorem IsContraction.add_sub_eq {J₀ W : Phase →L[ℝ] Phase} (hW : IsContraction J₀ W)
    (a b : Phase) : a + J₀ b - W (a - J₀ b) =
      (ContinuousLinearMap.id ℝ Phase - W) (a + uncayley J₀ W b) := by
  have h1 := (hW.uncayley_apply_eq_iff b _).1 rfl
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub]
  linear_combination (norm := module) -h1

/-- The equation of the given map. -/
theorem variedEquation_self : variedEquation N J' J W x X Y Complex.I 0 0 0 =
    (fderiv ℝ (nearby N J' x) 0).inverse (X + J x Y - W x (X - J x Y)) := by
  have h1 (a : Phase) : nearbyVelocity N J' x a 0 0 = a := by
    rw [nearbyVelocity, show (fun y => nearby N J' y 0) = id from funext fun y => nearby_zero,
      fderiv_id, map_zero, add_zero]
    rfl
  simp only [variedEquation, Complex.I_re, Complex.I_im, zero_smul, one_smul, add_zero, h1,
    nearby_zero]

/-- The given map solves the equation if it is holomorphic. -/
theorem variedEquation_zero (hW : IsContraction (J x) (W x))
    (hol : X + uncayley (J x) (W x) Y = 0) :
    variedEquation N J' J W x X Y Complex.I 0 0 0 = 0 := by
  rw [variedEquation_self, hW.add_sub_eq, hol, map_zero, map_zero]

/-- **The derivative of the equation** in the section and in the structure, at a holomorphic map. -/
theorem hasDerivAt_variedEquation (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ' : ContDiffOn ℝ ∞ J' {x | x.2 ≠ 0}) (hJJ : ∀ v, J' x (J' x v) = -v) (hx : x.2 ≠ 0)
    (hi : (complexFrame J' x).IsInvertible) (hJ : ContinuousAt J x) (hW : ContinuousAt W x)
    (hν : ContinuousAt ν x) (heq : ∀ y : Phase, y.2 ≠ 0 → J' y = vary J W y)
    (hWc : ∀ y : Phase, y.2 ≠ 0 → IsContraction (J y) (W y)) (hol : X + J' x Y = 0)
    {Ω : ℝ → Phase → Phase →L[ℝ] Phase}
    (hΩ : ∀ (ε : ℝ) (y : Phase), y.2 ≠ 0 → Ω ε y = W y + ε • ν y) (v V V' : Vec) :
    HasDerivAt
      (fun ε : ℝ => variedEquation N J' J (Ω ε) x X Y Complex.I (ε • v) (ε • V) (ε • V'))
      ((complexFrame J' x).inverse ((ContinuousLinearMap.id ℝ Phase - W x)
        (complexFrame J' x (fderiv ℝ (lowTerm N J' x X Y Complex.I) 0 v + (V + Complex.I • V'))) -
          ν x (X - J x Y))) 0 := by
  have h0 : (x + complexFrame J' x 0).2 ≠ 0 := by simpa using hx
  have hn : ContDiffAt ℝ ∞ (nearby N J' x) 0 := ContDiffAt.comp (g := fun a : Phase × Vec =>
    nearby N J' a.1 a.2) (f := fun v => (x, v)) 0 (contDiffAt_nearby hN hJ' hx h0)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hE0 : fderiv ℝ (nearby N J' x) 0 = complexFrame J' x :=
    (hasFDerivAt_nearby_zero hN hx).fderiv
  -- the equation for the structure `J'`
  have hid : ∀ y : Phase, y.2 ≠ 0 → ∀ a b, a + J y b - W y (a - J y b) =
      (ContinuousLinearMap.id ℝ Phase - W y) (a + J' y b) := fun y hy a b => by
    rw [(hWc y hy).add_sub_eq, heq y hy, vary]
  -- limits along the line of sections
  have hl : Tendsto (fun ε : ℝ => ε • v) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => ε • v := by fun_prop
    simpa using h1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
  have hy : Tendsto (fun ε : ℝ => nearby N J' x (ε • v)) (𝓝[≠] 0) (𝓝 x) := by
    have h1 := hn.continuousAt.tendsto.comp hl
    rwa [nearby_zero] at h1
  have hE : Tendsto (fun ε : ℝ => fderiv ℝ (nearby N J' x) (ε • v)) (𝓝[≠] 0)
      (𝓝 (complexFrame J' x)) := by
    have h1 := (hn.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hl
    rwa [hE0] at h1
  have hEi : Tendsto (fun ε : ℝ => (fderiv ℝ (nearby N J' x) (ε • v)).inverse) (𝓝[≠] 0)
      (𝓝 (complexFrame J' x).inverse) :=
    (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hE
  have hD (a : Phase) : Tendsto (fun ε : ℝ => fderiv ℝ (fun y => nearby N J' y (ε • v)) x a)
      (𝓝[≠] 0) (𝓝 a) := by
    have h1 := (hasFDerivAt_fderiv_nearby hN hJ' hx a).continuousAt.tendsto.comp hl
    have h2 : fderiv ℝ (fun y => nearby N J' y 0) x a = a := by
      rw [show (fun y => nearby N J' y 0) = id from funext fun y => nearby_zero, fderiv_id]
      rfl
    rwa [h2] at h1
  have hlow : Tendsto (fun ε : ℝ => ε⁻¹ • lowTerm N J' x X Y Complex.I (ε • v)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (lowTerm N J' x X Y Complex.I) 0 v)) := by
    have h1 : HasDerivAt (fun ε : ℝ => ε • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 := (differentiableAt_lowTerm hN hJ' hx hi X Y Complex.I).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 : lowTerm N J' x X Y Complex.I 0 = 0 := by
      rw [lowTerm_zero hN hx]
      simp [turn, hol]
    refine (hasDerivAt_iff_tendsto_slope_zero.1 h2).congr fun ε => ?_
    simp [h3]
  have hA (a : Phase) (b : Vec) : Tendsto (fun ε : ℝ => nearbyVelocity N J' x a (ε • v) (ε • b))
      (𝓝[≠] 0) (𝓝 a) := by
    have hb : Tendsto (fun ε : ℝ => ε • b) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Continuous fun ε : ℝ => ε • b := by fun_prop
      simpa using h1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    have h1 := (hD a).add (tendsto_clm_apply hE hb)
    rwa [map_zero, add_zero] at h1
  have hJ'x := (hJ'.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)).continuousAt
  have hlim := tendsto_clm_apply hEi ((tendsto_clm_apply ((tendsto_const_nhds
    (x := ContinuousLinearMap.id ℝ Phase)).sub (hW.tendsto.comp hy)) ((tendsto_clm_apply hE
      hlow).add ((tendsto_clm_apply hE (tendsto_const_nhds (x := V))).add (tendsto_clm_apply
        (hJ'x.tendsto.comp hy) (tendsto_clm_apply hE (tendsto_const_nhds (x := V'))))))).sub
          (tendsto_clm_apply (hν.tendsto.comp hy) ((hA X V).sub (tendsto_clm_apply
            (hJ.tendsto.comp hy) (hA Y V')))))
  have hturn : ∀ y, turn J' y Complex.I = J' y := fun y =>
    ContinuousLinearMap.ext fun v => by simp [turn]
  -- the equation along the line
  have hF (ε : ℝ) (h1 : (nearby N J' x (ε • v)).2 ≠ 0) :
      variedEquation N J' J (Ω ε) x X Y Complex.I (ε • v) (ε • V) (ε • V') =
        (fderiv ℝ (nearby N J' x) (ε • v)).inverse ((ContinuousLinearMap.id ℝ Phase -
          W (nearby N J' x (ε • v))) (nearbyVelocity N J' x X (ε • v) (ε • V) +
            J' (nearby N J' x (ε • v)) (nearbyVelocity N J' x Y (ε • v) (ε • V'))) -
              ε • ν (nearby N J' x (ε • v)) (nearbyVelocity N J' x X (ε • v) (ε • V) -
                J (nearby N J' x (ε • v)) (nearbyVelocity N J' x Y (ε • v) (ε • V')))) := by
    rw [← hid _ h1]
    simp only [variedEquation, Complex.I_re, Complex.I_im, zero_smul, one_smul, add_zero, hΩ ε _ h1,
      add_apply, smul_apply, sub_sub]
  have hF0 : variedEquation N J' J (Ω 0) x X Y Complex.I ((0 : ℝ) • v) ((0 : ℝ) • V)
      ((0 : ℝ) • V') = 0 := by
    have h1 : Ω 0 x = W x :=
      (hΩ 0 x hx).trans ((congrArg (W x + ·) (zero_smul ℝ (ν x))).trans (add_zero _))
    rw [zero_smul, zero_smul, zero_smul]
    refine variedEquation_zero (h1 ▸ hWc x hx) ?_
    rwa [h1, ← vary, ← heq x hx]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpt : complexFrame J' x (fderiv ℝ (lowTerm N J' x X Y Complex.I) 0 v +
      (V + Complex.I • V')) = complexFrame J' x (fderiv ℝ (lowTerm N J' x X Y Complex.I) 0 v) +
        (complexFrame J' x V + J' x (complexFrame J' x V')) := by
    rw [map_add, map_add, complexFrame_smul hJJ, hturn]
  rw [hpt]
  refine hlim.congr' ?_
  have hinv : ∀ᶠ ε : ℝ in 𝓝[≠] 0, (fderiv ℝ (nearby N J' x) (ε • v)).IsInvertible := by
    obtain ⟨e, he⟩ := hi
    exact hE.eventually (he ▸ ContinuousLinearEquiv.nhds e)
  filter_upwards [hy.eventually (isOpen_fibre_ne_zero.mem_nhds hx), hinv, self_mem_nhdsWithin]
    with ε h1 h2 h3
  have h4 : fderiv ℝ (nearby N J' x) (ε • v) (lowTerm N J' x X Y Complex.I (ε • v)) =
      fderiv ℝ (fun y => nearby N J' y (ε • v)) x X + J' (nearby N J' x (ε • v))
        (fderiv ℝ (fun y => nearby N J' y (ε • v)) x Y) := by
    rw [lowTerm, h2.self_apply_inverse, hturn]
  have h5 : nearbyVelocity N J' x X (ε • v) (ε • V) + J' (nearby N J' x (ε • v))
      (nearbyVelocity N J' x Y (ε • v) (ε • V')) = ε • (fderiv ℝ (nearby N J' x) (ε • v)
        (ε⁻¹ • lowTerm N J' x X Y Complex.I (ε • v)) + (fderiv ℝ (nearby N J' x) (ε • v) V +
          J' (nearby N J' x (ε • v)) (fderiv ℝ (nearby N J' x) (ε • v) V'))) := by
    rw [map_smul, smul_add, smul_inv_smul₀ h3, h4]
    simp only [nearbyVelocity, map_add, map_smul]
    module
  have h6 (a b : Phase) : ε⁻¹ • (fderiv ℝ (nearby N J' x) (ε • v)).inverse
      ((ContinuousLinearMap.id ℝ Phase - W (nearby N J' x (ε • v))) (ε • a) - ε • b) =
        (fderiv ℝ (nearby N J' x) (ε • v)).inverse
          ((ContinuousLinearMap.id ℝ Phase - W (nearby N J' x (ε • v))) a - b) := by
    rw [map_smul, ← smul_sub, map_smul, inv_smul_smul₀ h3]
  rw [zero_add, hF ε h1, hF0, sub_zero, h5]
  exact (h6 _ _).symm

end KnotContact

end
