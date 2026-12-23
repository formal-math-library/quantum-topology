/-
The universal equation and the linearised equation of holomorphic maps after a motion of the domain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EquationDerivative

/-!
# The equation after a motion

A map that becomes holomorphic after a motion of the domain solves the universal equation.  Its
variations and those of the motion give fields along the holomorphic map, and the derivative of the
universal equation is the linearised equation of these fields, up to an isomorphism.

## Main results

* `KnotContact.linearised_comp`: the linearised equation after a motion, at one point.
* `KnotContact.hasDerivAt_variedEquation_of_turn`: the derivative of the universal equation.
* `KnotContact.linearised_fderiv`: the linearised equation on the fields that come from the domain.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

/-- Values of real linear maps of the complex numbers. -/
theorem clm_apply_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℂ →L[ℝ] E)
    (a : ℂ) : S a = a.re • S 1 + a.im • S Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  exact Complex.ext (by simp) (by simp)

/-- The derivative of a holomorphic map is complex linear. -/
theorem turn_apply_of_holomorphic (hJ : ∀ v, J x (J x v) = -v) {T : ℂ →L[ℝ] Phase}
    (hT : T 1 + J x (T Complex.I) = 0) (a c : ℂ) : turn J x a (T c) = T (a * c) := by
  have h1 : T 1 = -J x (T Complex.I) := eq_neg_of_add_eq_zero_left hT
  rw [clm_apply_complex T c, clm_apply_complex T (a * c), h1]
  simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, map_neg,
    hJ, Complex.mul_re, Complex.mul_im]
  module

/-- The linearised equation after a motion of the domain, at one point. -/
theorem linearised_comp (hJ : ∀ v, J x (J x v) = -v) {S T : ℂ →L[ℝ] Phase}
    {K : Phase →L[ℝ] Phase} (hK : ∀ v, K (J x v) + J x (K v) = 0)
    (hT : T 1 + J x (T Complex.I) = 0) {L M : ℂ →L[ℝ] ℂ} {τ τ' : ℂ}
    (hτ : L 1 + τ * L Complex.I = 0)
    (hτ' : τ' * L Complex.I = -(M (L 1) + τ * M (L Complex.I))) :
    S (L 1) + turn J x τ (S (L Complex.I)) + τ.im • K (T (L Complex.I)) +
        turn J x τ' (T (L Complex.I)) =
      turn J x (τ.im * ((L Complex.I).im + (L Complex.I).re * Complex.I))
        (S 1 + J x (S Complex.I) + K (T Complex.I) - T (M 1 + Complex.I * M Complex.I)) := by
  set b := L Complex.I
  have h1 : L 1 = -(τ * b) := eq_neg_of_add_eq_zero_left hτ
  have h2 : T 1 = -J x (T Complex.I) := eq_neg_of_add_eq_zero_left hT
  have hK' (v : Phase) : K (J x v) = -J x (K v) := eq_neg_of_add_eq_zero_left (hK v)
  have h3 : τ' * b = -((τ.im * (b.im + b.re * Complex.I)) * (M 1 + Complex.I * M Complex.I)) := by
    rw [hτ', h1, clm_apply_complex M (-(τ * b)), clm_apply_complex M b]
    apply Complex.ext <;> simp <;> ring
  rw [map_sub, turn_apply_of_holomorphic hJ hT, turn_apply_of_holomorphic hJ hT, h3, map_neg,
    ← sub_eq_add_neg]
  congr 1
  rw [h1, clm_apply_complex S (-(τ * b)), clm_apply_complex S b, clm_apply_complex T b, h2]
  simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, map_neg,
    hJ, hK', Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  module

/-- A product whose second factor vanishes. -/
theorem hasDerivAt_clm_apply_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → E →L[ℝ] F} {b : ℝ → E} {b' : E} {t : ℝ}
    (hA : ContinuousAt A t) (hb : HasDerivAt b b' t) (h0 : b t = 0) :
    HasDerivAt (fun s => A s (b s)) (A t b') t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hb ⊢
  have h1 : Tendsto (fun s : ℝ => t + s) (𝓝[≠] 0) (𝓝 t) := by
    have h2 : Continuous fun s : ℝ => t + s := by fun_prop
    exact (h2.tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
  refine (((continuous_fst.clm_apply continuous_snd).tendsto (A t, b')).comp
    ((hA.tendsto.comp h1).prodMk_nhds hb)).congr fun s => ?_
  simp [h0]

/-- The derivative of the equation of the maps `G ∘ (α + s β)` in `s`, at one point. -/
theorem hasDerivAt_equation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → Phase}
    {α β : ℂ → P} {z : ℂ} (hG : ContDiffAt ℝ ∞ G (α z)) (hα : DifferentiableAt ℝ α z)
    (hβ : DifferentiableAt ℝ β z) (hJ : DifferentiableAt ℝ J (G (α z))) {τ : ℝ → ℂ} {τ' : ℂ}
    (hτ : HasDerivAt τ τ' 0) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (α z + s • β z) (fderiv ℝ α z 1 + s • fderiv ℝ β z 1) +
        turn J (G (α z + s • β z)) (τ s)
          (fderiv ℝ G (α z + s • β z) (fderiv ℝ α z Complex.I + s • fderiv ℝ β z Complex.I)))
      (fderiv ℝ (fun w => fderiv ℝ G (α w) (β w)) z 1 +
        turn J (G (α z)) (τ 0) (fderiv ℝ (fun w => fderiv ℝ G (α w) (β w)) z Complex.I) +
        (τ 0).im • fderiv ℝ J (G (α z)) (fderiv ℝ G (α z) (β z)) (fderiv ℝ (G ∘ α) z Complex.I) +
        turn J (G (α z)) τ' (fderiv ℝ (G ∘ α) z Complex.I)) 0 := by
  have hG1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (α z)) (α z) :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ G (α z) := hG.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have hline : HasDerivAt (fun s : ℝ => α z + s • β z) (β z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (β z)).const_add (α z)
  have h0 : α z + (0 : ℝ) • β z = α z := by rw [zero_smul, add_zero]
  -- the velocities
  have hv (a : ℂ) : HasDerivAt (fun s : ℝ => fderiv ℝ G (α z + s • β z)
      (fderiv ℝ α z a + s • fderiv ℝ β z a))
        (fderiv ℝ (fun w => fderiv ℝ G (α w) (β w)) z a) 0 := by
    have h1 := hG1.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ α z a + s • fderiv ℝ β z a) (fderiv ℝ β z a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ β z a)).const_add (fderiv ℝ α z a)
    refine (h1.clm_apply h2).congr_deriv ?_
    have h3 : HasFDerivAt (fun w => fderiv ℝ G (α w) (β w)) _ z :=
      (hG1.comp z hα.hasFDerivAt).clm_apply hβ.hasFDerivAt
    rw [h3.fderiv]
    simp [hsymm.eq (β z) (fderiv ℝ α z a), add_comm]
  have hy : HasDerivAt (fun s : ℝ => G (α z + s • β z)) (fderiv ℝ G (α z) (β z)) 0 :=
    (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  have hJy : HasDerivAt (fun s : ℝ => J (G (α z + s • β z)))
      (fderiv ℝ J (G (α z)) (fderiv ℝ G (α z) (β z))) 0 :=
    hJ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hy (by rw [h0])
  have hre : HasDerivAt (fun s => (τ s).re) τ'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hτ
  have him : HasDerivAt (fun s => (τ s).im) τ'.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hτ
  have hF : fderiv ℝ (G ∘ α) z Complex.I = fderiv ℝ G (α z) (fderiv ℝ α z Complex.I) := by
    rw [fderiv_comp z (hG.differentiableAt (by simp)) hα]
    rfl
  refine ((hv 1).add (((hre.smul_const (ContinuousLinearMap.id ℝ Phase)).add
    (him.smul hJy)).clm_apply (hv Complex.I))).congr_deriv ?_
  simp only [hF, turn, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply', add_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  module

variable {N : Phase → Phase} {J₀ J' W : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} {v η : ℂ → Vec}
  {z : ℂ}

/-- The derivative of the universal equation at a map that is holomorphic after a motion. -/
theorem hasDerivAt_variedEquation_of_turn (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ₀ : ContDiffOn ℝ ∞ J₀ {x | x.2 ≠ 0}) (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (hη : DifferentiableAt ℝ η z) (h0 : (u z).2 ≠ 0)
    (h1 : (u z + complexFrame J₀ (u z) (v z)).2 ≠ 0) (h2 : (nearby N J₀ (u z) (v z)).2 ≠ 0)
    (hi : (fderiv ℝ (nearby N J₀ (u z)) (v z)).IsInvertible)
    (hJ' : DifferentiableAt ℝ J' (nearby N J₀ (u z) (v z)))
    (hW : ContinuousAt W (nearby N J₀ (u z) (v z))) (heq : ∀ y : Phase, y.2 ≠ 0 → J' y = vary J W y)
    (hWc : ∀ y : Phase, y.2 ≠ 0 → IsContraction (J y) (W y)) {τ : ℝ → ℂ} {τ' : ℂ}
    (hτ : HasDerivAt τ τ' 0)
    (hol : fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z 1 + turn J' (nearby N J₀ (u z) (v z)) (τ 0)
      (fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z Complex.I) = 0) (r : ℝ) :
    HasDerivAt (fun s : ℝ => variedEquation N J₀ J W (u z) (r • fderiv ℝ u z 1)
        (r • fderiv ℝ u z Complex.I) (τ s) (v z + s • η z)
        (r • fderiv ℝ v z 1 + s • r • fderiv ℝ η z 1)
        (r • fderiv ℝ v z Complex.I + s • r • fderiv ℝ η z Complex.I))
      (r • (fderiv ℝ (nearby N J₀ (u z)) (v z)).inverse ((ContinuousLinearMap.id ℝ Phase -
        W (nearby N J₀ (u z) (v z)))
          (fderiv ℝ (fun w => fderiv ℝ (nearby N J₀ (u w)) (v w) (η w)) z 1 +
            turn J' (nearby N J₀ (u z) (v z)) (τ 0)
              (fderiv ℝ (fun w => fderiv ℝ (nearby N J₀ (u w)) (v w) (η w)) z Complex.I) +
            (τ 0).im • fderiv ℝ J' (nearby N J₀ (u z) (v z))
              (fderiv ℝ (nearby N J₀ (u z)) (v z) (η z))
                (fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z Complex.I) +
            turn J' (nearby N J₀ (u z) (v z)) τ'
              (fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z Complex.I)))) 0 := by
  set G : Phase × Vec → Phase := fun a => nearby N J₀ a.1 a.2 with hGdef
  set α : ℂ → Phase × Vec := fun w => (u w, v w) with hα
  set β : ℂ → Phase × Vec := fun w => (0, η w) with hβ
  have hG : ContDiffAt ℝ ∞ G (α z) := contDiffAt_nearby hN hJ₀ h0 h1
  have hαd : DifferentiableAt ℝ α z := hu.prodMk hv
  have hβd : DifferentiableAt ℝ β z := (differentiableAt_const _).prodMk hη
  have hα' (a : ℂ) : fderiv ℝ α z a = (fderiv ℝ u z a, fderiv ℝ v z a) := by
    rw [hu.fderiv_prodMk hv]
    rfl
  have hβ' (a : ℂ) : fderiv ℝ β z a = (0, fderiv ℝ η z a) := by
    rw [(differentiableAt_const _).fderiv_prodMk hη]
    simp
  have key := hasDerivAt_equation (J := J') hG hαd hβd hJ' hτ
  have hy0 : v z + (0 : ℝ) • η z = v z := by rw [zero_smul, add_zero]
  have hline : ContinuousAt (fun s : ℝ => v z + s • η z) 0 := by fun_prop
  have hn : ContDiffAt ℝ ∞ (nearby N J₀ (u z)) (v z) :=
    ContDiffAt.comp (g := G) (f := fun b => (u z, b)) (v z) hG
      (contDiffAt_const.prodMk contDiffAt_id)
  have hyc : ContinuousAt (fun s : ℝ => nearby N J₀ (u z) (v z + s • η z)) 0 :=
    hn.continuousAt.comp_of_eq hline hy0
  have hic : ContinuousAt
      (fun s : ℝ => (fderiv ℝ (nearby N J₀ (u z)) (v z + s • η z)).inverse) 0 :=
    ((hi.contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (hn.fderiv_right (m := ∞) (by simp)).continuousAt).comp_of_eq hline hy0
  have hA : ContinuousAt (fun s : ℝ => r •
      (fderiv ℝ (nearby N J₀ (u z)) (v z + s • η z)).inverse.comp
      (ContinuousLinearMap.id ℝ Phase - W (nearby N J₀ (u z) (v z + s • η z)))) 0 :=
    (hic.clm_comp (continuousAt_const.sub (hW.comp_of_eq hyc (by rw [hy0])))).const_smul r
  have hβG : (fun w => fderiv ℝ G (α w) (β w)) =ᶠ[𝓝 z]
      fun w => fderiv ℝ (nearby N J₀ (u w)) (v w) (η w) := by
    have h3 : ContinuousAt (fun w => u w + complexFrame J₀ (u w) (v w)) z :=
      hu.continuousAt.add (((contDiffAt_complexFrame hJ₀ h0).continuousAt.comp
        hu.continuousAt).clm_apply hv.continuousAt)
    filter_upwards [hu.continuousAt.eventually (isOpen_fibre_ne_zero.mem_nhds h0),
      h3.eventually (isOpen_fibre_ne_zero.mem_nhds h1)] with w h4 h5
    rw [hβ, hα, fderiv_nearby_apply hN hJ₀ h4 h5, map_zero, zero_add]
  have hG' (b : Vec) : fderiv ℝ G (α z) (0, b) = fderiv ℝ (nearby N J₀ (u z)) (v z) b := by
    rw [hα, fderiv_nearby_apply hN hJ₀ h0 h1, map_zero, zero_add]
  refine (hasDerivAt_clm_apply_of_eq_zero hA key ?_).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · simp only [zero_smul, add_zero]
    have h3 := hG.differentiableAt (by simp)
    have h4 (a : ℂ) : fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z a =
        fderiv ℝ G (α z) (fderiv ℝ α z a) := by
      rw [show (fun w => nearby N J₀ (u w) (v w)) = G ∘ α from rfl, fderiv_comp z h3 hαd]
      rfl
    rwa [← h4, ← h4]
  · have h3 : ContinuousAt (fun s : ℝ => u z + complexFrame J₀ (u z) (v z + s • η z)) 0 := by
      fun_prop
    filter_upwards [h3.eventually (isOpen_fibre_ne_zero.mem_nhds (by simpa using h1)),
      hyc.eventually (isOpen_fibre_ne_zero.mem_nhds (by simpa using h2))] with s h4 h5
    have h6 (a : ℂ) : nearbyVelocity N J₀ (u z) (r • fderiv ℝ u z a) (v z + s • η z)
        (r • fderiv ℝ v z a + s • r • fderiv ℝ η z a) =
          r • fderiv ℝ G (α z + s • β z) (fderiv ℝ α z a + s • fderiv ℝ β z a) := by
      have h7 : α z + s • β z = (u z, v z + s • η z) := by simp [hα, hβ]
      have h8 : fderiv ℝ α z a + s • fderiv ℝ β z a =
          (fderiv ℝ u z a, fderiv ℝ v z a + s • fderiv ℝ η z a) := by simp [hα', hβ']
      rw [h7, h8, fderiv_nearby_apply hN hJ₀ h0 h4, nearbyVelocity, smul_comm s r, ← smul_add,
        map_smul, map_smul, smul_add]
    have h7 : G (α z + s • β z) = nearby N J₀ (u z) (v z + s • η z) := by simp [hα, hβ, hGdef]
    simp only [variedEquation, h6, h7]
    rw [(hWc _ h5).add_sub_eq, ← vary, ← heq _ h5]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, turn, add_apply,
      ContinuousLinearMap.id_apply, ← map_smul, smul_add, smul_comm r, add_assoc]
  · simp only [zero_smul, add_zero, hβG.fderiv_eq, smul_apply, ContinuousLinearMap.comp_apply]
    rw [show β z = (0, η z) from rfl, hG']
    rfl

/-- The linearised equation of a holomorphic map on the fields that come from its domain. -/
theorem linearised_fderiv (hu : ContDiffAt ℝ ∞ u z) (hJ : DifferentiableAt ℝ J (u z))
    (hJJ : ∀ v, J (u z) (J (u z) v) = -v)
    (hol : ∀ᶠ w in 𝓝 z, fderiv ℝ u w 1 + J (u w) (fderiv ℝ u w Complex.I) = 0) {Y : ℂ → ℂ}
    (hY : DifferentiableAt ℝ Y z) :
    fderiv ℝ (fun w => fderiv ℝ u w (Y w)) z 1 +
        J (u z) (fderiv ℝ (fun w => fderiv ℝ u w (Y w)) z Complex.I) +
        fderiv ℝ J (u z) (fderiv ℝ u z (Y z)) (fderiv ℝ u z Complex.I) =
      fderiv ℝ u z (fderiv ℝ Y z 1 + Complex.I * fderiv ℝ Y z Complex.I) := by
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ u z := hu.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have hud := (hu.differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the equation
  have h2 := (h1.clm_apply (hasFDerivAt_const (1 : ℂ) z)).add
    ((hJ.hasFDerivAt.comp z hud).clm_apply (h1.clm_apply (hasFDerivAt_const Complex.I z)))
  have h3 := congrArg (fun A : ℂ →L[ℝ] Phase => A (Y z)) (h2.unique
    ((hasFDerivAt_const (0 : Phase) z).congr_of_eventuallyEq hol))
  have h5 : fderiv ℝ u z (Complex.I * fderiv ℝ Y z Complex.I) =
      J (u z) (fderiv ℝ u z (fderiv ℝ Y z Complex.I)) := by
    rw [← turn_apply_of_holomorphic hJJ hol.self_of_nhds]
    simp [turn]
  rw [(h1.clm_apply hY.hasFDerivAt).fderiv, map_add, h5]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add, map_add, hsymm.eq (Y z), Function.comp_apply] at h3 ⊢
  linear_combination (norm := module) h3

end KnotContact

end
