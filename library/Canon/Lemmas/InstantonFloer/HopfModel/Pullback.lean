/-
The abelian pieces of the Hopf model pulled back along a smooth map.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Holonomy
import Canon.Lemmas.InstantonFloer.HopfModel.Stabiliser

/-!
# Pullbacks of the Hopf model

The 1-form of the potential does not see the positive dilations.  So for a smooth map `Ψ` of the
quaternions to `ℂ × ℂ` the connection `SingularInstanton.pullModel Ψ`, with the two pieces
`(π/2) Ψ* α`, is flat where `Ψ` takes values in `SingularInstanton.twoCone`, and its holonomy
around a loop is that of the Hopf model around the radial projection of the image loop.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The potential takes the same values on a pair and on its positive multiples. -/
theorem potential_smul {k : ℝ} (hk : 0 < k) (p : ℂ × ℂ) : potential (k • p) = potential p := by
  have e1 : bandWidth (k • p.1) = bandWidth p.1 := by
    simp [bandWidth, abs_of_pos hk, mul_div_mul_left _ _ hk.ne']
  simp only [potential, Prod.smul_fst, Prod.smul_snd, sineArg_smul hk, e1, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, mul_pos_iff_of_pos_left hk, mul_nonneg_iff_of_pos_left hk]

/-- The 1-form of the potential is invariant under the positive dilations and vanishes on the
radial direction. -/
theorem potentialForm_smul {k : ℝ} (hk : 0 < k) {p : ℂ × ℂ} (hp : p ∈ twoCone) (v : ℂ × ℂ) (r : ℝ) :
    potentialForm (k • p) (k • v + r • p) = potentialForm p v := by
  by_cases hre : 0 < p.2.re
  · have hd := ((contDiffAt_potential hp hre).differentiableAt (by simp)).hasFDerivAt
    have hre' : 0 < (k • p).2.re := by simpa using mul_pos hk hre
    have hd' :=
      ((contDiffAt_potential (smul_mem_twoCone hk hp) hre').differentiableAt (by simp)).hasFDerivAt
    rw [potentialForm, if_pos hre', potentialForm, if_pos hre]
    have h1 : fderiv ℝ potential p v = fderiv ℝ potential (k • p) (k • v) := by
      have e : HasFDerivAt (fun q => potential (k • q))
          ((fderiv ℝ potential (k • p)).comp (k • ContinuousLinearMap.id ℝ (ℂ × ℂ))) p :=
        hd'.comp p ((hasFDerivAt_id p).fun_const_smul k)
      have e' : (fun q => potential (k • q)) = potential := funext (potential_smul hk)
      rw [e'] at e
      rw [e.fderiv]
      simp
    have h2 : fderiv ℝ potential (k • p) p = 0 := by
      have hc : HasDerivAt (fun s : ℝ => s • p) p k := by
        simpa using (hasDerivAt_id k).smul_const p
      have h3 := hd'.comp_hasDerivAt k hc
      have h4 : (potential ∘ fun s : ℝ => s • p) =ᶠ[𝓝 k] fun _ => potential p := by
        filter_upwards [lt_mem_nhds hk] with s hs using potential_smul hs p
      exact h3.unique ((hasDerivAt_const k _).congr_of_eventuallyEq h4)
    rw [map_add, map_smul (fderiv ℝ potential (k • p)) r p, h2, smul_zero, add_zero, h1]
  · have hre' : ¬ 0 < (k • p).2.re := by simpa [mul_pos_iff_of_pos_left hk] using hre
    simp [potentialForm, hre, mul_pos_iff_of_pos_left hk]

variable {Ψ : ℍ[ℝ] → ℂ × ℂ}

/-- The piece with values in the line of `u` of the pullback along `Ψ`. -/
def pullTwist (Ψ : ℍ[ℝ] → ℂ × ℂ) (u : ℍ[ℝ]) : Form :=
  fun a x => (π / 2 * potentialForm (Ψ x) (fderiv ℝ Ψ x (x * imUnit a))) • u

/-- The pullback of the Hopf model along `Ψ`. -/
def pullModel (Ψ : ℍ[ℝ] → ℂ × ℂ) : Form :=
  fun a x => pullTwist Ψ (imUnit 1) a x + pullTwist (fun y => (Ψ y).swap) (imUnit 0) a x

/-- The pullback has imaginary values. -/
theorem re_pullModel (a : Fin 3) (x : ℍ[ℝ]) : (pullModel Ψ a x).re = 0 := by
  simp [pullModel, pullTwist, re_imUnit]

/-- The map with the two numbers exchanged is smooth. -/
theorem contDiff_swap_comp (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ fun y => (Ψ y).swap :=
  (contDiff_snd.prodMk contDiff_fst).comp hΨ

/-- A piece is smooth where the map takes values in the domain. -/
theorem contDiffAt_pullTwist (hΨ : ContDiff ℝ ∞ Ψ) {x : ℍ[ℝ]} (hx : Ψ x ∈ twoCone) (u : ℍ[ℝ])
    (a : Fin 3) : ContDiffAt ℝ ∞ (pullTwist Ψ u a) x :=
  (contDiffAt_const.mul (((contDiffAt_potentialForm hx).comp x hΨ.contDiffAt).clm_apply
    (((hΨ.fderiv_right (m := ∞) le_rfl).contDiffAt).clm_apply
      (contDiffAt_id.mul contDiffAt_const)))).smul contDiffAt_const

/-- The pullback is smooth where the map takes values in the domain. -/
theorem contDiffAt_pullModel (hΨ : ContDiff ℝ ∞ Ψ) {x : ℍ[ℝ]} (hx : Ψ x ∈ twoCone) (a : Fin 3) :
    ContDiffAt ℝ ∞ (pullModel Ψ a) x :=
  (contDiffAt_pullTwist hΨ hx _ a).add
    (contDiffAt_pullTwist (contDiff_swap_comp hΨ) (swap_mem_twoCone hx) _ a)

/-- A piece satisfies the equation of a closed 1-form. -/
theorem frameDeriv_pullTwist_sub (hΨ : ContDiff ℝ ∞ Ψ) {x : ℍ[ℝ]} (hx : Ψ x ∈ twoCone)
    (u : ℍ[ℝ]) (a : Fin 3) :
    frameDeriv (a + 1) (pullTwist Ψ u (a + 2)) x - frameDeriv (a + 2) (pullTwist Ψ u (a + 1)) x =
      (2 : ℝ) • pullTwist Ψ u a x := by
  rcases potential_cases hx with h | h
  · have h' : ∀ b, pullTwist Ψ u b =ᶠ[𝓝 x] fun _ => 0 := fun b => by
      filter_upwards [(hΨ.continuous.tendsto x).eventually h] with y hy
      simp [pullTwist, hy.2]
    have hz : ∀ b c, frameDeriv c (pullTwist Ψ u b) x = 0 := fun b c => by
      rw [frameDeriv_eq_of_hasFDerivAt c ((hasFDerivAt_const (0 : ℍ[ℝ]) x).congr_of_eventuallyEq
        (h' b))]
      rfl
    rw [hz, hz, (h' a).self_of_nhds, smul_zero, sub_zero]
  · have hd := (contDiffAt_potentialForm hx).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
      (hΨ.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
    set f'' := fderiv ℝ potentialForm (Ψ x)
    set D := fderiv ℝ Ψ x
    set D2 := fderiv ℝ (fderiv ℝ Ψ) x
    have hsymm : ∀ v w, f'' v w = f'' w v :=
      second_derivative_symmetric_of_eventually h hd.hasFDerivAt
    have hsymm2 : ∀ v w, D2 v w = D2 w v :=
      second_derivative_symmetric
        (fun y => (hΨ.differentiable (by simp) y).hasFDerivAt) hd2.hasFDerivAt
    have hfr : ∀ b c, frameDeriv c (pullTwist Ψ u b) x = (π / 2 *
        (f'' (D (x * imUnit c)) (D (x * imUnit b)) +
          potentialForm (Ψ x) (D2 (x * imUnit c) (x * imUnit b) +
            D (x * imUnit c * imUnit b)))) • u := by
      intro b c
      have hγ := hasDerivAt_frameCurve x (imUnit c)
      have h0 := frameCurve_zero x (imUnit c)
      have hg : HasDerivAt (fun s : ℝ => Ψ (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit c)))
          (D (x * imUnit c)) 0 :=
        (hΨ.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by rw [h0])
      have h1 : HasDerivAt (fun s : ℝ => potentialForm (Ψ (x * (Real.cos s • (1 : ℍ[ℝ]) +
          Real.sin s • imUnit c)))) (f'' (D (x * imUnit c))) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by rw [h0])
      have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (x * (Real.cos s • (1 : ℍ[ℝ]) +
          Real.sin s • imUnit c)) (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit c) *
            imUnit b))
          (D2 (x * imUnit c) (x * imUnit b) + D (x * imUnit c * imUnit b)) 0 := by
        have h5 : HasDerivAt (fderiv ℝ Ψ ∘ fun s : ℝ =>
            x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit c)) (D2 (x * imUnit c)) 0 :=
          HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ Ψ) 0 hd2.hasFDerivAt hγ h0.symm
        have h6 := hγ.mul_const (imUnit b)
        refine (h5.clm_apply h6).congr_deriv ?_
        simp only [Function.comp_apply, h0]
        rfl
      have h3 := ((h1.clm_apply h2).const_mul (π / 2)).smul_const u
      simp only [h0] at h3
      exact h3.deriv
    rw [hfr, hfr, hsymm (D (x * imUnit (a + 1))), hsymm2 (x * imUnit (a + 1)), ← sub_smul,
      pullTwist, smul_smul]
    congr 1
    rw [mul_assoc x, mul_assoc x, imUnit_mul_succ, imUnit_mul_pred, mul_neg]
    simp only [map_add, map_neg]
    ring

/-- The pullback is flat where the map takes values in the domain. -/
theorem curvatureForm_pullModel (hΨ : ContDiff ℝ ∞ Ψ) {x : ℍ[ℝ]} (hx : Ψ x ∈ twoCone)
    (a : Fin 3) : curvatureForm (pullModel Ψ) a x = 0 := by
  have hΨ' := contDiff_swap_comp hΨ
  have hx' : (Ψ x).swap ∈ twoCone := swap_mem_twoCone hx
  have hadd : ∀ b c, frameDeriv c (pullModel Ψ b) x =
      frameDeriv c (pullTwist Ψ (imUnit 1) b) x +
      frameDeriv c (pullTwist (fun y => (Ψ y).swap) (imUnit 0) b) x := fun b c => by
    have h1 := (contDiffAt_pullTwist hΨ hx (imUnit 1) b).differentiableAt (by simp)
    have h2 := (contDiffAt_pullTwist hΨ' hx' (imUnit 0) b).differentiableAt (by simp)
    rw [frameDeriv_eq_of_hasFDerivAt c h1.hasFDerivAt,
      frameDeriv_eq_of_hasFDerivAt c h2.hasFDerivAt,
      frameDeriv_eq_of_hasFDerivAt (f := pullModel Ψ b) c (h1.hasFDerivAt.add h2.hasFDerivAt)]
    rfl
  have hlie : ⁅pullModel Ψ (a + 1) x, pullModel Ψ (a + 2) x⁆ = 0 := by
    rcases offBand_or_offBand_swap hx with h | h
    · have h0 : potentialForm (Ψ x) = 0 := (h.eventually hx).self_of_nhds.2
      simp [pullModel, pullTwist, h0, Ring.lie_def, smul_smul, mul_comm]
    · have h0 : potentialForm (Ψ x).swap = 0 := (OffBand.eventually hx' h).self_of_nhds.2
      simp [pullModel, pullTwist, h0, Ring.lie_def, smul_smul, mul_comm]
  rw [curvatureForm, hadd, hadd, add_sub_add_comm, frameDeriv_pullTwist_sub hΨ hx,
    frameDeriv_pullTwist_sub hΨ' hx', hlie, pullModel, smul_add]
  abel

/-- The image loop in the complement of the Hopf link with its arc. -/
def pullLoop (Ψ : ℍ[ℝ] → ℂ × ℂ) (c : ℝ → ℍ[ℝ]) (τ : ℝ) : ℍ[ℝ] :=
  ‖ofCoordPair (Ψ (c τ))‖⁻¹ • ofCoordPair (Ψ (c τ))

/-- On the velocity of a curve on the sphere the pullback takes the value of the Hopf model on
the velocity of the image curve. -/
theorem alongCurve_pullModel {c : ℝ → ℍ[ℝ]} {τ : ℝ} (hΨ : DifferentiableAt ℝ Ψ (c τ))
    (hc : DifferentiableAt ℝ c τ) (hn : ∀ᶠ t in 𝓝 τ, ‖c t‖ = 1)
    (hx : ∀ᶠ t in 𝓝 τ, Ψ (c t) ∈ twoCone) :
    alongCurve (pullModel Ψ) c τ = alongCurve hopfModel (pullLoop Ψ c) τ := by
  have hne : ∀ {p}, p ∈ twoCone → ofCoordPair p ≠ 0 := fun {p} hp e => hp.1 <| by
    rw [← coordPair_ofCoordPair p, e]
    simp [coordPair_apply]
  have hcross : ∀ {γ : ℝ → ℍ[ℝ]} {γ' : ℍ[ℝ]}, HasDerivAt γ γ' τ → (∀ᶠ t in 𝓝 τ, ‖γ t‖ = 1) →
      ∀ {Φ : Form} {L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, (∀ a, Φ a (γ τ) = L (γ τ * imUnit a)) →
      alongCurve Φ γ τ = L γ' := by
    intro γ γ' hd hn Φ L hΦ
    have hn1 := hn.self_of_nhds
    have hre : (star (γ τ) * γ').re = 0 := by
      have h2 : HasDerivAt (fun t => ‖γ t‖ ^ 2) 0 τ :=
        (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq <| by
          filter_upwards [hn] with t ht
          rw [ht, one_pow]
      have h3 := hd.norm_sq.unique h2
      rw [inner_eq_components] at h3
      simp [Quaternion.re_mul]
      linarith
    have hw : γ τ * ((star (γ τ) * γ').imI • imUnit 0 + (star (γ τ) * γ').imJ • imUnit 1 +
        (star (γ τ) * γ').imK • imUnit 2) = γ' := by
      have hsum : (star (γ τ) * γ').imI • imUnit 0 + (star (γ τ) * γ').imJ • imUnit 1 +
          (star (γ τ) * γ').imK • imUnit 2 = star (γ τ) * γ' := by
        ext <;> simp [re_imUnit, imUnit_coords]
        simpa using hre.symm
      rw [hsum, ← mul_assoc, mul_star_of_norm_eq_one hn1, one_mul]
    conv_rhs => rw [← hw]
    simp only [alongCurve, hd.deriv, hΦ, mul_add, mul_smul_comm, map_add, map_smul]
  let m : ℂ × ℂ → ℍ[ℝ] := ofCoordPair
  have hm : Differentiable ℝ m := by unfold m ofCoordPair; fun_prop
  have hg : DifferentiableAt ℝ (fun t => ofCoordPair (Ψ (c t))) τ :=
    (hm _).comp τ (hΨ.comp τ hc)
  have hne0 := hne hx.self_of_nhds
  set q := fun t => ofCoordPair (Ψ (c t)) with hq
  set k := fun t => ‖q t‖⁻¹ with hk
  have hkd : DifferentiableAt ℝ k τ := (hg.norm ℝ hne0).inv (norm_ne_zero_iff.2 hne0)
  have hp : HasDerivAt (pullLoop Ψ c) (k τ • deriv q τ + deriv k τ • q τ) τ :=
    hkd.hasDerivAt.smul hg.hasDerivAt
  have hpn : ∀ᶠ t in 𝓝 τ, ‖pullLoop Ψ c t‖ = 1 := by
    filter_upwards [hx] with t ht
    rw [pullLoop, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne ht))]
  let P : (ℂ × ℂ) → ℍ[ℝ] → ((ℂ × ℂ) →L[ℝ] ℍ[ℝ]) := fun p u =>
    ((π / 2) • potentialForm p).smulRight u
  set p := Ψ (c τ)
  have e1 : alongCurve (pullModel Ψ) c τ =
      ((P p (imUnit 1)).comp (fderiv ℝ Ψ (c τ)) +
        (P p.swap (imUnit 0)).comp (fderiv ℝ (fun y => (Ψ y).swap) (c τ))) (deriv c τ) :=
    hcross hc.hasDerivAt hn fun a => rfl
  have e2 : alongCurve hopfModel (pullLoop Ψ c) τ =
      ((P (coordPair (pullLoop Ψ c τ)) (imUnit 1)).comp coordPair +
        (P (coordPairSwap (pullLoop Ψ c τ)) (imUnit 0)).comp coordPairSwap)
        (k τ • deriv q τ + deriv k τ • q τ) :=
    hcross hp hpn fun a => rfl
  have hsw : ∀ y, coordPairSwap y = (coordPair y).swap := fun y => rfl
  have hcq : coordPair (q τ) = p := coordPair_ofCoordPair _
  have hdq : coordPair (deriv q τ) = fderiv ℝ Ψ (c τ) (deriv c τ) := by
    have h1 := coordPair.hasFDerivAt.comp_hasDerivAt τ hg.hasDerivAt
    have h2 := hΨ.hasFDerivAt.comp_hasDerivAt τ hc.hasDerivAt
    exact h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun t => coordPair_ofCoordPair _))
  have hds : fderiv ℝ (fun y => (Ψ y).swap) (c τ) (deriv c τ) =
      (fderiv ℝ Ψ (c τ) (deriv c τ)).swap := by
    rw [(((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp
      (c τ) hΨ.hasFDerivAt).fderiv (f := fun y => (Ψ y).swap)]
    rfl
  have hk0 : 0 < k τ := inv_pos.2 (norm_pos_iff.2 hne0)
  have hloop : coordPair (pullLoop Ψ c τ) = k τ • p := by
    show coordPair (k τ • q τ) = _
    rw [map_smul, hcq]
  have hA : ∀ {p : ℂ × ℂ}, p ∈ twoCone → ∀ v, potentialForm p v =
      k τ * potentialForm (k τ • p) v + deriv k τ * potentialForm (k τ • p) p := fun {p} hp v => by
    conv_lhs => rw [← potentialForm_smul hk0 hp v (deriv k τ), map_add, map_smul, map_smul]
    rfl
  rw [e1, e2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, P, ContinuousLinearMap.smulRight_apply,
    smul_apply, hsw, hloop, map_add, map_smul, hcq, hdq, hds, Prod.smul_swap,
    smul_eq_mul]
  rw [hA (p := p) hx.self_of_nhds (fderiv ℝ Ψ (c τ) (deriv c τ)),
    hA (p := p.swap) (swap_mem_twoCone hx.self_of_nhds) (fderiv ℝ Ψ (c τ) (deriv c τ)).swap]
  module

end SingularInstanton
