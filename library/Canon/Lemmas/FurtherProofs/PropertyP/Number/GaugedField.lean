/-
Gauge transformations of the cokernel on the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SignedCokernel
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# The right end on the covering

On the right end the anti-self-dual connections on the covering of the cylinder are close to a flat
connection.  A gauge transformation makes this connection zero.  It preserves the connections and
the elements of the cokernel, so the right end becomes like the left end.

## Main results

* `FurtherProofs.PropertyP.IsCoverField.gaugeTransform`
* `FurtherProofs.PropertyP.HasFlatEnds.norm_gaugeTransform_le`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {w : ℂ × curveRoots.Cover → FormSpace}

/-- Translations of the plane and half turns of the covering preserve the frame. -/
private theorem mfderiv_coverFrame (c : ℂ) (g : Fin 2 → ℤˣ) (i : Fin 4)
    (z : ℂ × curveRoots.Cover) :
    MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (Prod.map (· + c) (g • ·) : ℂ × curveRoots.Cover → ℂ × curveRoots.Cover) z ∧
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (Prod.map (· + c) (g • ·) : ℂ × curveRoots.Cover → ℂ × curveRoots.Cover) z
          (coverFrame n u i z) = coverFrame n u i (z.1 + c, g • z.2) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (· + c) z.1 :=
    (differentiableAt_id.add_const c).mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (· + c) z.1 = ContinuousLinearMap.id ℝ ℂ := by
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact fderiv_id
  have h3 := ((curveRoots.isTwist u).contMDiff_smul g z.2).mdifferentiableAt (by simp)
  refine ⟨h1.prodMap' h3, ?_⟩
  rw [mfderiv_prodMap h1 h3]
  refine Fin.cases ?_ (fun k => ?_) i
  · exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h2)
      (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p : curveRoots.Cover => g • p) z.2))
  · exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℂ => L (n k (curveRoots.proj z.2) • I)) h2)
      ((curveRoots.isTwist u).mfderiv_smul g k z.2)

/-- The gauge transform under a map which preserves the frame and changes the gauge transformation
and the connection by a conjugation, up to sign. -/
private theorem gaugeTransform_comp {c : ℂ} {g : Fin 2 → ℤˣ} {v : ℂ × curveRoots.Cover → ℍ[ℝ]}
    (hv : MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) v) {q : ℍ[ℝ]} (hq : q ≠ 0) {s : ℝ}
    (hs : s ≠ 0) (hvq : ∀ z p, v (z + c, g • p) = s • (q * v (z, p) * q⁻¹)) {k : Fin 4} {z : ℂ}
    {p : curveRoots.Cover} (hA : A k (z + c, g • p) = q * A k (z, p) * q⁻¹) :
    gaugeTransform (coverFrame n u) v A k (z + c, g • p) =
      q * gaugeTransform (coverFrame n u) v A k (z, p) * q⁻¹ := by
  have h1 : frameDeriv (coverFrame n u) k v (z + c, g • p) =
      s • (q * frameDeriv (coverFrame n u) k v (z, p) * q⁻¹) := by
    obtain ⟨h1, h2⟩ := mfderiv_coverFrame (n := n) (u := u) c g k (z, p)
    refine (frameDeriv_eq_of_mfderiv h1 h2 (hv _)).symm.trans (Eq.trans ?_ (frameDeriv_clm_apply
      (coverFrame n u) k (s • ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q q⁻¹) (hv (z, p))))
    exact congrArg (fun f => frameDeriv (coverFrame n u) k f (z, p)) (funext fun x => hvq x.1 x.2)
  have h2 : ∀ x : ℍ[ℝ], q⁻¹ * (q * x) = x := fun x => inv_mul_cancel_left₀ hq x
  simp only [gaugeTransform, h1, hA, hvq, smul_inv₀, mul_inv_rev, inv_inv, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_inv_cancel₀ hs, one_smul, mul_add, add_mul, mul_assoc, h2]

/-- The inverse of the gauge transformation of the right end. -/
private theorem contMDiff_inv_rightGauge (a : Fin 2 → ℤˣ) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun z : ℂ × curveRoots.Cover => (rightGauge a z.1.im z.2)⁻¹ := fun z => by
  have h0 : rightGauge a z.1.im z.2 ≠ 0 :=
    norm_ne_zero_iff.1 (norm_rightGauge a z.1.im z.2 ▸ one_ne_zero)
  have h1 : ContDiffAt ℝ ∞ Inv.inv (rightGauge a z.1.im z.2) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ h0)
  exact ContDiffAt.comp_contMDiffAt (f := fun z : ℂ × curveRoots.Cover => rightGauge a z.1.im z.2)
    h1 (contMDiff_rightGauge a z)

/-- **The gauge transformation of the right end** preserves the connections and the elements of the
cokernel. -/
theorem IsCoverField.gaugeTransform {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} (h : IsCoverField hn a A w) :
    IsCoverField hn a
      (gaugeTransform (coverFrame n u) (fun z => (rightGauge a z.1.im z.2)⁻¹) A)
        fun z => twistForm (fun z : ℂ × curveRoots.Cover => rightGauge a z.1.im z.2) z (w z) := by
  have hg := contMDiff_rightGauge a
  have hv := contMDiff_inv_rightGauge a
  have hvd := hv.mdifferentiable (by simp)
  have h0 : ∀ z : ℂ × curveRoots.Cover, rightGauge a z.1.im z.2 ≠ 0 := fun z =>
    norm_ne_zero_iff.1 (norm_rightGauge a z.1.im z.2 ▸ one_ne_zero)
  have h1 : ∀ z : ℂ × curveRoots.Cover, ‖(rightGauge a z.1.im z.2)⁻¹‖ = 1 := fun z => by
    rw [norm_inv, norm_rightGauge, inv_one]
  have he := isLocalFrameOn_coverFrame hn
  have hq : ∀ g : Fin 2 → ℤˣ, pairTwist g ≠ 0 := fun g =>
    norm_ne_zero_iff.1 (norm_pairTwist g ▸ one_ne_zero)
  have hre : ∀ k z, (PropertyP.gaugeTransform (coverFrame n u)
      (fun z => (rightGauge a z.1.im z.2)⁻¹) A k z).re = 0 := fun k z =>
    re_gaugeTransform_of_contMDiffOn isOpen_univ hv.contMDiffOn (fun y _ => h1 y) (mem_univ z) k
      (h.re_eq k z)
  exact
  { contMDiff_connection k := by
      simpa using contMDiff_smul_gaugeTransform he isOpen_univ hv.contMDiffOn (fun y _ => h1 y)
        (contMDiff_const (c := (1 : ℝ))) (subset_univ _) h.contMDiff_connection k
    contMDiff_form := fun z => (contMDiffAt_twistForm (hg z) (h0 z)).clm_apply (h.contMDiff_form z)
    re_eq := hre
    mem z i := by
      rw [twistForm_apply, re_mul_comm, inv_mul_cancel_left₀ (h0 z)]
      exact h.mem z i
    isNormalFree := ⟨fun z => by simp [h.isNormalFree.apply_zero z], fun z => by
      have h2 := congrArg (fun q => rightGauge a z.1.im z.2 * q * (rightGauge a z.1.im z.2)⁻¹)
        (h.isNormalFree.sum_smul z)
      simpa only [twistForm_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        mul_zero, zero_mul] using h2⟩
    selfDualCurvature_eq j z := by
      rw [selfDualCurvature_gaugeTransform he hv (fun z => inv_ne_zero (h0 z))
        h.contMDiff_connection, h.selfDualCurvature_eq, mul_zero, zero_mul]
    deformationAdjointAt_eq z := by
      have h2 : PropertyP.gaugeTransform (coverFrame n u) (fun z => rightGauge a z.1.im z.2)
          (PropertyP.gaugeTransform (coverFrame n u) (fun z => (rightGauge a z.1.im z.2)⁻¹) A) =
            A := by
        rw [← gaugeTransform_mul hvd (hg.mdifferentiable (by simp)) fun z => inv_ne_zero (h0 z)]
        exact (congrArg (fun v => PropertyP.gaugeTransform (coverFrame n u) v A)
          (funext fun z => inv_mul_cancel₀ (h0 z))).trans (gaugeTransform_one A)
      rw [deformationAdjointAt_twistForm (hg z) (h0 z) (fun k => hre k z) (fun k => h.re_eq k z)
        (fun k => (congrFun (congrFun h2 k) z).symm) (h.contMDiff_form.mdifferentiableAt (by simp)),
        h.deformationAdjointAt_eq, map_zero]
    connection_smul k g z p := by
      have h2 := gaugeTransform_comp (n := n) (u := u) (c := 0) (g := g) (A := A) (k := k) (z := z)
        (p := p) hvd (hq g) one_ne_zero (fun z p => by
          simp [rightGauge_smul, mul_inv_rev, mul_assoc])
        (by rw [add_zero, h.connection_smul])
      rwa [add_zero] at h2
    form_smul g z p := by
      ext i : 1
      simp only [twistForm_apply, rightGauge_smul, h.form_smul, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left₀ (hq g)]
    connection_add_I k z p := by
      have h2 := gaugeTransform_comp (n := n) (u := u) (c := I) (g := a) (A := A) (k := k) (z := z)
        (p := p) hvd one_ne_zero (neg_ne_zero.2 one_ne_zero) (fun z p => by
          simp [rightGauge_add_one])
        (by simp [h.connection_add_I])
      simpa using h2
    form_add_I z p := by
      ext i : 1
      simp [rightGauge_add_one, h.form_add_I, inv_neg] }

/-- **The transformed connection** is exponentially small on the right. -/
theorem HasFlatEnds.norm_gaugeTransform_le {K δ : ℝ} (hA : HasFlatEnds n u a K δ A) (k : Fin 4)
    {z : ℂ × curveRoots.Cover} (hz : 2 ≤ z.1.re) :
    ‖gaugeTransform (coverFrame n u) (fun z => (rightGauge a z.1.im z.2)⁻¹) A k z‖ ≤
      K * Real.exp (-(δ * |z.1.re|)) := by
  have h0 : rightGauge a z.1.im z.2 ≠ 0 :=
    norm_ne_zero_iff.1 (norm_rightGauge a z.1.im z.2 ▸ one_ne_zero)
  have h1 : gaugeTransform (coverFrame n u) (fun z => (rightGauge a z.1.im z.2)⁻¹) A k z =
      (rightGauge a z.1.im z.2 * A k z - frameDeriv (coverFrame n u) k
        (fun z => rightGauge a z.1.im z.2) z) * (rightGauge a z.1.im z.2)⁻¹ := by
    rw [gaugeTransform, frameDeriv_inv ((contMDiff_rightGauge a).mdifferentiable (by simp) z) h0,
      inv_inv, mul_neg, mul_assoc (_)⁻¹, mul_inv_cancel_left₀ h0, sub_mul, sub_eq_add_neg]
  rw [h1, norm_mul, norm_inv, norm_rightGauge, inv_one, mul_one]
  exact hA.right k hz

end FurtherProofs.PropertyP
