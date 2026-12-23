/-
The tangent planes of a holomorphic curve near a critical point.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.ZeroOrder
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Tangent planes at critical points

The derivatives of a holomorphic curve in the two coordinate directions solve the linearised
equation, and the second is `i` times the first.  So the first solves a complex linear equation, and
near a critical point it is a power of the coordinate times a smooth vector field without zeros: the
tangent planes have a limit at the critical point.

## Main results

* `HolomorphicCurve.IsHolomorphicOn.exists_fderiv_eq`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace HolomorphicCurve

/-- A real linear map at a vector where it respects the multiplication by `i`, as a sum over the
coordinates. -/
private theorem apply_eq_sum {d : ℕ} (N : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) {k : Fin d → ℂ}
    (h : N (Complex.I • k) = Complex.I • N k) (i : Fin d) :
    N k i = ∑ j, (N (Pi.single j 1) i - Complex.I * N (Complex.I • Pi.single j 1) i) / 2 * k j := by
  have h1 (w : Fin d → ℂ) : N w i = ∑ j, ((w j).re * N (Pi.single j 1) i +
      (w j).im * N (Complex.I • Pi.single j 1) i) := by
    have h2 : w = ∑ j, ((w j).re • (Pi.single j 1 : Fin d → ℂ) +
        (w j).im • Complex.I • (Pi.single j 1 : Fin d → ℂ)) := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · simp
    conv_lhs => rw [h2]
    simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul]
  have h2 := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul] at h2
  have h3 : N k i = (N k i - Complex.I * N (Complex.I • k) i) / 2 := by
    rw [h2]
    linear_combination (N k i / 2) * Complex.I_mul_I
  rw [h3, h1 k, h1 (Complex.I • k), Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h4 : k j = (k j).re + (k j).im * Complex.I := (Complex.re_add_im _).symm
  conv_rhs => rw [h4]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_sub, Complex.mul_im, zero_add, Complex.ofReal_neg]
  linear_combination ((k j).im * N (Complex.I • Pi.single j 1) i / 2) * Complex.I_mul_I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E →L[ℝ] E} {X : Set E} {f : ℂ → E} {Ω : Set ℂ} {z₀ : ℂ}

omit [FiniteDimensional ℝ E] in
/-- The equation that the derivatives of a holomorphic curve in the two coordinate directions
solve. -/
private theorem linearised_eq_zero (hX : IsOpen X) (hJ : ContDiffOn ℝ ∞ J X) (hΩ : IsOpen Ω)
    (hf : IsHolomorphicOn J f Ω) (hfX : MapsTo f Ω X) {z : ℂ} (hz : z ∈ Ω) (u : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ f z u) z 1 +
        J (f z) (fderiv ℝ (fun z => fderiv ℝ f z u) z Complex.I) +
      fderiv ℝ J (f z) (fderiv ℝ f z u) (fderiv ℝ f z Complex.I) = 0 := by
  set D : ℂ → ℂ →L[ℝ] E := fderiv ℝ f
  have hD : ContDiffOn ℝ ∞ D Ω := hf.1.fderiv_of_isOpen hΩ (by simp)
  have hDz : HasFDerivAt D (fderiv ℝ D z) z :=
    (hD.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hz)
  have hfz : HasFDerivAt f (D z) z := (hf.1.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hz)
  have hJz : HasFDerivAt J (fderiv ℝ J (f z)) (f z) :=
    (hJ.differentiableOn (by simp)).hasFDerivAt (hX.mem_nhds (hfX hz))
  have h1 (w : ℂ) : HasFDerivAt (fun y => D y w) _ z := hDz.clm_apply (hasFDerivAt_const w z)
  have hs (w w' : ℂ) : fderiv ℝ D z w w' = fderiv ℝ D z w' w :=
    (hf.1.contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) w w'
  have h2 := ((h1 1).add ((hJz.comp z hfz).clm_apply (h1 Complex.I))).unique
    ((hasFDerivAt_const (0 : E) z).congr_of_eventuallyEq
      ((hΩ.eventually_mem hz).mono fun y hy => hf.2 y hy))
  have h3 := congrArg (fun L => L u) h2
  rw [(h1 u).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at h3 ⊢
  rw [hs 1 u, hs Complex.I u, add_assoc]
  exact h3

/-- **The tangent planes at a critical point.**  The derivative of a holomorphic curve is a power of
the coordinate times the complex multiples of a smooth vector field without zeros. -/
theorem IsHolomorphicOn.exists_fderiv_eq (hX : IsOpen X) (hJ : ContDiffOn ℝ ∞ J X)
    (hJ2 : ∀ x ∈ X, ∀ v, J x (J x v) = -v) (hΩ : IsOpen Ω) (hf : IsHolomorphicOn J f Ω)
    (hfX : MapsTo f Ω X) (hz₀ : z₀ ∈ Ω) (hne : ¬∀ᶠ z in 𝓝 z₀, fderiv ℝ f z = 0) :
    ∃ (n : ℕ) (t : ℂ → E), (∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ t z) ∧ t z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, ∀ a, fderiv ℝ f z a =
        ((z - z₀) ^ n * a).re • t z + ((z - z₀) ^ n * a).im • J (f z) (t z) := by
  obtain ⟨d, L, hL⟩ := FloerAnalysis.GLUA.exists_complexFrame (J (f z₀)) (hJ2 _ (hfX hz₀))
  have hlin {z : ℂ} (hz : z ∈ Ω) (u : ℂ) := linearised_eq_zero hX hJ hΩ hf hfX hz u
  have hI {z : ℂ} (hz : z ∈ Ω) (u : ℂ) := hf.fderiv_mul_I hz (hJ2 _ (hfX hz)) u
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.1.fderiv_of_isOpen hΩ (by simp)
  set D : ℂ → ℂ →L[ℝ] E := fderiv ℝ f
  -- a complex frame along the curve
  have hK : ContDiffOn ℝ ∞ (fun z => J (f z)) Ω := hJ.comp hf.1 hfX
  let Q : ℂ → E →L[ℝ] Fin d → ℂ := fun z =>
    (L : E →L[ℝ] Fin d → ℂ).comp ((2⁻¹ : ℝ) • (1 - (J (f z₀)).comp (J (f z))))
  have hQ : ContDiffOn ℝ ∞ Q Ω := contDiffOn_const.clm_comp
    ((contDiffOn_const.sub (contDiffOn_const.clm_comp hK)).const_smul _)
  have hQ0 : Q z₀ = L := by
    ext1 w
    simp only [Q, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      one_apply_eq_self, hJ2 _ (hfX hz₀)]
    congr 1
    module
  have hQJ {z : ℂ} (hz : z ∈ Ω) (w : E) : Q z (J (f z) w) = Complex.I • Q z w := by
    simp only [Q, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      one_apply_eq_self, hJ2 _ (hfX hz), ContinuousLinearEquiv.coe_coe]
    rw [← hL]
    congr 1
    simp only [map_smul, map_sub, map_neg, hJ2 _ (hfX hz₀)]
    module
  have hQi : ∀ᶠ z in 𝓝 z₀, (Q z).IsInvertible :=
    (hQ.continuousOn.continuousAt (hΩ.mem_nhds hz₀)).eventually_mem (hQ0 ▸ L.nhds)
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 ((hΩ.eventually_mem hz₀).and hQi)
  have hR {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ (fun z => (Q z).inverse) z :=
    (hV z hz).2.contDiffAt_map_inverse.comp z (hQ.contDiffAt (hΩ.mem_nhds (hV z hz).1))
  -- the equation in the frame
  let B : ℂ → E →L[ℝ] Fin d → ℂ := fun z => fderiv ℝ Q z 1 + Complex.I • fderiv ℝ Q z Complex.I -
    (Q z).comp ((fderiv ℝ J (f z)).flip (D z Complex.I))
  have hB : ContDiffOn ℝ ∞ B Ω := by
    have h1 := hQ.fderiv_of_isOpen hΩ (m := ∞) (by simp)
    refine contDiffOn_clm_apply.2 fun w => ?_
    have h2 (u : ℂ) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ Q z u w) Ω :=
      (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (f z)) Ω :=
      (hJ.fderiv_of_isOpen hX (by simp)).comp hf.1 hfX
    exact ((h2 1).add ((h2 Complex.I).const_smul Complex.I)).sub
      (hQ.clm_apply ((h3.clm_apply contDiffOn_const).clm_apply (hD.clm_apply contDiffOn_const)))
  have hk {z : ℂ} (hz : z ∈ Ω) (u : ℂ) : dbar (fun z => Q z (D z u)) z = B z (D z u) := by
    have h1 := hΩ.mem_nhds hz
    have h2 : HasFDerivAt (fun z => Q z (D z u)) _ z :=
      ((hQ.differentiableOn (by simp)).hasFDerivAt h1).clm_apply
        (((hD.clm_apply contDiffOn_const).differentiableOn (by simp)).hasFDerivAt h1)
    have h3 := congrArg (Q z) (hlin hz u)
    rw [dbar, h2.fderiv]
    simp only [map_add, hQJ hz, map_zero] at h3
    simp only [B, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_add]
    rw [← sub_eq_zero, ← h3]
    abel
  -- the equation is complex linear on the derivatives of the curve
  let N : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun z => (B z).comp (Q z).inverse
  have hN {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ N z :=
    (hB.contDiffAt (hΩ.mem_nhds (hV z hz).1)).clm_comp (hR hz)
  set k : ℂ → Fin d → ℂ := fun z => Q z (D z 1)
  have hDI {z : ℂ} (hz : z ∈ Ω) : D z Complex.I = J (f z) (D z 1) := by
    rw [← hI hz, mul_one]
  have hNk {z : ℂ} (hz : z ∈ V) : N z (k z) = dbar k z := by
    rw [hk (hV z hz).1]
    exact congrArg (B z) ((hV z hz).2.inverse_apply_self _)
  have hkc : ContDiffOn ℝ ∞ k Ω := hQ.clm_apply (hD.clm_apply contDiffOn_const)
  have hNI {z : ℂ} (hz : z ∈ V) : N z (Complex.I • k z) = Complex.I • N z (k z) := by
    have hz' := hΩ.mem_nhds (hV z hz).1
    have h1 : (fun z => Q z (D z Complex.I)) =ᶠ[𝓝 z] fun z => Complex.I • k z := by
      filter_upwards [hz'] with y hy
      rw [hDI hy, hQJ hy]
    have h2 : HasFDerivAt (fun z => Complex.I • k z) _ z :=
      ((hkc.differentiableOn (by simp)).hasFDerivAt hz').const_smul Complex.I
    have h3 := hk (hV z hz).1 Complex.I
    rw [dbar, h1.fderiv_eq, h2.fderiv] at h3
    rw [hNk hz, dbar, smul_add, ← h1.eq_of_nhds]
    refine (congrArg (B z) ((hV z hz).2.inverse_apply_self _)).trans (h3.symm.trans ?_)
    rfl
  let Λ : Fin d → Fin d → ℂ → ℂ := fun i j z =>
    (N z (Pi.single j 1) i - Complex.I * N z (Complex.I • Pi.single j 1) i) / 2
  have hΛ (i j : Fin d) {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ (Λ i j) z := by
    have h1 (w : Fin d → ℂ) : ContDiffAt ℝ ∞ (fun z => N z w i) z :=
      contDiffAt_pi.1 ((hN hz).clm_apply contDiffAt_const) i
    exact ((h1 _).sub (contDiffAt_const.mul (h1 _))).div_const 2
  have hkΛ {z : ℂ} (hz : z ∈ V) (i : Fin d) : dbar k z i = ∑ j, Λ i j z * k z j := by
    rw [← hNk hz]
    exact apply_eq_sum (N z) (hNI hz) i
  -- maps of the plane with the same germs
  obtain ⟨k', hk', hkk⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (mem_of_superset (hΩ.mem_nhds hz₀) fun z hz => hkc.contDiffAt (hΩ.mem_nhds hz))
  choose Λ' hΛ' hΛΛ using fun i j => Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (mem_of_superset (hVo.mem_nhds hzV) fun z hz => hΛ i j hz)
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 ((hVo.eventually_mem hzV).and
    (hkk.eventuallyEq_nhds.and (eventually_all.2 fun i => eventually_all.2 fun j => hΛΛ i j)))
  have hkU : ∀ z ∈ U, ∀ i, dbar k' z i = ∑ j, Λ' i j z * k' z j := fun z hz i => by
    obtain ⟨h1, h2, h3⟩ := hU z hz
    rw [dbar, h2.fderiv_eq, h2.eq_of_nhds]
    simp only [h3]
    exact hkΛ h1 i
  have hk0 : ¬∀ᶠ z in 𝓝 z₀, k' z = 0 := fun h0 => hne (by
    filter_upwards [h0, hkk, hVo.mem_nhds hzV] with z h1 h2 h3
    have h4 : D z 1 = 0 := (hV z h3).2.injective ((h2.symm.trans h1).trans (map_zero _).symm)
    exact (hf.fderiv_eq_zero_iff (hV z h3).1).2 (by rw [hDI (hV z h3).1, h4, map_zero]))
  obtain ⟨n, g, hg, hg0, hkg⟩ := exists_eq_pow_smul_of_dbar_eq hUo hzU hk' hΛ' hkU hk0
  refine ⟨n, fun z => (Q z).inverse (g z), ?_, fun h0 => hg0 ?_, ?_⟩
  · filter_upwards [hVo.mem_nhds hzV] with z hz using (hR hz).clm_apply hg.contDiffAt
  · have h1 := congrArg (Q z₀) h0
    rwa [(hV z₀ hzV).2.self_apply_inverse, map_zero] at h1
  · filter_upwards [hUo.mem_nhds hzU] with z hz a
    obtain ⟨h1, h2, -⟩ := hU z hz
    obtain ⟨h3, h4⟩ := hV z h1
    refine h4.injective ?_
    have h5 : a.re • (1 : ℂ) + a.im • Complex.I = a := by simp [Complex.re_add_im]
    have h6 : Q z (D z 1) = (z - z₀) ^ n • g z := h2.eq_of_nhds.symm.trans (hkg z)
    have h7 : D z a = a.re • D z 1 + a.im • J (f z) (D z 1) := by
      rw [← hDI h3, ← map_smul, ← map_smul, ← map_add, h5]
    simp only [h7, map_add, map_smul, hQJ h3, h6, h4.self_apply_inverse, ← Complex.coe_smul,
      smul_smul, ← add_smul, Complex.re_add_im]
    congr 1
    linear_combination (z - z₀) ^ n * Complex.re_add_im a

end HolomorphicCurve
