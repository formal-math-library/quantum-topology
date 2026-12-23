/-
The two-form of the parametrix in polar coordinates at the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FaceValue
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.AngularVertical
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairForm
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.HodgeTranspose
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The parametrix in polar coordinates

The parametrix of the Hodge system, as a two-form on pairs of points in orthonormal frames, is
`r ^ (-2)` times a smooth form in polar coordinates `(y, r, u)`.  That form and its first
derivative in `r` vanish at `r = 0`, because the leading term is Clifford multiplication by a
multiple of the radial vector, so the two-form extends smoothly across depth zero.  On two vectors
of the face, the second vertical, its value is minus the solid angle of the covariant differences,
which is minus the angular form.

## Main definitions

* `Gauge.AxelrodSinger.parametrixForm`: the two-form.

## Main results

* `Gauge.AxelrodSinger.leadingTerm_hodge_eq_vecClifford`: the leading term.
* `Gauge.AxelrodSinger.exists_polar_parametrixForm`: the extension and its value.
* `Gauge.AxelrodSinger.exists_polar_parametrixForm_angular`: its value as the angular form of a
  framing.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Division

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A smooth function is its value on the face plus the depth times a smooth function, which is
on the face the derivative in the depth. -/
theorem exists_eq_add_depth_smul {f : PolarSpace → V} (hf : ContDiff ℝ ∞ f) :
    ∃ g : PolarSpace → V, ContDiff ℝ ∞ g ∧
      (∀ q, f q = f (polarFace q) + q.2.1 • g q) ∧
      ∀ q, g (polarFace q) = fderiv ℝ f (polarFace q) ((0, 1, 0) : PolarSpace) := by
  set e : PolarSpace := (0, 1, 0) with he
  have hline : ∀ (q : PolarSpace) (t : ℝ), polarFace q + t • e = (q.1, t, q.2.2) := fun q t => by
    simp [e]
  set g : PolarSpace → V :=
    fun q => ∫ t in (0 : ℝ)..1, fderiv ℝ f (polarFace q + (t * q.2.1) • e) e with hg
  have hD : ContDiff ℝ ∞ fun q => fderiv ℝ f q e :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨g, ?_, fun q => ?_, fun q => ?_⟩
  · refine contDiff_intervalIntegral_of_contDiff
      (ψ := fun q t => fderiv ℝ f (polarFace q + (t * q.2.1) • e) e) (hD.comp ?_)
    exact ((polarFace.contDiff.comp contDiff_fst).add
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).smul
        contDiff_const))
  · set γ : ℝ → V := fun t => f (polarFace q + (t * q.2.1) • e) with hγ
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ
        (q.2.1 • fderiv ℝ f (polarFace q + (t * q.2.1) • e) e) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => polarFace q + (t * q.2.1) • e) (q.2.1 • e) t := by
        simpa using (((hasDerivAt_id t).mul_const q.2.1).smul_const e).const_add (polarFace q)
      have h2 := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
      rwa [map_smul] at h2
    have hc : Continuous fun t : ℝ => q.2.1 • fderiv ℝ f (polarFace q + (t * q.2.1) • e) e :=
      (hD.continuous.comp (by fun_prop)).const_smul _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at h
    have hq : γ 1 = f q := by simp only [hγ, one_mul, hline]
    have h0 : γ 0 = f (polarFace q) := by simp [hγ]
    rw [hq, h0] at h
    rw [← sub_eq_iff_eq_add'.1 h.symm]
  · simp [hg]

/-- **A smooth function vanishing to second order on the face is the square of the depth times a
smooth function**, near each point. -/
theorem exists_div_depth_sq {N : PolarSpace → V} {S : Set PolarSpace} (hS : IsOpen S)
    (hN : ContDiffOn ℝ ∞ N S) (h0 : ∀ q ∈ S, q.2.1 = 0 → N q = 0)
    (h1 : ∀ q ∈ S, q.2.1 = 0 → fderiv ℝ N q ((0, 1, 0) : PolarSpace) = 0) :
    ∃ F : PolarSpace → V, ContDiffOn ℝ ∞ F S ∧
      ∀ q ∈ S, 0 < q.2.1 → F q = (q.2.1 ^ 2)⁻¹ • N q := by
  refine exists_smooth_extension hS polarDepth _ fun q₀ hq₀ hr => ?_
  have hr0 : Continuous fun q : PolarSpace => q.2.1 := continuous_fst.comp continuous_snd
  rcases hr.eq_or_lt' with h | h
  swap
  · refine ⟨S ∩ {q | 0 < q.2.1}, hS.inter (isOpen_lt continuous_const hr0), ⟨hq₀, h⟩, _, ?_,
      fun q _ _ => rfl⟩
    exact (((contDiff_fst.comp contDiff_snd).pow 2).contDiffOn.inv
      fun q hq => pow_ne_zero 2 (ne_of_gt hq.2)).smul (hN.mono inter_subset_left)
  obtain ⟨χ, hχ, -, hχS, -, O, hO, hqO, hO1⟩ :=
    DiracSystem.exists_cutoff (isCompact_singleton (x := q₀)) hS (singleton_subset_iff.2 hq₀)
  have hN' : ContDiff ℝ ∞ fun q => χ q • N q :=
    DiracSystem.contDiff_smul_of_contDiffOn hS hχ hχS hN
  obtain ⟨M₁, hM₁, e₁, d₁⟩ := exists_eq_add_depth_smul hN'
  obtain ⟨M₂, hM₂, e₂, -⟩ := exists_eq_add_depth_smul hM₁
  have hface : polarFace q₀ = q₀ := polarFace_of_depth_eq_zero h
  refine ⟨(O ∩ S) ∩ polarFace ⁻¹' (O ∩ S),
    (hO.inter hS).inter ((hO.inter hS).preimage polarFace.continuous),
    ⟨⟨hqO rfl, hq₀⟩, by rw [mem_preimage, hface]; exact ⟨hqO rfl, hq₀⟩⟩, M₂, hM₂.contDiffOn,
    fun q hq hpos => ?_⟩
  obtain ⟨⟨hqO', hqS⟩, hπO, hπS⟩ := hq
  have hev : (fun q => χ q • N q) =ᶠ[𝓝 (polarFace q)] N :=
    (hO.eventually_mem hπO).mono fun x hx => by simp [hO1 x hx]
  have hz0 : N (polarFace q) = 0 := h0 _ hπS (by simp)
  have hz1 : fderiv ℝ (fun q => χ q • N q) (polarFace q) ((0, 1, 0) : PolarSpace) = 0 := by
    rw [hev.fderiv_eq]
    exact h1 _ hπS (by simp)
  have hq1 : N q = χ q • N q := by simp [hO1 q hqO']
  rw [polarDepth_apply] at hpos
  rw [hq1, e₁ q, hz0, smul_zero, zero_add, e₂ q, d₁ q, hz1, zero_add, smul_smul, smul_smul]
  field_simp
  simp

end Division

section Algebra

open FormCoeff

variable {A : ℝ → Coeff 3 →L[ℝ] Coeff 3} {A' : Coeff 3 →L[ℝ] Coeff 3}
  {U V : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
  {U' V' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t : ℝ}

/-- The derivative of the two-form of a varying operator on varying vectors. -/
theorem hasDerivAt_pairForm (hA : HasDerivAt A A' t) (hU : HasDerivAt U U' t)
    (hV : HasDerivAt V V' t) :
    HasDerivAt (fun r => pairForm (A r) ![U r, V r])
      (pairForm A' ![U t, V t] + pairForm (A t) ![U', V t] + pairForm (A t) ![U t, V']) t := by
  have f1 := fun {W : ℝ → E₃ × E₃} {W' : E₃ × E₃} (hW : HasDerivAt W W' t) =>
    (ContinuousLinearMap.fst ℝ E₃ E₃).hasFDerivAt.comp_hasDerivAt t hW
  have f2 := fun {W : ℝ → E₃ × E₃} {W' : E₃ × E₃} (hW : HasDerivAt W W' t) =>
    (ContinuousLinearMap.snd ℝ E₃ E₃).hasFDerivAt.comp_hasDerivAt t hW
  have v := fun {W : ℝ → E₃} {W' : E₃} (hW : HasDerivAt W W' t) =>
    vecWedge.hasFDerivAt.comp_hasDerivAt t hW
  have top := fun {W : ℝ → Coeff 3} {W' : Coeff 3} (hW : HasDerivAt W W' t) =>
    topCoeff.hasFDerivAt.comp_hasDerivAt t hW
  have one := hasDerivAt_const t oneCoeff
  have h := (((top ((v (f2 hU)).clm_apply ((v (f2 hV)).clm_apply (hA.clm_apply one)))).add
    (top ((v (f2 hU)).clm_apply (hA.clm_apply ((v (f1 hV)).clm_apply one))))).sub
    (top ((v (f2 hV)).clm_apply (hA.clm_apply ((v (f1 hU)).clm_apply one))))).add
    (top (hA.clm_apply ((v (f1 hU)).clm_apply ((v (f1 hV)).clm_apply one))))
  simp only [pairForm_apply]
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    map_add, map_zero, add_zero]
  ring

/-- The two-form of Clifford multiplication composed with a derivation. -/
theorem pairForm_derivation_vecClifford {O : E₃ →L[ℝ] E₃}
    (hO : ∀ i j, O (EuclideanSpace.single i 1) j = -O (EuclideanSpace.single j 1) i)
    (w : EuclideanSpace ℝ (Fin 3))
    (u u' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pairForm ((derivation O).comp (vecClifford w)) ![u, u'] =
      Manifold.spaceVolume ![w, O u.2, u'.2 - u'.1] +
        Manifold.spaceVolume ![w, u.2 - u.1, O u'.2] := by
  have h : pairForm ((derivation O).comp (vecClifford w)) ![u, u'] =
      pairForm (vecClifford w) ![(0, O u.2), u'] + pairForm (vecClifford w) ![u, (0, O u'.2)] := by
    simp only [pairForm_derivation_comp hO, pairForm_apply, map_zero, zero_apply]
    ring
  rw [h, pairForm_vecClifford, pairForm_vecClifford, sub_zero, sub_zero]

/-- A volume with two multiples of one vector vanishes. -/
theorem spaceVolume_smul_smul (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    Manifold.spaceVolume ![a • x, b • x, y] = 0 ∧ Manifold.spaceVolume ![a • x, y, b • x] = 0 ∧
      Manifold.spaceVolume ![y, a • x, b • x] = 0 := by
  simp only [spaceVolume_eq_coord, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {c : M}

open Parametrix FormCoeff Gauge.Symbol

variable (g o c) in
/-- **The two-form of the parametrix**: in the coordinates of the chart at both points, the form
of the kernel in orthonormal frames over the density at the first point. -/
def parametrixForm
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Coeff 3 →L[ℝ] Coeff 3)
    (w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (pairForm ((hodgeDensity g o c w.1)⁻¹ • K w.1 (w.2 - w.1))).compContinuousLinearMap
    ((Manifold.positiveFrameInChart g o c w.1).inverse.prodMap
      (Manifold.positiveFrameInChart g o c w.2).inverse)

/-- The vector whose Clifford multiplication is the leading term over the density. -/
def leadingVector (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(4 * Real.pi * ‖z‖ ^ 3)⁻¹ • z

/-- **The leading term is Clifford multiplication by the solid angle vector.** -/
theorem leadingTerm_hodge_eq_vecClifford {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) c).target) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y z =
      hodgeDensity g o c y •
        vecClifford (leadingVector ((Manifold.positiveFrameInChart g o c y).inverse z)) := by
  have hi := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hy
  set L := Manifold.positiveFrameInChart g o c y with hL
  set J := L.inverse with hJ
  have hJsum : ∀ v k, ∑ i, v i * J (EuclideanSpace.single i 1) k = J v k := fun v k => by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v, map_sum]
    simp
  have hpair : ∀ v w, pairing (hodgeMetric g o c) y v w = ⟪J v, J w⟫ := fun v w => by
    simp only [pairing, hodgeMetric, ← hL, ← hJ, PiLp.inner_apply, Real.inner_apply]
    rw [Finset.sum_congr (s₂ := Finset.univ) rfl fun k _ =>
      congrArg₂ (· * ·) (hJsum v k).symm (hJsum w k).symm]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hr : radius (hodgeMetric g o c) y z = ‖J z‖ := by
    rw [radius, hpair, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsum : ∑ i, pairing (hodgeMetric g o c) y z (EuclideanSpace.single i 1) •
      Manifold.operatorSymbol g o c i y = vecClifford (J z) := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [Manifold.operatorSymbol, stdBasis_three, _root_.sum_apply, _root_.smul_apply,
      vecClifford_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have h : J z k = ⟪J z, J (L (EuclideanSpace.single k 1))⟫ := by
      rw [hi.inverse_apply_self]
      simp [EuclideanSpace.inner_single_right]
    rw [h, ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (L (EuclideanSpace.single k 1)),
      map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hpair, real_inner_smul_right, Pi.single_apply, mul_comm]
  have hJz : J z ≠ 0 := fun h => hz (by rw [← hi.self_apply_inverse z, ← hJ, h, map_zero])
  rw [leadingTerm_hodge_eq hy hz, hsum, hr, leadingVector, map_smul, smul_smul,
    show |(Manifold.positiveFrameInChart g o c y).det|⁻¹ = hodgeDensity g o c y from rfl]
  congr 1
  have hn : ‖J z‖ ≠ 0 := norm_ne_zero_iff.2 hJz
  rw [zpow_neg, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- The leading vector is smooth away from zero. -/
theorem contDiffAt_leadingVector {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ leadingVector z :=
  (((contDiffAt_const.mul ((contDiffAt_norm ℝ hz).pow 3)).inv (mul_ne_zero (by positivity)
    (pow_ne_zero 3 (norm_ne_zero_iff.2 hz)))).neg).smul contDiffAt_id

variable {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Coeff 3 →L[ℝ] Coeff 3}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → Coeff 3 →L[ℝ] Coeff 3}

/-- The differential of polar coordinates. -/
theorem hasFDerivAt_polarMap (q : PolarSpace) :
    DifferentiableAt ℝ (Manifold.polarMap : PolarSpace → E₃ × E₃) q ∧
      ∀ a : PolarSpace, fderiv ℝ (Manifold.polarMap : PolarSpace → E₃ × E₃) q a =
        (a.1, a.1 + (q.2.1 • a.2.2 + a.2.1 • q.2.2)) := by
  have hs : HasFDerivAt (fun q : PolarSpace => q.2) (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃)) q :=
    hasFDerivAt_snd
  have h : HasFDerivAt (Manifold.polarMap : PolarSpace → E₃ × E₃) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_fst (𝕜 := ℝ)).fun_add
      (HasFDerivAt.fun_smul hs.fst hs.snd))
  refine ⟨h.differentiableAt, fun a => ?_⟩
  rw [h.fderiv]
  simp

/-- **The first order at the face**: the value and the derivative in the depth of the kernel and
of the frames along a radial line. -/
theorem exists_polar_firstOrder (h : IsHodgeParametrix g o c K R P) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) c).target) {u : E₃} (hu : u ≠ 0) :
    ∃ (κ : ℝ) (Ω Γ : E₃ →L[ℝ] E₃ →L[ℝ] E₃) (w₁ : E₃),
      (∀ v i j, Ω v (EuclideanSpace.single i 1) j = -Ω v (EuclideanSpace.single j 1) i) ∧
      (∀ v w, Γ v w = Γ w v) ∧
      (∀ v x, fderiv ℝ (Manifold.positiveFrameInChart g o c) y v x +
          Γ v (Manifold.positiveFrameInChart g o c y x) =
        Manifold.positiveFrameInChart g o c y (Ω v x)) ∧
      κ = -(4 * Real.pi * ‖(Manifold.positiveFrameInChart g o c y).inverse u‖ ^ 3)⁻¹ ∧
      (hodgeDensity g o c y)⁻¹ • P (y, 0, u) =
        vecClifford (κ • (Manifold.positiveFrameInChart g o c y).inverse u) ∧
      HasDerivAt (fun r => (hodgeDensity g o c y)⁻¹ • P (y, r, u))
        ((derivation (Ω u)).comp
         (vecClifford (κ • (Manifold.positiveFrameInChart g o c y).inverse u)) + vecClifford w₁) 0 ∧
      ∀ a : PolarSpace, HasDerivAt
        (fun r : ℝ => ((Manifold.positiveFrameInChart g o c y).inverse a.1,
          (Manifold.positiveFrameInChart g o c (y + r • u)).inverse
            (a.1 + (r • a.2.2 + a.2.1 • u))))
        ((0 : E₃), (Manifold.positiveFrameInChart g o c y).inverse a.2.2 +
          ((Manifold.positiveFrameInChart g o c y).inverse (Γ u (a.1 + a.2.1 • u)) -
            Ω u ((Manifold.positiveFrameInChart g o c y).inverse (a.1 + a.2.1 • u)))) 0 := by
  set T := (extChartAt (𝓡 3) c).target with hT'
  have hT : IsOpen T := isOpen_extChartAt_target c
  set Lf := Manifold.positiveFrameInChart g o c with hLf
  set J := fun y => (Lf y).inverse with hJ
  have hi : ∀ y ∈ T, (Lf y).IsInvertible :=
    fun y hy => Manifold.isInvertible_positiveFrameInChart hy
  have hLd : ∀ y ∈ T, ContDiffAt ℝ ∞ Lf y := fun y hy =>
    (Manifold.contDiffOn_positiveFrameInChart c).contDiffAt (hT.mem_nhds hy)
  have hJd : ∀ y ∈ T, ContDiffAt ℝ ∞ J y := fun y hy =>
    (hi y hy).contDiffAt_map_inverse.comp y (hLd y hy)
  set ρ := hodgeDensity g o c with hρ
  obtain ⟨-, hρp⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  obtain ⟨Ω, Ω', Γ, hΓ, hsym, hzero, hder, hskew, hrel⟩ :=
    exists_hodge_connection (g := g) (o := o) hy
  have hρy := (hρp y hy).ne'
  have hlead : (ρ y)⁻¹ • P (y, 0, u) = vecClifford (leadingVector (J y u)) := by
    simp only [h.polar_zero y hy u hu, leadingTerm_hodge_eq_vecClifford hy hu, smul_smul]
    rw [inv_mul_cancel₀ hρy, one_smul]
  have hJu : J y u ≠ 0 := fun h0 =>
    hu (by rw [← (hi y hy).self_apply_inverse u, show (Lf y).inverse u = J y u from rfl, h0,
      map_zero])
  set W : E₃ → E₃ := fun z => leadingVector (J y z) with hW
  have hWd : HasFDerivAt W (fderiv ℝ W u) u :=
    ((contDiffAt_leadingVector hJu).comp u (J y).contDiff.contDiffAt).differentiableAt
      (by simp) |>.hasFDerivAt
  refine ⟨_, Ω', Γ, (1 / 2 : ℝ) • fderiv ℝ W u (Γ u u), hskew, hΓ, hrel, rfl, hlead, ?_,
    fun a => ?_⟩
  · have hline : ContDiffAt ℝ ∞ (fun r : ℝ => P (y, r, u)) 0 :=
      ContDiffAt.comp (0 : ℝ) (h.smooth_polar.contDiffAt
        (((hT.preimage (continuous_fst (X := E₃) (Y := ℝ × E₃))).inter
          ((isOpen_compl_singleton (x := (0 : E₃))).preimage (continuous_snd.comp
            (continuous_snd (X := E₃) (Y := ℝ × E₃))))).mem_nhds
              (⟨hy, hu⟩ : (y, (0 : ℝ), u) ∈ Prod.fst ⁻¹' T ∩ {q : PolarSpace | q.2.2 ≠ 0})))
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    have hP := (hline.differentiableAt (by simp)).hasDerivAt.const_smul (ρ y)⁻¹
    refine hP.congr_deriv ?_
    have hd : fderiv ℝ (leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y) u
        (Γ u u) = ρ y • vecClifford (fderiv ℝ W u (Γ u u)) := by
      have hev : leadingTerm (hodgeMetric g o c) (Manifold.operatorSymbol g o c) y =ᶠ[𝓝 u]
          fun z => ρ y • vecClifford (W z) :=
        Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hu) fun z hz =>
          leadingTerm_hodge_eq_vecClifford hy hz
      have hc := (vecClifford.hasFDerivAt.comp u hWd).const_smul (ρ y)
      rw [hev.fderiv_eq, show (fun z => ρ y • vecClifford (W z)) = ρ y • (⇑vecClifford ∘ W) from
        rfl, hc.fderiv]
      rfl
    rw [h.polar_deriv y hy Ω Γ hsym hzero hΓ u hu, hder, hd,
      leadingTerm_hodge_eq_vecClifford hy hu, ContinuousLinearMap.mul_def, smul_add,
      ContinuousLinearMap.comp_smul]
    show _ = (derivation (Ω' u)).comp (vecClifford (leadingVector (J y u))) +
      vecClifford ((1 / 2 : ℝ) • fderiv ℝ W u (Γ u u))
    simp only [smul_smul]
    rw [inv_mul_cancel₀ hρy, one_smul]
    congr 1
    rw [map_smul]
    congr 1
    field_simp
    exact div_self hρy
  · have hJ0 : HasFDerivAt J (fderiv ℝ J y) y :=
      ((hJd y hy).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun r : ℝ => y + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hx : HasDerivAt (fun r : ℝ => a.1 + (r • a.2.2 + a.2.1 • u)) a.2.2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a.2.2).add_const
        (a.2.1 • u)).const_add a.1
    have h2 : HasDerivAt (fun r : ℝ => J (y + r • u)) (fderiv ℝ J y u) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := J) (0 : ℝ) (by simpa using hJ0) hl
    refine (hasDerivAt_const (0 : ℝ) (J y a.1)).prodMk ((h2.clm_apply hx).congr_deriv ?_)
    simp only [zero_smul, add_zero, zero_add]
    rw [fderiv_inverse_frame ((hLd y hy).differentiableAt (by simp)) (hi y hy) hrel, add_comm]

/-- **The two-form of the parametrix extends to depth zero**, and on two vectors of the face, the
second vertical, it is minus the solid angle of the covariant differences in the frame. -/
theorem exists_polar_parametrixForm (h : IsHodgeParametrix g o c K R P) :
    ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ F {q | q.1 ∈ (extChartAt (𝓡 3) c).target ∧
        (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target ∧ q.2.2 ≠ 0} ∧
      (∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target →
        (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → 0 < q.2.1 →
        F q = (parametrixForm g o c K (Manifold.polarMap q)).compContinuousLinearMap
          (fderiv ℝ Manifold.polarMap q)) ∧
      ∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → q.2.1 = 0 →
        ∃ Ω Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3),
          (∀ v i j, Ω v (EuclideanSpace.single i 1) j = -Ω v (EuclideanSpace.single j 1) i) ∧
          (∀ v w, Γ v w = Γ w v) ∧
          (∀ v x, fderiv ℝ (Manifold.positiveFrameInChart g o c) q.1 v x +
              Γ v (Manifold.positiveFrameInChart g o c q.1 x) =
            Manifold.positiveFrameInChart g o c q.1 (Ω v x)) ∧
          ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
            F q ![a, b] = -Manifold.solidAngleForm
              ((Manifold.positiveFrameInChart g o c q.1).inverse q.2.2)
              ![(Manifold.positiveFrameInChart g o c q.1).inverse (a.2.2 + Γ q.2.2 a.1),
                (Manifold.positiveFrameInChart g o c q.1).inverse b.2.2] := by
  set T := (extChartAt (𝓡 3) c).target with hT'
  have hT : IsOpen T := isOpen_extChartAt_target c
  set Lf := Manifold.positiveFrameInChart g o c with hLf
  set J := fun y => (Lf y).inverse with hJ
  have hi : ∀ y ∈ T, (Lf y).IsInvertible :=
    fun y hy => Manifold.isInvertible_positiveFrameInChart hy
  have hLd : ∀ y ∈ T, ContDiffAt ℝ ∞ Lf y := fun y hy =>
    (Manifold.contDiffOn_positiveFrameInChart c).contDiffAt (hT.mem_nhds hy)
  have hJd : ∀ y ∈ T, ContDiffAt ℝ ∞ J y := fun y hy =>
    (hi y hy).contDiffAt_map_inverse.comp y (hLd y hy)
  set ρ := hodgeDensity g o c with hρ
  obtain ⟨hρs, hρp⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  set D : Set PolarSpace := {q | q.1 ∈ T ∧ (Manifold.polarMap q).2 ∈ T ∧ q.2.2 ≠ 0} with hD
  have hpc : ContDiff ℝ ∞ (Manifold.polarMap : PolarSpace → E₃ × E₃) :=
    contDiff_fst.prodMk (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).smul
      (contDiff_snd.comp contDiff_snd)))
  have hDo : IsOpen D := (hT.preimage continuous_fst).inter
    ((hT.preimage (continuous_snd.comp hpc.continuous)).inter
      (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))
  set A : PolarSpace → Coeff 3 →L[ℝ] Coeff 3 := fun q => (ρ q.1)⁻¹ • P q with hA
  set S : PolarSpace → PolarSpace →L[ℝ] E₃ × E₃ := fun q =>
    ((J q.1).prodMap (J (Manifold.polarMap q).2)).comp (fderiv ℝ Manifold.polarMap q) with hS
  set N : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ :=
    fun q => (pairForm (A q)).compContinuousLinearMap (S q) with hN
  have hSd : ContDiffOn ℝ ∞ S D := fun q hq => by
    have h1 : ContDiffAt ℝ ∞ (fun q : PolarSpace => J q.1) q :=
      (hJd _ hq.1).comp q contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : PolarSpace => J (Manifold.polarMap q).2) q :=
      ContDiffAt.comp (f := fun q : PolarSpace => (Manifold.polarMap q).2) q (hJd _ hq.2.1)
        (contDiff_snd.comp hpc).contDiffAt
    exact (((ContinuousLinearMap.prodMapL ℝ E₃ E₃ E₃ E₃).contDiff.contDiffAt.comp q
      (h1.prodMk h2)).clm_comp (hpc.contDiffAt.fderiv_right (m := ∞) (by simp))).contDiffWithinAt
  have hNd : ContDiffOn ℝ ∞ N D := by
    refine Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((pairForm.contDiff.comp_contDiffOn ?_).prodMk hSd)
    exact ((hρs.comp contDiff_fst.contDiffOn fun q hq => hq.1).inv
      fun q hq => (hρp _ hq.1).ne').smul (h.smooth_polar.mono fun q hq => ⟨hq.1, hq.2.2⟩)
  have hval : ∀ q a b, N q ![a, b] = pairForm (A q)
      ![(J q.1 a.1, J (Manifold.polarMap q).2 (a.1 + (q.2.1 • a.2.2 + a.2.1 • q.2.2))),
        (J q.1 b.1, J (Manifold.polarMap q).2 (b.1 + (q.2.1 • b.2.2 + b.2.1 • q.2.2)))] := by
    intro q a b
    refine congrArg (pairForm (A q)) (funext fun i => ?_)
    fin_cases i
    · exact congrArg ((J q.1).prodMap (J (Manifold.polarMap q).2)) ((hasFDerivAt_polarMap q).2 a)
    · exact congrArg ((J q.1).prodMap (J (Manifold.polarMap q).2)) ((hasFDerivAt_polarMap q).2 b)
  -- the face
  have key : ∀ y ∈ T, ∀ u : E₃, u ≠ 0 → ∃ (κ : ℝ) (Ω Γ : E₃ →L[ℝ] E₃ →L[ℝ] E₃) (w₁ : E₃),
      (∀ v i j, Ω v (EuclideanSpace.single i 1) j = -Ω v (EuclideanSpace.single j 1) i) ∧
      (∀ v w, Γ v w = Γ w v) ∧
      (∀ v x, fderiv ℝ Lf y v x + Γ v (Lf y x) = Lf y (Ω v x)) ∧
      κ = -(4 * Real.pi * ‖J y u‖ ^ 3)⁻¹ ∧
      A (y, 0, u) = vecClifford (κ • J y u) ∧
      HasDerivAt (fun r => A (y, r, u))
        ((derivation (Ω u)).comp (vecClifford (κ • J y u)) + vecClifford w₁) 0 ∧
      ∀ a : PolarSpace, HasDerivAt
        (fun r : ℝ => (J y a.1, J (y + r • u) (a.1 + (r • a.2.2 + a.2.1 • u))))
        ((0 : E₃), J y a.2.2 + (J y (Γ u (a.1 + a.2.1 • u)) - Ω u (J y (a.1 + a.2.1 • u))))
        0 := fun y hy u hu => exists_polar_firstOrder h hy hu
  have hpol : ∀ q : PolarSpace, q ∈ D → q.2.1 = 0 → q = (q.1, 0, q.2.2) := fun q _ h0 => by
    rw [← h0]
  have hN0 : ∀ q ∈ D, q.2.1 = 0 → N q = 0 := fun q hq h0 => by
    obtain ⟨κ, Ω, Γ, w₁, -, -, -, -, hA0, -, -⟩ := key q.1 hq.1 q.2.2 hq.2.2
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    have hmap : (Manifold.polarMap q).2 = q.1 := by simp [Manifold.polarMap, h0]
    rw [hval, hmap, h0]
    conv_lhs => rw [hpol q hq h0]
    rw [hA0, pairForm_vecClifford]
    simp only [zero_smul, zero_add, map_add, add_sub_cancel_left, map_smul]
    exact (spaceVolume_smul_smul κ _ _ _).1
  have hN1 : ∀ q ∈ D, q.2.1 = 0 → fderiv ℝ N q ((0, 1, 0) : PolarSpace) = 0 := fun q hq h0 => by
    obtain ⟨κ, Ω, Γ, w₁, hskew, -, -, -, hA0, hA1, hU⟩ := key q.1 hq.1 q.2.2 hq.2.2
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    have hline : HasDerivAt (fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace)) (0, 1, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) q.1).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) q.2.2))
    have hNq : HasDerivAt (fun r : ℝ => N (q.1, r, q.2.2) ![a, b])
        (fderiv ℝ N q ((0, 1, 0) : PolarSpace) ![a, b]) 0 :=
      (ContinuousAlternatingMap.apply ℝ PolarSpace ℝ ![a, b]).hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt (l := N) (0 : ℝ) (by
          rw [← hpol q hq h0]
          exact ((hNd.contDiffAt (hDo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt) hline)
    have hd := (hasDerivAt_pairForm hA1 (hU a) (hU b)).congr_of_eventuallyEq
      (f₁ := fun r : ℝ => N (q.1, r, q.2.2) ![a, b])
      (Eventually.of_forall fun r => hval _ a b)
    rw [hNq.unique hd, hA0, map_add, ContinuousAlternatingMap.add_apply,
      pairForm_derivation_vecClifford (hskew q.2.2), pairForm_vecClifford, pairForm_vecClifford,
      pairForm_vecClifford]
    simp only [zero_smul, zero_add, map_add, add_sub_cancel_left, map_smul, add_zero,
      (spaceVolume_smul_smul κ _ _ _).1, (spaceVolume_smul_smul κ _ _ _).2.1,
      (spaceVolume_smul_smul _ _ _ _).2.2]
    rfl
  obtain ⟨F, hF, hFN⟩ := exists_div_depth_sq hDo hNd hN0 hN1
  refine ⟨F, hF, fun q h1 h2 h3 hr => ?_, fun q h1 h3 h0 => ?_⟩
  · rw [hFN q ⟨h1, h2, h3⟩ hr]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (q.2.1 ^ 2)⁻¹ * pairForm (A q) _ = pairForm ((ρ q.1)⁻¹ • K q.1 _) _
    have hsub : (Manifold.polarMap q).2 - (Manifold.polarMap q).1 = q.2.1 • q.2.2 := by
      simp [Manifold.polarMap]
    rw [hsub, show A q = (ρ q.1)⁻¹ • (q.2.1 ^ 2 • K q.1 (q.2.1 • q.2.2)) by
      rw [h.polar q.1 h1 q.2.1 hr q.2.2 h3]]
    simp only [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    field_simp
    rfl
  obtain ⟨κ, Ω, Γ, w₁, hskew, hsym, hrel, hκ, hA0, hA1, hU⟩ := key q.1 h1 q.2.2 h3
  refine ⟨Ω, Γ, hskew, hsym, hrel, fun a b ha hb hb1 => ?_⟩
  have hq : q ∈ D := ⟨h1, by simpa [Manifold.polarMap, h0] using h1, h3⟩
  set m : ℝ → ℝ := fun r => pairForm (A (q.1, r, q.2.2))
    ![(J q.1 a.1, J (q.1 + r • q.2.2) (a.1 + (r • a.2.2 + a.2.1 • q.2.2))),
      ((0 : E₃), J (q.1 + r • q.2.2) b.2.2)] with hm
  have hJb : HasDerivAt (fun r : ℝ => J (q.1 + r • q.2.2) b.2.2)
      (fderiv ℝ J q.1 q.2.2 b.2.2) 0 := by
    have hl : HasDerivAt (fun r : ℝ => q.1 + r • q.2.2) q.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.2.2).const_add q.1
    simpa using (HasFDerivAt.comp_hasDerivAt (l := J) (0 : ℝ)
      (by simpa using ((hJd q.1 h1).differentiableAt (by simp)).hasFDerivAt) hl).clm_apply
        (hasDerivAt_const (0 : ℝ) b.2.2)
  have hm1 := hasDerivAt_pairForm hA1 (hU a)
    ((hasDerivAt_const (0 : ℝ) (0 : E₃)).prodMk hJb)
  have hm0 : m 0 = 0 := by
    simp only [hm, hA0, pairForm_vecClifford, ha, zero_smul, add_zero, sub_zero,
      FormCoeff.spaceVolume_eq_coord]
    simp
  have hslope := hm1.tendsto_slope_zero_right
  have hFc : Tendsto (fun r : ℝ => F (q.1, r, q.2.2) ![a, b]) (𝓝[>] 0) (𝓝 (F q ![a, b])) := by
    refine ((ContinuousAlternatingMap.apply ℝ PolarSpace ℝ ![a, b]).continuous.tendsto _).comp
      ((hF.continuousOn.continuousAt (hDo.mem_nhds hq)).tendsto.comp ?_)
    have hc : Continuous fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace) := by fun_prop
    simpa [← h0] using (hc.tendsto q.2.1).mono_left (nhdsWithin_le_nhds (s := Ioi q.2.1))
  have heq : (fun r : ℝ => r⁻¹ • (m (0 + r) - m 0)) =ᶠ[𝓝[>] 0]
      fun r => F (q.1, r, q.2.2) ![a, b] := by
    have hc : Continuous fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace) := by fun_prop
    have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), ((q.1, r, q.2.2) : PolarSpace) ∈ D :=
      (hc.tendsto 0).eventually (hDo.mem_nhds (by rwa [← hpol q hq h0]))
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr0
    rw [hm0, sub_zero, zero_add, hFN _ hr hr0, ContinuousAlternatingMap.smul_apply, hval, hb, hb1]
    simp only [hm, zero_smul, add_zero, zero_add, map_zero, map_smul, pairForm_apply,
      Manifold.polarMap, smul_eq_mul, map_zero, zero_apply, smul_apply]
    field_simp
  have hlim := tendsto_nhds_unique hFc (hslope.congr' heq)
  rw [hlim, map_add, ContinuousAlternatingMap.add_apply, hA0,
    pairForm_derivation_vecClifford (hskew q.2.2), pairForm_vecClifford, pairForm_vecClifford,
    pairForm_vecClifford, ha]
  simp only [zero_smul, add_zero, sub_zero, map_add, sub_self]
  rw [hκ]
  simp only [hJ, Manifold.solidAngleForm, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  erw [FormCoeff.spaceVolume_eq_coord ((Lf q.1).inverse q.2.2)]
  simp only [FormCoeff.spaceVolume_eq_coord, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
  ring

/-- **The polar extension of the parametrix restricts to minus the angular form** of an
orthonormal framing on two vectors of the face, the second vertical. -/
theorem exists_polar_parametrixForm_angular (h : IsHodgeParametrix g o c K R P)
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsOrthonormalFraming g o τ) :
    ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ F {q | q.1 ∈ (extChartAt (𝓡 3) c).target ∧
        (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target ∧ q.2.2 ≠ 0} ∧
      (∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target →
        (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → 0 < q.2.1 →
        F q = (parametrixForm g o c K (Manifold.polarMap q)).compContinuousLinearMap
          (fderiv ℝ Manifold.polarMap q)) ∧
      ∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → q.2.1 = 0 →
        ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
          F q ![a, b] = -angularForm (fun q => Manifold.framedDirection c τ (q.1, q.2.2))
            (polarConnection hτ.smooth c) q ![a, b] := by
  obtain ⟨F, hF, hoff, hface⟩ := exists_polar_parametrixForm h
  refine ⟨F, hF, hoff, fun q hq hu h0 a b ha hb hb1 => ?_⟩
  obtain ⟨Ω, Γ, hskew, hsym, hrel, hval⟩ := hface q hq hu h0
  rw [hval a b ha hb hb1, hτ.angularForm_vertical hq hu hskew hsym hrel a b hb1]

end Gauge.AxelrodSinger

end
