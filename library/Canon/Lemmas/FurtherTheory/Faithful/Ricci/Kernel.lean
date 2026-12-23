/-
The kernel that inverts `∂̄` on equivariant maps of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrix
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# The Cauchy kernel of a unitary representation

For a cocompact group and a unitary representation the kernel `K z w` is an equivariant harmonic
map of `z` with the pole `1 / (π (z - w))` at the orbit of `w`.  It is unique, so it is a
holomorphic one-form in `w`.

## Main definitions

* `FurtherTheory.Faithful.OffOrbit`: a point off the orbit of another one.
* `FurtherTheory.Faithful.IsCauchyKernel`: the kernel.

## Main results

* `FurtherTheory.Faithful.IsCauchyKernel.moebius_right`: the kernel is equivariant as a one-form in
  the second point.
* `FurtherTheory.Faithful.IsCauchyKernel.dzbar_right`: the kernel is holomorphic in the second
  point.
* `FurtherTheory.Faithful.isCauchyKernel_sub`: the kernel is the parametrix minus the solution of an
  elliptic equation with a smooth right side.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The point is not in the orbit of `w`. -/
def OffOrbit (ι : Γ →* SL(2, ℝ)) (z w : ℂ) : Prop :=
  ∀ δ, moebius (ι δ) z ≠ w

/-- The Cauchy kernel of a representation, on the range of a projection `p`: an equivariant harmonic
map of the first point with a pole at the orbit of the second one. -/
structure IsCauchyKernel (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (p : V →L[ℂ] V)
    (K : ℂ → ℂ → V →L[ℂ] V) : Prop where
  comp_left : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, p ∘L K z w = K z w
  comp_right : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, K z w ∘L p = K z w
  moebius_left : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
    K (moebius (ι γ) z) w = (R γ : V →L[ℂ] V) ∘L K z w
  contDiffAt : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => K x.1 x.2) (z, w)
  contDiffAt_sub : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞
    (fun x : ℂ × ℂ => K x.1 x.2 - (Real.pi * (x.1 - x.2) : ℂ)⁻¹ • p) (z, z)
  harmonic : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    dz (dzbar fun y => K y w) z = 0

section Derivatives

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W']

/-- The Laplacian commutes with complex linear maps. -/
theorem dz_dzbar_clm (L : W →L[ℂ] W') {f : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    dz (dzbar fun y => L (f y)) z = L (dz (dzbar f) z) := by
  have e : (dzbar fun y => L (f y)) =ᶠ[𝓝 z] fun y => L (dzbar f y) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact (dz_clm L (hy.differentiableAt one_ne_zero)).2
  rw [(dz_congr e).1]
  exact (dz_clm L ((contDiffAt_dz hf).2.differentiableAt (by simp))).1

/-- The derivative `∂̄` of a holomorphic function vanishes. -/
theorem dzbar_eq_zero_of_differentiableAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → X} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dzbar f z = 0 := by
  rw [dzbar, (differentiableAt_complex_iff_differentiableAt_real.1 hf).2, smul_smul, I_mul_I,
    neg_one_smul, add_neg_cancel, smul_zero]

/-- The derivative `∂̄` of a difference. -/
theorem dzbar_sub {f g : ℂ → W} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dzbar (fun y => f y - g y) z = dzbar f z - dzbar g z := by
  have h := hf.prodMk hg
  refine (dz_clm (ContinuousLinearMap.fst ℂ W W - ContinuousLinearMap.snd ℂ W W) h).2.trans ?_
  exact congrArg₂ (· - ·) (dz_clm (ContinuousLinearMap.fst ℂ W W) h).2.symm
    (dz_clm (ContinuousLinearMap.snd ℂ W W) h).2.symm

/-- The Laplacian of a difference. -/
theorem dz_dzbar_sub {f g : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    dz (dzbar fun y => f y - g y) z = dz (dzbar f) z - dz (dzbar g) z := by
  have h := hf.prodMk hg
  refine (dz_dzbar_clm (ContinuousLinearMap.fst ℂ W W - ContinuousLinearMap.snd ℂ W W) h).trans ?_
  exact congrArg₂ (· - ·) (dz_dzbar_clm (ContinuousLinearMap.fst ℂ W W) h).symm
    (dz_dzbar_clm (ContinuousLinearMap.snd ℂ W W) h).symm

/-- The derivatives `∂` and `∂̄` are derivatives along complexified vectors. -/
theorem cderiv_eq_dz (f : ℂ → W) (z : ℂ) :
    cderiv ((2⁻¹ : ℂ), -(I / 2)) f z = dz f z ∧ cderiv ((2⁻¹ : ℂ), I / 2) f z = dzbar f z := by
  simp only [cderiv, fderiv_apply_eq_dz, map_neg, map_div₀, conj_I, map_inv₀, map_ofNat]
  constructor <;> match_scalars
  · linear_combination (-(1 / 2) : ℂ) * I_sq
  · linear_combination (1 / 2 : ℂ) * I_sq
  · linear_combination (1 / 2 : ℂ) * I_sq
  · linear_combination (-(1 / 2) : ℂ) * I_sq

/-- The vector `∂/∂z` of the first factor. -/
def fstVector : (ℂ × ℂ) × (ℂ × ℂ) :=
  paramVector (2⁻¹, -(I / 2))

/-- The vector `∂/∂z̄` of the first factor. -/
def fstBarVector : (ℂ × ℂ) × (ℂ × ℂ) :=
  paramVector (2⁻¹, I / 2)

/-- The Laplacian of a slice. -/
theorem dz_dzbar_slice {f : ℂ × ℂ → W} {z w : ℂ} (hf : ∀ᶠ x in 𝓝 (z, w), ContDiffAt ℝ ∞ f x) :
    dz (dzbar fun y => f (y, w)) z = cderiv fstVector (cderiv fstBarVector f) (z, w) := by
  have hc : ContinuousAt (fun y : ℂ => (y, w)) z := by fun_prop
  have e : (dzbar fun y => f (y, w)) =ᶠ[𝓝 z] fun y => cderiv fstBarVector f (y, w) := by
    filter_upwards [hc.eventually hf] with y hy
    rw [fstBarVector, cderiv_paramVector (hy.differentiableAt (by simp)), (cderiv_eq_dz _ _).2]
  rw [(dz_congr e).1, fstVector, cderiv_paramVector
    ((contDiffAt_cderiv hf.self_of_nhds).differentiableAt (by simp)), (cderiv_eq_dz _ _).1]

end Derivatives

/-- Being off the orbit is an open condition. -/
theorem OffOrbit.eventually_prod {ι : Γ →* SL(2, ℝ)} {z w : ℂ} (hO : OffOrbit ι z w)
    (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (z, w),
      x.1 ∈ upperHalfPlaneSet ∧ x.2 ∈ upperHalfPlaneSet ∧ OffOrbit ι x.1 x.2 := by
  obtain ⟨L, hL, hLn, hLU⟩ := exists_compact_between (isCompact_singleton (x := w))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hw)
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (z, w), ∀ δ ∈ S, moebius (ι δ) x.1 ≠ x.2 :=
    (Finset.eventually_all S).2 fun δ _ => by
      have hm : ContinuousAt (moebius (ι δ)) z :=
        ((contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).continuousAt
      exact ((ContinuousAt.comp (f := Prod.fst) (x := (z, w)) hm
        continuousAt_fst).ne_iff_eventually_ne continuousAt_snd).1 (hO δ)
  filter_upwards [h1, continuousAt_fst.eventually hS,
    continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz),
    continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 (hLn rfl))] with x hx hxS hxz hxw
  exact ⟨hxz, hLU hxw, fun δ e => hx δ (hxS δ (by rw [e]; exact hxw)) e⟩

namespace IsCauchyKernel

variable {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {p : V →L[ℂ] V} {K : ℂ → ℂ → V →L[ℂ] V}
  {z w : ℂ}

/-- The kernel as a map of the first point is smooth. -/
theorem contDiffAt_left (hK : IsCauchyKernel ι R p K) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) : ContDiffAt ℝ ∞ (fun y => K y w) z :=
  (hK.contDiffAt z hz w hw h).comp z (f := fun y : ℂ => (y, w)) (by fun_prop)

/-- The kernel without its pole, as a map of the first point, is smooth. -/
theorem contDiffAt_sub_left (hK : IsCauchyKernel ι R p K) (hw : w ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun y => K y w - (Real.pi * (y - w) : ℂ)⁻¹ • p) w :=
  (hK.contDiffAt_sub w hw).comp w (f := fun y : ℂ => (y, w)) (by fun_prop)

/-- **The kernel is equivariant as a one-form in the second point.** -/
theorem moebius_right [FiniteDimensional ℂ V] (hK : IsCauchyKernel ι R p K)
    (h : IsProperCocompact ι) (hp : ∀ v, (∀ γ, R γ v = v) → p v = 0)
    (hpR : ∀ γ v, p (R γ v) = R γ (p v)) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hne : OffOrbit ι z w) :
    deriv (moebius (ι γ)) w • K z (moebius (ι γ) w) = K z w ∘L (R γ⁻¹ : V →L[ℂ] V) := by
  have hγw := moebius_mem (ι γ) hw
  have hoff : ∀ {y}, y ∈ upperHalfPlaneSet → OffOrbit ι y w → OffOrbit ι y (moebius (ι γ) w) :=
    fun hy hO δ e => hO (γ⁻¹ * δ) (by
      rw [map_mul, moebius_mul _ _ hy, e, map_inv, moebius_inv_moebius _ hw])
  ext Y
  set u : ℂ → V := fun y => deriv (moebius (ι γ)) w • K y (moebius (ι γ) w) Y - K y w (R γ⁻¹ Y)
    with hu
  let L₁ : (V →L[ℂ] V) →L[ℂ] V := deriv (moebius (ι γ)) w • ContinuousLinearMap.apply ℂ V Y
  let L₂ : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V (R γ⁻¹ Y)
  have hpu : p (u z) = u z := by
    rw [hu, map_sub, map_smul, ← ContinuousLinearMap.comp_apply, hK.comp_left z hz _ hγw,
      ← ContinuousLinearMap.comp_apply, hK.comp_left z hz w hw]
  rw [← sub_eq_zero]
  change u z = 0
  rw [← hpu]
  have hm : ContDiffAt ℝ ∞ (moebius (ι γ)) w :=
    (contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  set κ : ℂ := (ι γ 1 0 : ℂ) / (Real.pi * ((ι γ 1 0 : ℂ) * w + (ι γ 1 1 : ℂ)))
  set r : ℂ → ℂ → V →L[ℂ] V := fun v y => K y v - (Real.pi * (y - v) : ℂ)⁻¹ • p with hr
  set s : ℂ → V := fun y => deriv (moebius (ι γ)) w •
    R γ⁻¹ (r (moebius (ι γ) w) (moebius (ι γ) y) Y) - r w y (R γ⁻¹ Y) + κ • R γ⁻¹ (p Y) with hs
  have hL : ∀ (L : (V →L[ℂ] V) →L[ℂ] V) {f : ℂ → V →L[ℂ] V} {y}, ContDiffAt ℝ ∞ f y →
      ContDiffAt ℝ ∞ (fun x => L (f x)) y := fun L _ y hf =>
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp y hf
  have hinv : ∀ v, R γ⁻¹ (R γ v) = v := fun v => by
    rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
      inv_mul_cancel, map_one]
    rfl
  refine hp _ fun δ => apply_eq_of_removable (s := s) h hw (fun δ y hy hO => ?_)
    (fun y hy hO => ?_) (fun y hy hO => ?_) ?_ ?_ δ hz hne
  · simp only [hu, hK.moebius_left δ y hy _ hw, hK.moebius_left δ y hy _ hγw, map_sub, map_smul]
    rfl
  · exact (hL L₁ (hK.contDiffAt_left hy hγw (hoff hy hO))).sub (hL L₂ (hK.contDiffAt_left hy hw hO))
  · refine (dz_dzbar_sub (hL L₁ (hK.contDiffAt_left hy hγw (hoff hy hO)))
      (hL L₂ (hK.contDiffAt_left hy hw hO))).trans ?_
    rw [dz_dzbar_clm _ (hK.contDiffAt_left hy hγw (hoff hy hO)),
      hK.harmonic y hy _ hγw (hoff hy hO), dz_dzbar_clm _ (hK.contDiffAt_left hy hw hO),
      hK.harmonic y hy _ hw hO, map_zero, map_zero, sub_zero]
  · refine ((ContDiffAt.const_smul _ (hL ((R γ⁻¹ : V →L[ℂ] V) ∘L ContinuousLinearMap.apply ℂ V Y)
      ((hK.contDiffAt_sub_left hγw).comp w hm))).sub (hL L₂ (hK.contDiffAt_sub_left hw))).add
      contDiffAt_const
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hw)] with y hyw hy
    have e := deriv_moebius_mul_pole (ι γ) hy hw hyw
    have e1 : K y (moebius (ι γ) w) Y = R γ⁻¹ (K (moebius (ι γ) y) (moebius (ι γ) w) Y) := by
      rw [hK.moebius_left γ y hy _ hγw]
      exact (hinv _).symm
    simp only [hs, hu, hr, e1, _root_.sub_apply, _root_.smul_apply, map_sub, map_smul, smul_sub,
      smul_smul, e, add_smul, hpR]
    abel

/-- The Laplacian in the first point commutes with `∂̄` in the second one. -/
theorem dz_dzbar_dzbar_right (hK : IsCauchyKernel ι R p K) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hne : OffOrbit ι z w) :
    dz (dzbar fun y => dzbar (K y) w) z = 0 := by
  set F : ℂ × ℂ → V →L[ℂ] V := fun x => K x.1 x.2 with hF
  have hO := hne.eventually_prod h hz hw
  have hs : ∀ᶠ x in 𝓝 (z, w), ContDiffAt ℝ ∞ F x := hO.mono fun x hx =>
    hK.contDiffAt _ hx.1 _ hx.2.1 hx.2.2
  have hc : ContinuousAt (fun y : ℂ => (y, w)) z := by fun_prop
  have e1 : (fun y => dzbar (K y) w) =ᶠ[𝓝 z] fun y => cderiv (barVector ℂ) F (y, w) := by
    filter_upwards [hc.eventually hs] with y hy
    exact (cderiv_barVector (hy.differentiableAt (by simp))).symm
  have e2 : cderiv fstBarVector (cderiv (barVector ℂ) F) =ᶠ[𝓝 (z, w)]
      cderiv (barVector ℂ) (cderiv fstBarVector F) := hs.mono fun x hx => cderiv_comm hx
  have e3 : cderiv fstVector (cderiv fstBarVector F) =ᶠ[𝓝 (z, w)] fun _ => 0 := by
    filter_upwards [hs.eventually_nhds, hO] with x hx hxO
    rw [← dz_dzbar_slice hx]
    exact hK.harmonic _ hxO.1 _ hxO.2.1 hxO.2.2
  rw [(dz_congr (e1.eventuallyEq_nhds.mono fun _ hy => (dz_congr hy).2)).1,
    dz_dzbar_slice (hs.mono fun _ hx => contDiffAt_cderiv hx), cderiv_congr e2,
    cderiv_comm (contDiffAt_cderiv hs.self_of_nhds), cderiv_congr e3, cderiv_const]

/-- **The kernel is holomorphic in the second point.** -/
theorem dzbar_right [FiniteDimensional ℂ V] (hK : IsCauchyKernel ι R p K)
    (h : IsProperCocompact ι) (hp : ∀ v, (∀ γ, R γ v = v) → p v = 0)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hne : OffOrbit ι z w) :
    dzbar (K z) w = 0 := by
  have hd : ∀ {y}, y ∈ upperHalfPlaneSet → OffOrbit ι y w → DifferentiableAt ℝ (K y) w :=
    fun {y} hy hO => ((hK.contDiffAt y hy w hw hO).comp w (f := fun v : ℂ => (y, v))
      (by fun_prop)).differentiableAt (by simp)
  ext Y
  set u : ℂ → V := fun y => dzbar (K y) w Y with hu
  let L : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V Y
  have hus : ∀ {y}, y ∈ upperHalfPlaneSet → OffOrbit ι y w →
      ContDiffAt ℝ ∞ (fun y => dzbar (K y) w) y := fun {y} hy hO =>
    (contDiffAt_dz_param (hK.contDiffAt y hy w hw hO)).2.comp y (f := fun y : ℂ => (y, w))
      (by fun_prop)
  have hpu : p (u z) = u z := by
    have e : K z =ᶠ[𝓝 w] fun v => ContinuousLinearMap.compL ℂ V V V p (K z v) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
      exact (hK.comp_left z hz v hv).symm
    exact (congrArg (fun f : V →L[ℂ] V => f Y)
      ((dz_congr e).2.trans (dz_clm _ (hd hz hne)).2)).symm
  set r : ℂ → ℂ → V →L[ℂ] V := fun y v => K y v - (Real.pi * (y - v) : ℂ)⁻¹ • p with hr
  set s : ℂ → V := fun y => dzbar (r y) w Y with hs
  change u z = 0
  rw [← hpu]
  refine hp _ fun δ => apply_eq_of_removable (s := s) h hw (fun δ y hy hO => ?_)
    (fun y hy hO => ?_) (fun y hy hO => ?_) ?_ ?_ δ hz hne
  · have e : K (moebius (ι δ) y) =ᶠ[𝓝 w]
        fun v => ContinuousLinearMap.compL ℂ V V V (R δ : V →L[ℂ] V) (K y v) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
      exact hK.moebius_left δ y hy v hv
    simp only [hu, (dz_congr e).2, (dz_clm _ (hd hy hO)).2]
    rfl
  · exact (L.restrictScalars ℝ).contDiff.contDiffAt.comp y (hus hy hO)
  · exact (dz_dzbar_clm L (hus hy hO)).trans (by rw [hK.dz_dzbar_dzbar_right h hy hw hO, map_zero])
  · exact (L.restrictScalars ℝ).contDiff.contDiffAt.comp w
      ((contDiffAt_dz_param (hK.contDiffAt_sub w hw)).2.comp w (f := fun y : ℂ => (y, w))
        (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin, eventually_moebius_ne h hw hw] with y hyw hy
    have h1 : DifferentiableAt ℂ (fun v => -(Real.pi * (y - v) : ℂ)⁻¹) w :=
      (((differentiableAt_const _).mul ((differentiableAt_const y).sub differentiableAt_id)).inv
        (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (sub_ne_zero.2 hyw))).neg
    have e : r y = K y + fun v => (-(Real.pi * (y - v) : ℂ)⁻¹) • p := by
      funext v
      simp only [hr, Pi.add_apply, neg_smul]
      exact sub_eq_add_neg _ _
    simp only [hu, hs]
    rw [e, (dz_add (hd hy.1 hy.2) ((h1.restrictScalars ℝ).smul_const p)).2,
      (dz_smul_vec p (h1.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt h1).2, zero_smul,
      add_zero]

end IsCauchyKernel

section Existence

variable {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {p : V →L[ℂ] V} {X : ℂ → ℂ → V →L[ℂ] V}

/-- An operator that commutes with the representation commutes with weighted sums. -/
theorem comp_weightedSum (hpR : ∀ γ v, p (R γ v) = R γ (p v)) {k : Γ → ℂ} (hk : k.support.Finite) :
    p ∘L weightedSum R k = weightedSum R k ∘L p := by
  rw [weightedSum_eq_sum (S := hk.toFinset) fun γ hγ => hk.mem_toFinset.2 hγ,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun γ _ => ContinuousLinearMap.ext fun v => ?_
  exact (map_smul p _ _).trans (congrArg _ (hpR γ⁻¹ v))

/-- An operator that commutes with the representation commutes with the parametrix. -/
theorem comp_parametrix (h : IsProperCocompact ι) (hpR : ∀ γ v, p (R γ v) = R γ (p v)) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    p ∘L parametrix ι R z w = parametrix ι R z w ∘L p ∧
      p ∘L parametrixBar ι R z w = parametrixBar ι R z w ∘L p :=
  ⟨comp_weightedSum hpR (finite_support_cutPole h hz hw).1,
    comp_weightedSum hpR (finite_support_cutPole h hz hw).2⟩

/-- **The kernel is the parametrix minus a smooth correction.** -/
theorem isCauchyKernel_sub (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hpp : p ∘L p = p)
    (hpR : ∀ γ v, p (R γ v) = R γ (p v))
    (hXl : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, p ∘L X z w = X z w)
    (hXr : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, X z w ∘L p = X z w)
    (hXγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      X (moebius (ι γ) z) w = (R γ : V →L[ℂ] V) ∘L X z w)
    (hXs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => X x.1 x.2) (z, w))
    (hXh : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      dz (fun y => parametrixBar ι R y w ∘L p - dzbar (fun y => X y w) y) z = 0) :
    IsCauchyKernel ι R p fun z w => parametrix ι R z w ∘L p - X z w where
  comp_left z hz w hw := by
    rw [ContinuousLinearMap.comp_sub, hXl z hz w hw, ← ContinuousLinearMap.comp_assoc,
      (comp_parametrix h hpR hz hw).1, ContinuousLinearMap.comp_assoc, hpp]
  comp_right z hz w hw := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hpp, hXr z hz w hw]
  moebius_left γ z hz w hw := by
    rw [parametrix_moebius h γ hz hw, hXγ γ z hz w hw, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
  contDiffAt z hz w hw hO := by
    have h1 := (contDiffAt_parametrix (Q := ℝ) (ι := fun _ => ι) (R := fun _ => R) (q₀ := 0) h
      (fun _ _ _ => contDiffAt_const) (fun _ => contDiffAt_const) hz hw hO).comp (z, w)
      (f := fun x : ℂ × ℂ => ((0 : ℝ), x)) (by fun_prop)
    exact (contDiffAt_clm_comp h1 contDiffAt_const).sub (hXs z hz w hw)
  contDiffAt_sub z hz := by
    have h1 := (contDiffAt_parametrix_sub (Q := ℝ) (ι := fun _ => ι) (R := fun _ => R) (q₀ := 0) h
      (fun _ _ _ => contDiffAt_const) (fun _ => contDiffAt_const) hz fun γ => hfree γ z hz).comp
      (z, z) (f := fun x : ℂ × ℂ => ((0 : ℝ), x)) (by fun_prop)
    refine ((contDiffAt_clm_comp h1 (contDiffAt_const (c := p))).sub
      (hXs z hz z hz)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp]
    abel
  harmonic z hz w hw hO := by
    have hc : ContinuousAt (fun y : ℂ => (y, w)) z := by fun_prop
    rw [← hXh z hz w hw]
    refine (dz_congr ?_).1
    filter_upwards [hc.eventually (hO.eventually_prod h hz hw)] with y hy
    have h1 : DifferentiableAt ℝ (fun y => parametrix ι R y w) y :=
      ((contDiffAt_parametrix (Q := ℝ) (ι := fun _ => ι) (R := fun _ => R) (q₀ := 0) h
        (fun _ _ _ => contDiffAt_const) (fun _ => contDiffAt_const) hy.1 hw hy.2.2).comp y
        (f := fun x : ℂ => ((0 : ℝ), x, w)) (by fun_prop)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y => X y w) y := ((hXs y hy.1 w hw).comp y
      (f := fun x : ℂ => (x, w)) (by fun_prop)).differentiableAt (by simp)
    let L := (ContinuousLinearMap.compL ℂ V V V).flip p
    refine (dzbar_sub ((L.restrictScalars ℝ).differentiableAt.comp y h1) h2).trans ?_
    exact congrArg (· - _) ((dz_clm L h1).2.trans
      (congrArg L (dzbar_parametrix h hy.1 hw hy.2.2)))

end Existence

end FurtherTheory.Faithful
