/-
The Ricci form and Ricci potentials in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Inequality
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PeakFunction
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AdjointFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.LogDet
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherProofs.HitchinFlat.HolomorphicCoordinates

/-!
# The Ricci form in holomorphic coordinates

The Ricci form `tr (J R) / 2` of a Kähler metric is `-√-1 ∂∂̄ log det` of its matrix in holomorphic
coordinates.  So for a density `exp Φ Ω ^ m / m!` whose logarithm has a multiple of the metric as
Levi form, the equation of a Ricci potential `F` says that the Levi form of `2F - Φ` is a multiple
of the metric, too.

## Main results

* `FurtherProofs.HitchinFlat.trace_J_R_eq`: the Ricci form.
* `FurtherProofs.HitchinFlat.levi_ricciPotential`: Ricci potentials and densities.
* `FurtherProofs.HitchinFlat.dBar_dHol_nonpos`: the Levi form at a maximum.
* `FurtherProofs.HitchinFlat.eq_of_ricciEquation`: on a compact manifold, the constant in the
  equation of a Ricci potential is the one of the density.
-/

open Bundle Filter Manifold Matrix FurtherTheory.Faithful Disproofs
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.HitchinFlat

variable {m : ℕ}

section Levi

variable {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z) (e : Fin m → ℂ)
include hφ

/-- The derivative of type `(1, 1)` of a real function along a vector. -/
theorem four_mul_dBar_dHol : 4 * (dBar e (dHol e fun y => (φ y : ℂ)) z).re =
    fderiv ℝ (fun y => fderiv ℝ φ y e) z e +
      fderiv ℝ (fun y => fderiv ℝ φ y (Complex.I • e)) z (Complex.I • e) := by
  have hd : DifferentiableAt ℝ (dHol e fun y => (φ y : ℂ)) z :=
    (contDiffAt_wirtinger (contDiffAt_ofReal_comp hφ) _ _).differentiableAt (by simp)
  have h1 := fderiv_fderiv_sub hφ e
  have h2 := fderiv_fderiv_sub hφ (Complex.I • e)
  rw [← dBar_dHol_eq hφ] at h1 h2
  have h3 : dHol (Complex.I • e) (fun y => (φ y : ℂ)) =
      fun y => Complex.I • dHol e (fun y => (φ y : ℂ)) y := funext fun y => dHol_smul _ _ _ _
  have h4 : dHol e (fun y => Complex.I • dHol e (fun y => (φ y : ℂ)) y) z =
      Complex.I • dHol e (dHol e fun y => (φ y : ℂ)) z := wirtinger_const_smul _ hd
  have h5 : dBar e (fun y => Complex.I • dHol e (fun y => (φ y : ℂ)) y) z =
      Complex.I • dBar e (dHol e fun y => (φ y : ℂ)) z := wirtinger_const_smul _ hd
  rw [h3, dHol_smul, dBar_smul, h4, h5, smul_smul, smul_smul, Complex.I_mul_I, Complex.conj_I,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul, Complex.neg_re] at h2
  linarith

/-- At a local maximum the derivative of type `(1, 1)` of a real function is not positive. -/
theorem dBar_dHol_nonpos (hmax : IsLocalMax φ z) :
    (dBar e (dHol e fun y => (φ y : ℂ)) z).re ≤ 0 := by
  have h : ∀ v : Fin m → ℂ, fderiv ℝ (fun y => fderiv ℝ φ y v) z v ≤ 0 := fun v => by
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    have h0 : z + (0 : ℝ) • v = z := by simp
    have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
      have := (hl 0).continuousAt
      rwa [ContinuousAt, h0] at this
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => φ (z + t • v))
        (fderiv ℝ φ (z + t • v) v) t := by
      filter_upwards [hc.eventually ((hφ.of_le (m := 1) (by simp)).eventually (by simp))] with t ht
      exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) z :=
      ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (z + t • v) v)
        (fderiv ℝ (fun y => fderiv ℝ φ y v) z v) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) h0.symm
    have hm : IsLocalMax (fun t : ℝ => φ (z + t • v)) 0 := by
      filter_upwards [hc.eventually hmax] with t ht
      rwa [h0]
    exact (hm.eq_zero_and_nonpos_of_hasDerivAt h1 h2).2
  linarith [four_mul_dBar_dHol hφ e, h e, h (Complex.I • e)]

end Levi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {c : OpenPartialHomeomorph M (Fin m → ℂ)}
  (he : ContMDiffOn I 𝓘(ℝ, Fin m → ℂ) ∞ c c.source)
  (hei : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) I ∞ c.symm c.target)

include he hei in
/-- The derivative of a function in a chart. -/
theorem hasFDerivAt_comp_symm {p : M} (hp : p ∈ c.source) {F : M → ℝ}
    (hF : MDifferentiableAt I 𝓘(ℝ) F p) :
    HasFDerivAt (fun w => F (c.symm w)) ((mvfderiv I F p).comp (coordVec I c p)) (c p) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ) F (c.symm (c p)) (mvfderiv I F p) := by
    rw [c.left_inv hp]
    exact hF.hasMFDerivAt
  exact (h1.comp (c p) ((mdifferentiable_chart he hei).symm.mdifferentiableAt
    (c.map_source hp)).hasMFDerivAt).hasFDerivAt

/-- The inverse of a chart is continuous. -/
theorem tendsto_symm {p : M} (hp : p ∈ c.source) : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
  have h := c.continuousAt_symm (c.map_source hp)
  rwa [ContinuousAt, c.left_inv hp] at h

variable [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {K : KahlerStructure I Ω}
  (hJ : ∀ q ∈ c.source, ∀ v : Fin m → ℂ,
    coordVec I c q (Complex.I • v) = K.J q (coordVec I c q v))

include he hei hJ in
/-- The inverse of the chart is a holomorphic parametrisation. -/
theorem isHolomorphicParam_symm {p : M} (hp : p ∈ c.source) :
    IsHolomorphicParam I (fun x => K.J x) c.symm (c p) where
  contMDiffAt := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with w hw using
      hei.contMDiffAt (c.open_target.mem_nhds hw)
  bijective := ((mdifferentiable_chart he hei).symm.mfderiv (c.map_source hp)).bijective
  map_smul_I := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with w hw v
    have h := hJ _ (c.map_target hw) v
    rw [coordVec, c.right_inv hw] at h
    exact h

variable {Ω₀ : M → E → E → ℝ} {r : ℝ} (hr : r ≠ 0)
  (hΩ₀ : ∀ (x : M) (u v : TangentSpace I x), Ω x u v = r * Ω₀ x u v)

include hr hΩ₀ hJ in
/-- The matrix of the metric in holomorphic coordinates. -/
theorem kahlerMatrix_eq {q : M} (hq : q ∈ c.source) (a d : Fin m) :
    kahlerMatrix I Ω₀ c.symm (c q) a d = Real.pi / r *
      (Ω q (coordVec I c q (Pi.single a 1)) (K.J q (coordVec I c q (Pi.single d 1))) -
        Complex.I * Ω q (coordVec I c q (Pi.single a 1)) (coordVec I c q (Pi.single d 1))) := by
  have h : ∀ u v : TangentSpace I q, Ω₀ (c.symm (c q)) u v = r⁻¹ * Ω q u v := fun u v => by
    rw [c.left_inv hq, hΩ₀]
    field_simp
  have h1 : kahlerMatrix I Ω₀ c.symm (c q) a d = Real.pi *
      (Ω₀ (c.symm (c q)) (coordVec I c q (Pi.single a 1))
          (coordVec I c q (Complex.I • Pi.single d 1)) -
        Complex.I * Ω₀ (c.symm (c q)) (coordVec I c q (Pi.single a 1))
          (coordVec I c q (Pi.single d 1))) := rfl
  rw [h1, h, h, hJ q hq]
  push_cast
  ring

variable [FiniteDimensional ℝ E]

section Connection

variable [T2Space M] (D : KahlerConnection K) {p : M} (hp : p ∈ c.source)

section Fields

variable {X : Π x : M, TangentSpace I x} {e : Fin m → ℂ}
  (hXe : ∀ᶠ q in 𝓝 p, X q = coordVec I c q e) {Z : Fin m → Π x : M, TangentSpace I x}
  (hZ : ∀ b, CMDiff ∞ (T% (Z b)))
  (hZb : ∀ b, ∀ᶠ q in 𝓝 p, Z b q = coordVec I c q (Pi.single b 1))
include he hei hJ hr hΩ₀ hp hXe hZ hZb

/-- **The derivative of type `(1, 0)` of the metric in holomorphic coordinates.** -/
theorem dHol_kahlerMatrix (b d : Fin m) :
    dHol e (fun w => kahlerMatrix I Ω₀ c.symm w b d) (c p) =
      ∑ a, coord c (fun q => D.cov (Z b) q (X q)) (c p) a *
        kahlerMatrix I Ω₀ c.symm (c p) a d := by
  let U : M → ℝ := fun q => Ω q (Z b q) (K.J q (Z d q))
  let V : M → ℝ := fun q => Ω q (Z b q) (K.J q (K.J q (Z d q)))
  have hJZ := K.contMDiff_J _ (hZ d)
  have hU := hasFDerivAt_comp_symm he hei hp (F := U)
    ((K.contMDiff_metric (hZ b) (hZ d)).mdifferentiableAt (by simp))
  have hV := hasFDerivAt_comp_symm he hei hp (F := V)
    ((K.contMDiff_metric (hZ b) hJZ).mdifferentiableAt (by simp))
  have hU' : ∀ v, mvfderiv I U p v = _ := fun v => D.cov_metric _ _ (hZ b) (hZ d) p v
  have hV' : ∀ v, mvfderiv I V p v = _ := fun v => D.cov_metric _ _ (hZ b) hJZ p v
  have ht := tendsto_symm hp
  have h1 : (fun w => kahlerMatrix I Ω₀ c.symm w b d) =ᶠ[𝓝 (c p)] fun w =>
      (Real.pi / r : ℂ) * (U (c.symm w) + Complex.I * V (c.symm w)) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp), ht.eventually (hZb b),
      ht.eventually (hZb d)] with w hw hb hd
    have h := kahlerMatrix_eq hJ hr hΩ₀ (c.map_target hw) b d
    rw [c.right_inv hw, ← hb, ← hd] at h
    rw [h]
    simp only [U, V, K.J_J, map_neg]
    push_cast
    ring
  have h2 : fderiv ℝ (fun w => (Real.pi / r : ℂ) * (U (c.symm w) + Complex.I * V (c.symm w)))
      (c p) = _ :=
    (((Complex.ofRealCLM.hasFDerivAt.comp _ hU).add
      ((Complex.ofRealCLM.hasFDerivAt.comp _ hV).const_mul Complex.I)).const_mul _).fderiv
  -- the metric at the point
  let h : TangentSpace I p → ℂ := fun u => Ω p u (K.J p (Z d p)) - Complex.I * Ω p u (Z d p)
  have hJ1 : ∀ u, Ω p (K.J p u) (Z d p) = -Ω p u (K.J p (Z d p)) := fun u => by
    rw [← K.Ω_J p (K.J p u), K.J_J, map_neg, _root_.neg_apply]
  have hh : ∀ u, h (K.J p u) = Complex.I * h u := fun u => by
    simp only [h, hJ1, K.Ω_J]
    push_cast
    linear_combination (Ω p u (Z d p) : ℂ) * Complex.I_mul_I
  have hXp : X p = coordVec I c p e := hXe.self_of_nhds
  have hγ : h (D.cov (Z b) p (X p)) = ∑ a, coord c (fun q => D.cov (Z b) q (X q)) (c p) a *
      h (coordVec I c p (Pi.single a 1)) := by
    let L : TangentSpace I p →ₗ[ℝ] ℂ :=
      { toFun := h
        map_add' := fun u v => by
          simp only [h, map_add, _root_.add_apply, Complex.ofReal_add]
          ring
        map_smul' := fun a u => by
          simp only [h, map_smul, _root_.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            Complex.real_smul, RingHom.id_apply]
          ring }
    change L _ = _
    rw [← coordVec_coord he hei (fun q => D.cov (Z b) q (X q)) hp, apply_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, map_smul, map_smul, hJ p hp]
    change _ • h _ + _ • h _ = _
    rw [hh, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (coord c _ (c p) a)]
    ring
  have hR : ∑ a, coord c (fun q => D.cov (Z b) q (X q)) (c p) a *
      kahlerMatrix I Ω₀ c.symm (c p) a d = Real.pi / r * h (D.cov (Z b) p (X p)) := by
    rw [hγ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kahlerMatrix_eq hJ hr hΩ₀ hp, ← (hZb d).self_of_nhds, mul_left_comm]
  rw [hR, hXp, dHol, wirtinger_congr h1, wirtinger, h2]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, hU', hV',
    cov_J_apply D he hei hJ hp (hZ b) (hZb b) e, cov_J_apply D he hei hJ hp (hZ d) (hZb d) e,
    D.cov_J _ (hZ d), K.J_J, map_neg, Complex.ofRealCLM_apply, smul_eq_mul, h, K.Ω_J, hJ1, neg_neg]
  push_cast
  linear_combination (-(1 / 2) * (Real.pi / r) * (Ω p (D.cov (Z b) p (coordVec I c p e))
    (K.J p (Z d p)) - Ω p (Z b p) (K.J p (D.cov (Z d) p (coordVec I c p e)))) : ℂ) *
      Complex.I_mul_I

/-- **The trace of the connection** is the derivative of the logarithm of the determinant. -/
theorem sum_coord_cov (hK : IsKahlerForm I (fun x => K.J x) Ω₀) :
    ∑ b, coord c (fun q => D.cov (Z b) q (X q)) (c p) b =
      dHol e (fun w => (Real.log (kahlerMatrix I Ω₀ c.symm w).det.re : ℂ)) (c p) := by
  have hτ := isHolomorphicParam_symm he hei hJ hp
  obtain ⟨σ, hσ, -, hσΩ⟩ := hK.exists_form
  have hG : DifferentiableAt ℝ (kahlerMatrix I Ω₀ c.symm) (c p) := (contDiffAt_matrix_iff.2
    (contDiffAt_kahlerMatrix hσ hσΩ hτ.contMDiffAt)).differentiableAt (n := ∞) (by simp)
  have hpos : ∀ᶠ w in 𝓝 (c p), 0 < (kahlerMatrix I Ω₀ c.symm w).det.re ∧
      (kahlerMatrix I Ω₀ c.symm w).det.im = 0 := by
    filter_upwards [hτ.eventually] with w hw
    have h1 := (hK.posDef hw).det_pos
    exact ⟨(Complex.lt_def.1 h1).1, (Complex.lt_def.1 h1).2.symm⟩
  rw [← (cderiv_holVector e _ _).1, cderiv_log_det hG hpos, (cderiv_holVector e _ _).1]
  have h1 : dHol e (kahlerMatrix I Ω₀ c.symm) (c p) =
      (Matrix.of fun b a => coord c (fun q => D.cov (Z b) q (X q)) (c p) a) *
        kahlerMatrix I Ω₀ c.symm (c p) := by
    ext b d
    rw [Matrix.mul_apply]
    exact (wirtinger_clm_comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ b d))
      hG).symm.trans (dHol_kahlerMatrix he hei hJ hr hΩ₀ D hp hXe hZ hZb b d)
  rw [h1, ← Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (hK.posDef hτ).det_pos.ne'.isUnit, Matrix.mul_one]
  rfl

end Fields

include he hei hJ hr hΩ₀ hp

/-- **The Ricci form in holomorphic coordinates** is the derivative of type `(1, 1)` of the
logarithm of the determinant of the metric. -/
theorem trace_J_R_eq (hK : IsKahlerForm I (fun x => K.J x) Ω₀) (e : Fin m → ℂ) :
    LinearMap.trace ℝ (TangentSpace I p)
        ((K.J p).comp (D.R p (coordVec I c p e) (coordVec I c p (Complex.I • e)))).toLinearMap =
      -4 * (dBar e (dHol e fun w =>
        (Real.log (kahlerMatrix I Ω₀ c.symm w).det.re : ℂ)) (c p)).re := by
  obtain ⟨X, hX, hXe⟩ := exists_coordinateField he hei hp e
  choose Z hZ hZb using fun b : Fin m => exists_coordinateField he hei hp (Pi.single b (1 : ℂ))
  rw [trace_J_R D he hei hJ hp hX hXe hZ hZb]
  have ht := tendsto_symm hp
  have hev : (fun w => ∑ b, coord c (fun q => D.cov (Z b) q (X q)) w b) =ᶠ[𝓝 (c p)]
      dHol e fun w => (Real.log (kahlerMatrix I Ω₀ c.symm w).det.re : ℂ) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp), ht.eventually hXe.eventually_nhds,
      ht.eventually (eventually_all.2 fun b => (hZb b).eventually_nhds)] with w hw h1 h2
    have h3 := sum_coord_cov he hei hJ hr hΩ₀ D (c.map_target hw) h1 hZ h2 hK
    rwa [c.right_inv hw] at h3
  have hd : ∀ b, DifferentiableAt ℝ (coord c fun q => D.cov (Z b) q (X q)) (c p) := fun b =>
    (contDiffAt_coord he hei (D.contMDiff_cov X (Z b) hX (hZ b))
      (c.map_source hp)).differentiableAt (by simp)
  let L : Fin m → (Fin m → ℂ) →L[ℂ] ℂ := fun b => ContinuousLinearMap.proj b
  have h4 := wirtinger_sum (c := Complex.I) (e := e) (s := Finset.univ) fun b _ =>
    ((L b).restrictScalars ℝ).differentiableAt.comp (c p) (hd b)
  exact congrArg (fun a : ℂ => -4 * a.re) ((Finset.sum_congr rfl fun b _ =>
    (wirtinger_clm_comp (L b) (hd b)).symm).trans (h4.symm.trans (wirtinger_congr hev)))

end Connection

variable {p : M} (hp : p ∈ c.source)
include he hei hJ hp

/-- The form `dd^cF` in holomorphic coordinates. -/
theorem ddc_coordField {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) {X : Π x : M, TangentSpace I x}
    {e : Fin m → ℂ} (hX : CMDiff ∞ (T% X)) (hXe : ∀ᶠ q in 𝓝 p, X q = coordVec I c q e) :
    ddc K F X (fun q => K.J q (X q)) p =
      4 * (dBar e (dHol e fun w => (F (c.symm w) : ℂ)) (c p)).re := by
  have hJX : ∀ᶠ q in 𝓝 p, K.J q (X q) = coordVec I c q (Complex.I • e) := by
    filter_upwards [hXe, c.open_source.mem_nhds hp] with q hq hqc
    rw [hJ q hqc, hq]
  have hFc : ContDiffAt ℝ ∞ (fun w => F (c.symm w)) (c p) := (hF.contMDiffAt.comp (c p)
    (hei.contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))).contDiffAt
  -- the second derivative along a coordinate field
  have h {v : Fin m → ℂ} {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
      (hYv : ∀ᶠ q in 𝓝 p, Y q = coordVec I c q v) :
      mvfderiv I (fun q => mvfderiv I F q (Y q)) p (coordVec I c p v) =
        fderiv ℝ (fun w => fderiv ℝ (fun w => F (c.symm w)) w v) (c p) v := by
    have h1 := hasFDerivAt_comp_symm he hei hp (F := fun q => mvfderiv I F q (Y q))
      ((contMDiffAt_mfderiv_apply (hF p) (hY p)).mdifferentiableAt (by simp))
    have h2 : (fun w => mvfderiv I F (c.symm w) (Y (c.symm w))) =ᶠ[𝓝 (c p)]
        fun w => fderiv ℝ (fun w => F (c.symm w)) w v := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hp),
        (tendsto_symm hp).eventually hYv] with w hw hv
      have h3 := hasFDerivAt_comp_symm he hei (c.map_target hw) (F := F)
        (hF.mdifferentiableAt (by simp))
      rw [c.right_inv hw] at h3
      rw [h3.fderiv, hv]
      rfl
    rw [← h2.fderiv_eq, h1.fderiv]
    rfl
  have e1 : (fun y => -mvfderiv I F y (K.J y (K.J y (X y)))) = fun y => mvfderiv I F y (X y) :=
    funext fun y => by rw [K.J_J, map_neg, neg_neg]
  have e2 : mvfderiv I (fun y => -mvfderiv I F y (K.J y (X y))) p (K.J p (X p)) =
      -mvfderiv I (fun y => mvfderiv I F y (K.J y (X y))) p (K.J p (X p)) := by
    rw [mvfderiv_fun_neg]
    rfl
  change mvfderiv I (fun y => -mvfderiv I F y (K.J y (K.J y (X y)))) p (X p) -
    mvfderiv I (fun y => -mvfderiv I F y (K.J y (X y))) p (K.J p (X p)) -
      -mvfderiv I F p (K.J p (VectorField.mlieBracket I X (fun q => K.J q (X q)) p)) = _
  rw [e1, e2, mlieBracket_coordinateField he hei hp hXe hJX, four_mul_dBar_dHol hFc, ← h hX hXe,
    ← h (K.contMDiff_J X hX) hJX, ← hXe.self_of_nhds, ← hJX.self_of_nhds]
  simp

/-- **Ricci potentials in holomorphic coordinates.** Let the logarithm of the density
`exp Φ Ω ^ m / m!` have the Levi form `-2l₀` times the metric.  Then for a solution `F` of the
equation `Ric = 2lΩ + dd^cF` the Levi form of `2F - Φ` is `2(l₀ - l)` times the metric. -/
theorem levi_ricciPotential
    (hK : IsKahlerForm I (fun x => K.J x) Ω₀)
    (hΩ₀ : ∀ (x : M) (u v : TangentSpace I x), Ω x u v = 2 * Real.pi * Ω₀ x u v)
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) {l₀ : ℕ}
    (hlevi : levi (logDensity I Ω₀ Φ c.symm) (c p) =
      (-2 * l₀ : ℂ) • kahlerMatrix I Ω₀ c.symm (c p)) {l : ℝ}
    {ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F : M → ℝ}
    (hric : IsRicciForm K ric) (hFs : ContMDiff I 𝓘(ℝ) ∞ F)
    (hF : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x,
      ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + ddc K F X Y x) (a : Fin m) :
    2 * (levi (fun w => F (c.symm w)) (c p) a a).re - (levi (fun w => Φ (c.symm w)) (c p) a a).re =
      ((l₀ : ℝ) - l) * Ω p (coordVec I c p (Pi.single a 1))
        (K.J p (coordVec I c p (Pi.single a 1))) := by
  obtain ⟨_, D, hD⟩ := hric
  obtain ⟨X, hX, hXe⟩ := exists_coordinateField he hei hp (Pi.single a (1 : ℂ))
  have hXp : X p = coordVec I c p (Pi.single a 1) := hXe.self_of_nhds
  have hr : 2 * Real.pi ≠ 0 := by positivity
  have h1 := hF X _ hX (K.contMDiff_J X hX) p
  have h2 := (hD p _ _).trans (congrArg (· / 2)
    (trace_J_R_eq he hei hJ hr hΩ₀ D hp hK (Pi.single a 1)))
  rw [hJ p hp] at h2
  rw [ddc_coordField he hei hJ hp hFs hX hXe, hXp, h2] at h1
  have hΦc : ContDiffAt ℝ ∞ (fun w => Φ (c.symm w)) (c p) := (hΦ.contMDiffAt.comp (c p)
    (hei.contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))).contDiffAt
  unfold logDensity at hlevi
  rw [levi_add (hK.contDiffAt_log_det (isHolomorphicParam_symm he hei hJ hp)) hΦc] at hlevi
  have h3 := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => (A a a).re) hlevi
  have h4 : (-2 * l₀ : ℂ) * kahlerMatrix I Ω₀ c.symm (c p) a a = ((-l₀ *
      Ω p (coordVec I c p (Pi.single a 1)) (K.J p (coordVec I c p (Pi.single a 1))) : ℝ) : ℂ) +
        ((l₀ * Ω p (coordVec I c p (Pi.single a 1)) (coordVec I c p (Pi.single a 1)) : ℝ) : ℂ) *
          Complex.I := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [kahlerMatrix_eq hJ hr hΩ₀ hp]
    push_cast
    field_simp
    ring
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h4, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, levi,
    Matrix.of_apply] at h3
  simp only [levi, Matrix.of_apply]
  linarith

omit he hei hJ hp

/-- **The constant of a Ricci potential.** On a compact Kähler manifold let the logarithm of the
density `exp Φ Ω ^ m / m!` have the Levi form `-2l₀` times the metric.  Then the equation
`Ric = 2lΩ + dd^cF` has a solution for `l = l₀` only: at the extrema of `2F - Φ` its Levi form has
both signs. -/
theorem eq_of_ricciEquation [CompactSpace M] [Nonempty M] (hK : IsKahlerForm I (fun x => K.J x) Ω₀)
    (hΩ₀ : ∀ (x : M) (u v : TangentSpace I x), Ω x u v = 2 * Real.pi * Ω₀ x u v)
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) {l₀ : ℕ}
    (hc : ∀ p : M, ∃ c : OpenPartialHomeomorph M (Fin m → ℂ), p ∈ c.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin m → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℂ) I ∞ c.symm c.target ∧
      (∀ q ∈ c.source, ∀ v : Fin m → ℂ,
        coordVec I c q (Complex.I • v) = K.J q (coordVec I c q v)) ∧
      levi (logDensity I Ω₀ Φ c.symm) (c p) =
        (-2 * l₀ : ℂ) • kahlerMatrix I Ω₀ c.symm (c p)) {l : ℝ}
    {ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F : M → ℝ}
    (hric : IsRicciForm K ric) (hFs : ContMDiff I 𝓘(ℝ) ∞ F)
    (hF : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x,
      ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + ddc K F X Y x) (a : Fin m) : l = l₀ := by
  -- the Levi form at a maximum of a combination of two functions
  have key {G G' : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G) (hG' : ContMDiff I 𝓘(ℝ) ∞ G') (r : ℝ) :
      ∃ (p : M) (c : OpenPartialHomeomorph M (Fin m → ℂ)) (w : ℝ), 0 < w ∧
        2 * (levi (fun y => F (c.symm y)) (c p) a a).re -
            (levi (fun y => Φ (c.symm y)) (c p) a a).re = ((l₀ : ℝ) - l) * w ∧
          r * (levi (fun y => G (c.symm y)) (c p) a a).re -
            (levi (fun y => G' (c.symm y)) (c p) a a).re ≤ 0 := by
    obtain ⟨p, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_const.mul hG.continuous).sub hG'.continuous).continuousOn
    obtain ⟨c, hp, he, hei, hJ, hlevi⟩ := hc p
    have hτ := isHolomorphicParam_symm he hei hJ hp
    refine ⟨p, c, _, K.Ω_pos p (coordVec I c p (Pi.single a 1)) fun h0 => ?_,
      levi_ricciPotential he hei hJ hp hK hΩ₀ hΦ hlevi hric hFs hF a, ?_⟩
    · have h1 : (Pi.single a 1 : Fin m → ℂ) = 0 := hτ.bijective.1 (h0.trans (map_zero _).symm)
      simpa using congrFun h1 a
    · have hs {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
          ContDiffAt ℝ ∞ (fun w => f (c.symm w)) (c p) := (hf.contMDiffAt.comp (c p)
        (hei.contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))).contDiffAt
      have h1 : (levi (fun y => r * G (c.symm y) - G' (c.symm y)) (c p) a a).re ≤ 0 :=
        dBar_dHol_nonpos ((contDiffAt_const.mul (hs hG)).sub (hs hG')) _
          (Eventually.of_forall fun w => by
            simp only [c.left_inv hp]
            exact hmax (Set.mem_univ (c.symm w)))
      rw [levi_mul_sub (hs hG) (hs hG')] at h1
      simpa using h1
  obtain ⟨p, c, w, hw, h1, h2⟩ := key hFs hΦ 2
  obtain ⟨p', c', w', hw', h1', h2'⟩ := key hΦ hFs (1 / 2)
  have h3 : (l₀ : ℝ) - l ≤ 0 := by
    by_contra h
    nlinarith
  have h4 : 0 ≤ (l₀ : ℝ) - l := by
    by_contra h
    nlinarith
  linarith

end FurtherProofs.HitchinFlat
