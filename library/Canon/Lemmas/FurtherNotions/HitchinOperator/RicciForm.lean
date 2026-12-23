/-
Ricci potentials and densities.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartConnection
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartForm

/-!
# Ricci potentials and densities

A function `F` is a Ricci potential of a Kähler manifold exactly when the logarithm of the density
`exp (2F)` times the volume form has a multiple of the metric as Levi form.

## Main results

* `FurtherNotions.HitchinOperator.levi_eq_of_sub_eq`: the Levi form from second derivatives.
* `FurtherNotions.HitchinOperator.ricciForm_eq`: the Ricci form in a holomorphic chart.
* `FurtherNotions.HitchinOperator.ddc_eq`: the form `dd^cF` in a holomorphic chart.
* `FurtherNotions.HitchinOperator.levi_logDensity_of_ric_eq`: the density of a potential.
-/

open Filter FurtherTheory.Faithful Disproofs VectorField
open scoped Manifold Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {m r : ℕ}

section Levi

variable {L : (Fin r → ℂ) → ℝ} {z : Fin r → ℂ}

/-- The second derivatives of a real function in complex coordinates. -/
theorem dBar_dHol_ofReal (hL : ContDiffAt ℝ ∞ L z) (v w : Fin r → ℂ) :
    dBar w (dHol v fun y => (L y : ℂ)) z = 4⁻¹ *
      (fderiv ℝ (fderiv ℝ L) z w v + fderiv ℝ (fderiv ℝ L) z (Complex.I • w) (Complex.I • v) +
        Complex.I * (fderiv ℝ (fderiv ℝ L) z (Complex.I • w) v -
          fderiv ℝ (fderiv ℝ L) z w (Complex.I • v))) := by
  have hL2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) z) z :=
    ((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : dHol v (fun y => (L y : ℂ)) =ᶠ[𝓝 z] fun y =>
      2⁻¹ * ((fderiv ℝ L y v : ℂ) + -Complex.I * (fderiv ℝ L y (Complex.I • v) : ℂ)) := by
    filter_upwards [(hL.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt)
    have h3 : ∀ v, fderiv ℝ (fun y => (L y : ℂ)) y v = (fderiv ℝ L y v : ℂ) := fun v =>
      congrArg (fun T : (Fin r → ℂ) →L[ℝ] ℂ => T v) h2.fderiv
    rw [dHol, wirtinger, h3, h3]
    simp
  have h4 : ∀ w : Fin r → ℂ, HasFDerivAt (fun x => (fderiv ℝ L x w : ℂ)) _ z := fun w =>
    Complex.ofRealCLM.hasFDerivAt.comp z (hL2.clm_apply (hasFDerivAt_const w z))
  have h6 : HasFDerivAt (fun y => 2⁻¹ * ((fderiv ℝ L y v : ℂ) +
      -Complex.I * (fderiv ℝ L y (Complex.I • v) : ℂ))) _ z :=
    ((h4 _).add ((h4 _).const_mul (-Complex.I))).const_mul (2⁻¹ : ℂ)
  have h5 : ∀ u : Fin r → ℂ, fderiv ℝ (dHol v fun y => (L y : ℂ)) z u =
      2⁻¹ * ((fderiv ℝ (fderiv ℝ L) z u v : ℂ) +
        -Complex.I * (fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) : ℂ)) := fun u => by
    rw [h1.fderiv_eq, h6.fderiv]
    simp [mul_add]
  rw [dBar, wirtinger, h5, h5, smul_eq_mul, smul_eq_mul]
  linear_combination -(4⁻¹ : ℂ) *
    (fderiv ℝ (fderiv ℝ L) z (Complex.I • w) (Complex.I • v) : ℂ) * Complex.I_mul_I

/-- **The Levi form** of a function whose second derivative is a multiple of a Kähler form. -/
theorem levi_eq_of_sub_eq {B : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ}
    {U : Set (Fin r → ℂ)} (h : IsKahlerFormOn B U) (hz : z ∈ U) (hL : ContDiffAt ℝ ∞ L z) {a : ℝ}
    (ha : ∀ u v, fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) -
      fderiv ℝ (fderiv ℝ L) z v (Complex.I • u) = a * B z u v) :
    levi L z = (2⁻¹ * a * Complex.I : ℂ) • metricMatrix B z := by
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ L) z u v = fderiv ℝ (fderiv ℝ L) z v u := fun u v =>
    (hL.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
      (by simp) u v
  ext b c
  have h7 := ha (Pi.single c 1) (Pi.single b 1)
  have h8 := ha (Complex.I • Pi.single c 1) (Pi.single b 1)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, sub_neg_eq_add, h.skew z hz] at h8
  rw [hs (Pi.single b 1) (Complex.I • Pi.single c 1), h.skew z hz] at h7
  rw [levi, Matrix.of_apply, dBar_dHol_ofReal hL, Matrix.smul_apply, metricMatrix,
    hermitianMatrix, typePart, hs (Pi.single c 1) (Pi.single b 1), smul_eq_mul]
  have h7' := congrArg Complex.ofReal h7
  have h8' := congrArg Complex.ofReal h8
  push_cast at h7' h8'
  linear_combination (4⁻¹ : ℂ) * h8' - (4⁻¹ * Complex.I : ℂ) * h7' -
    4⁻¹ * a * (B z (Pi.single b 1) (Complex.I • Pi.single c 1) : ℂ) * Complex.I_mul_I

end Levi

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω} {c : OpenPartialHomeomorph M (Fin r → ℂ)}
  (hc : IsHolomorphicChart (𝓡 m) (fun x => K.J x) c)

section Ddc

variable {F : M → ℝ} (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F) {X Y : Π x : M, TangentSpace (𝓡 m) x}
  (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
  (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
  {z : Fin r → ℂ} (hz : z ∈ c.target)

include hc hF hX hY hz in
/-- **The two-form `dd^cF`** in a holomorphic chart. -/
theorem ddc_eq [T2Space M] : Manifold.ddc K F X Y (c.symm z) =
    fderiv ℝ (fderiv ℝ fun y => F (c.symm y)) z (coordField c Y z) (Complex.I • coordField c X z) -
      fderiv ℝ (fderiv ℝ fun y => F (c.symm y)) z (coordField c X z)
        (Complex.I • coordField c Y z) := by
  let f : (Fin r → ℂ) → ℝ := fun y => F (c.symm y)
  have hf : ∀ y ∈ c.target, ContDiffAt ℝ ∞ f y := fun y hy => ((hF (c.symm y)).comp y
    (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (((hf z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  let D : (M → ℝ) → Π y : M, TangentSpace (𝓡 m) y → ℝ := fun f y v => mfderiv (𝓡 m) 𝓘(ℝ) f y v
  let dc := fun (Z : Π y : M, TangentSpace (𝓡 m) y) y => -D F y (K.J y (Z y))
  have h1 : ∀ (Z : Π y : M, TangentSpace (𝓡 m) y), ∀ y ∈ c.target,
      dc Z (c.symm y) = -fderiv ℝ f y (Complex.I • coordField c Z y) := fun Z y hy => by
    have h2 := fderiv_comp_symm hc hy (hF (c.symm y)) (K.J (c.symm y) (Z (c.symm y)))
    exact congrArg Neg.neg (h2.symm.trans
      (congrArg (fderiv ℝ f y) (hc.rawDeriv_J (c.map_target hy) (Z (c.symm y)))))
  have h3 : ∀ {Z : Π y : M, TangentSpace (𝓡 m) y},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ∀ v : EuclideanSpace ℝ (Fin m), D (dc Z) (c.symm z) v =
        -(fderiv ℝ (fderiv ℝ f) z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
            (Complex.I • coordField c Z z) + fderiv ℝ f z (Complex.I •
              fderiv ℝ (coordField c Z) z (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v))) :=
    fun {Z} hZ v => by
      have hdc : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (dc Z) :=
        (contMDiff_mfderiv_apply hF (K.contMDiff_J Z hZ)).neg
      have h4 := fderiv_comp_symm hc hz (hdc (c.symm z)) v
      have h5 : (fun y => dc Z (c.symm y)) =ᶠ[𝓝 z] fun y =>
          -fderiv ℝ f y (Complex.I • coordField c Z y) :=
        eventually_of_mem (c.open_target.mem_nhds hz) (h1 Z)
      have hZc : ContDiffAt ℝ ∞ (coordField c Z) z :=
        contDiffAt_chart_field (contMDiffOn_chart hc) hc.contMDiffOn_symm hZ hz
      have h6 : HasFDerivAt (fun y => -fderiv ℝ f y (Complex.I • coordField c Z y)) _ z :=
        (hf2.clm_apply ((hZc.differentiableAt (by simp)).hasFDerivAt.const_smul Complex.I)).neg
      rw [h5.fderiv_eq, h6.fderiv] at h4
      refine h4.symm.trans ?_
      simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_apply, Pi.smul_apply]
      ring
  have h7 : Manifold.ddc K F X Y (c.symm z) = D (dc Y) (c.symm z) (X (c.symm z)) -
      D (dc X) (c.symm z) (Y (c.symm z)) - dc (mlieBracket (𝓡 m) X Y) (c.symm z) := rfl
  have h8 := coordField_mlieBracket (contMDiffOn_chart hc) hc.contMDiffOn_symm hX hY hz
  refine h7.trans ((congrArg₂ (· - ·) (congrArg₂ (· - ·) (h3 hY _) (h3 hX _)) ((h1 _ z hz).trans
    (congrArg (fun v => -fderiv ℝ f z (Complex.I • v)) h8))).trans ?_)
  rw [smul_sub, map_sub]
  change -(fderiv ℝ (fderiv ℝ f) z (coordField c X z) _ + fderiv ℝ f z (Complex.I •
    fderiv ℝ (coordField c Y) z (coordField c X z))) - -(fderiv ℝ (fderiv ℝ f) z
      (coordField c Y z) _ + fderiv ℝ f z (Complex.I •
        fderiv ℝ (coordField c X) z (coordField c Y z))) - _ = _
  ring

end Ddc

section Ricci

variable {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  (hK : IsKahlerForm (𝓡 m) (fun x => K.J x) Ω₀) (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
  {ric : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ} {z : Fin r → ℂ}
  (hz : z ∈ c.target)

include hc hK hΩ hz in
/-- The logarithm of the density of the volume form is a potential of its connection form. -/
theorem densityForm_zero_eq (a : Fin r) : densityForm (chartForm Ω c) 0 a z =
    typePart (-Complex.I) (fun v => (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm) z v : ℂ))
      (Pi.single a 1) := by
  have h1 : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  have h2 : IsHolomorphicParam (𝓡 m) (fun x => K.J x) c.symm z := hc.isHolomorphicParam hz
  have h3 := hK.densityForm_eq hΩ h1 h2 a
  have h4 : ∀ v, fderiv ℝ (fun y => (logDensity (𝓡 m) Ω₀ 0 c.symm y : ℂ)) z v =
      (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm) z v : ℂ) := fun v =>
    congrArg (fun T : (Fin r → ℂ) →L[ℝ] ℂ => T v) (Complex.ofRealCLM.hasFDerivAt.comp z
      ((hK.contDiffAt_logDensity h1 h2).differentiableAt (by simp)).hasFDerivAt).fderiv
  refine h3.trans ?_
  rw [dHol, wirtinger, h4, h4]
  rfl

include hc hK hΩ hz in
/-- **The Ricci form** in a holomorphic chart. -/
theorem ricciForm_eq (hric : Manifold.IsRicciForm K ric) (u v : EuclideanSpace ℝ (Fin m)) :
    ric (c.symm z) u v = 2⁻¹ *
      (fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm)) z
          (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) u)
          (Complex.I • rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v) -
        fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm)) z
          (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) v)
          (Complex.I • rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z) u)) := by
  obtain ⟨_, D, hD⟩ := hric
  have hB := isKahlerFormOn_chartForm hK hΩ hc
  have h1 : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  have h2 := hB.trace_chartCurvature hz (hK.contDiffAt_logDensity h1 (hc.isHolomorphicParam hz))
    (eventually_of_mem (c.open_target.mem_nhds hz) fun y hy => densityForm_zero_eq hc hK hΩ hy)
  refine (hD (c.symm z) u v).trans ((div_eq_inv_mul _ _).trans
    (congrArg (2⁻¹ * ·) (Eq.trans ?_ (h2 _ _))))
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] Fin r → ℂ :=
    (hc.mdifferentiable.mfderiv (c.map_target hz)).toLinearEquiv
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (K.J (c.symm z)).comp (D.R (c.symm z) u v)
  refine (LinearMap.trace_conj' T.toLinearMap e).symm.trans ?_
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  refine (hc.rawDeriv_J (c.map_target hz) (D.R (c.symm z) u v w)).trans ?_
  exact congrArg (Complex.I • ·) (rawDeriv_curvature D hc hB hz u v w)

omit [IsManifold (𝓡 m) ∞ M] in
/-- The second derivatives of the logarithm of a density. -/
theorem fderiv_fderiv_logDensity {F : M → ℝ}
    (h₀ : ContDiffAt ℝ ∞ (logDensity (𝓡 m) Ω₀ 0 c.symm) z)
    (hF : ContDiffAt ℝ ∞ (fun y => F (c.symm y)) z) (u v : Fin r → ℂ) :
    fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm)) z u v =
      fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm)) z u v +
        2 * fderiv ℝ (fderiv ℝ fun y => F (c.symm y)) z u v := by
  have hd : ∀ {f : (Fin r → ℂ) → ℝ}, ContDiffAt ℝ ∞ f z →
      (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) z := fun hf =>
    ⟨((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by simp),
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)⟩
  have h1 : logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm = fun y =>
      logDensity (𝓡 m) Ω₀ 0 c.symm y + 2 * F (c.symm y) := funext fun y => by
    simp [logDensity]
  have h2 : fderiv ℝ (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm) =ᶠ[𝓝 z] fun y =>
      fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm) y + (2 : ℝ) • fderiv ℝ (fun y => F (c.symm y)) y := by
    filter_upwards [(hd h₀).1, (hd hF).1] with y hy hy'
    rw [h1]
    exact (hy.hasFDerivAt.add (hy'.hasFDerivAt.const_mul 2)).fderiv
  have h3 : HasFDerivAt (fun y => fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm) y +
      (2 : ℝ) • fderiv ℝ (fun y => F (c.symm y)) y) _ z :=
    (hd h₀).2.hasFDerivAt.add ((hd hF).2.hasFDerivAt.const_smul (2 : ℝ))
  rw [h2.fderiv_eq, h3.fderiv]
  rfl

variable {l : ℕ} {F : M → ℝ}

include hc hK hΩ hz in
/-- **The density of a Ricci potential**: where `ric = 2lΩ + dd^cF` the logarithm of `exp (2F)`
times the volume form has a multiple of the metric as Levi form. -/
theorem levi_logDensity_of_ric_eq (hric : Manifold.IsRicciForm K ric)
    (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F)
    (h : ∀ X Y : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) → ∀ x,
        ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + Manifold.ddc K F X Y x) :
    levi (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm) z =
      (-2 * l : ℂ) • kahlerMatrix (𝓡 m) Ω₀ c.symm z := by
  have : T2Space M := hric.1
  have hB := isKahlerFormOn_chartForm hK hΩ hc
  have h2F : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => 2 * F x := contMDiff_const.mul hF
  have h₀ : ContDiffAt ℝ ∞ (logDensity (𝓡 m) Ω₀ 0 c.symm) z :=
    hK.contDiffAt_logDensity contMDiff_const (hc.isHolomorphicParam hz)
  have hf : ContDiffAt ℝ ∞ (fun y => F (c.symm y)) z := ((hF (c.symm z)).comp z
    (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
  have h1 : ∀ u v : Fin r → ℂ,
      fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm)) z u (Complex.I • v) -
        fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm)) z v (Complex.I • u) =
          4 * l * chartForm Ω c z u v := fun u v => by
    obtain ⟨X, hX, hXu⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z)
      (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z u)
    obtain ⟨Y, hY, hYv⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) (c.symm z)
      (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z v)
    have hX' : coordField c X z = u :=
      (congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z)) hXu).trans
        (rawDeriv_chart_symm (contMDiffOn_chart hc) hc.contMDiffOn_symm hz _)
    have hY' : coordField c Y z = v :=
      (congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z)) hYv).trans
        (rawDeriv_chart_symm (contMDiffOn_chart hc) hc.contMDiffOn_symm hz _)
    have h2 := h X Y hX hY (c.symm z)
    have h3 := ricciForm_eq hc hK hΩ hz hric (X (c.symm z)) (Y (c.symm z))
    have h4 := ddc_eq hc hF hX hY hz
    have h5 := chartForm_rawDeriv hc Ω hz (X (c.symm z)) (Y (c.symm z))
    have h6 : 2⁻¹ * (fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm)) z (coordField c X z)
          (Complex.I • coordField c Y z) - fderiv ℝ (fderiv ℝ (logDensity (𝓡 m) Ω₀ 0 c.symm)) z
            (coordField c Y z) (Complex.I • coordField c X z)) =
        2 * l * chartForm Ω c z (coordField c X z) (coordField c Y z) +
          (fderiv ℝ (fderiv ℝ fun y => F (c.symm y)) z (coordField c Y z)
            (Complex.I • coordField c X z) - fderiv ℝ (fderiv ℝ fun y => F (c.symm y)) z
              (coordField c X z) (Complex.I • coordField c Y z)) :=
      h3.symm.trans (h2.trans (congrArg₂ (· + ·) (congrArg (2 * (l : ℝ) * ·) h5.symm) h4))
    rw [hX', hY'] at h6
    rw [fderiv_fderiv_logDensity h₀ hf, fderiv_fderiv_logDensity h₀ hf]
    linarith
  rw [levi_eq_of_sub_eq hB hz (hK.contDiffAt_logDensity h2F (hc.isHolomorphicParam hz)) h1,
    metricMatrix_chartForm hΩ, smul_smul]
  congr 1
  push_cast
  linear_combination (2 * l : ℂ) * Complex.I_mul_I

include hc hK hΩ hz in
/-- The density of a Ricci potential of average zero. -/
theorem levi_logDensity_of_isRicciPotential [MeasurableSpace M] [BorelSpace M]
    {vol : Manifold.LiouvilleMeasure (𝓡 m) Ω} (h : Manifold.IsRicciPotential K vol l ric F) :
    levi (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm) z =
      (-2 * l : ℂ) • kahlerMatrix (𝓡 m) Ω₀ c.symm z :=
  levi_logDensity_of_ric_eq hc hK hΩ hz h.isRicciForm h.contMDiff h.ric_eq

end Ricci

end FurtherNotions.HitchinOperator

end
