/-
The covariant derivative of one-forms over a cobordism.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient
import Canon.Lemmas.InstantonFloer.SobolevSections.Koszul
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual
import Canon.Lemmas.FurtherProofs.SingularSigns.NormFrames

/-!
# Covariant derivatives of one-forms over a cobordism

On a manifold over the complement of a surface and a sheet in `ℝ × S³` the covariant derivative of a
one-form, for the connection of the bundle and the Levi-Civita connection, has components in the
orthonormal frame.  They come from the components in the frame `(∂/∂t, e₁, e₂, e₃)`, in which the
Levi-Civita connection is given by the formula of Koszul.

## Main result

* `FurtherProofs.InstantonKnot.IsCobordismReading.deriv_readPath`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open SingularInstanton Manifold Filter
open SingularInstanton.SobolevData (gradient)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

private theorem frameBracket_swap (μ ν ρ : Fin 4) : frameBracket μ ν ρ = -frameBracket ν μ ρ := by
  refine Fin.cases ?_ (fun a => ?_) μ <;> refine Fin.cases ?_ (fun b => ?_) ν
  · exact neg_zero.symm
  · exact neg_zero.symm
  · exact neg_zero.symm
  · refine Fin.cases neg_zero.symm (fun c => ?_) ρ
    refine Eq.trans ?_ (inner_neg_left _ _)
    rw [neg_sub]
    rfl

/-- The structure constants of the frame are the coefficients of its brackets. -/
private theorem frameConstants_eq_sum (v w : Fin 4 → ℝ) (ν : Fin 4) :
    frameConstants v w ν = ∑ μ, ∑ σ, v μ * w σ * frameBracket μ σ ν := by
  have h0 (b ν : Fin 4) : frameBracket 0 b ν = 0 := rfl
  have h1 (a : Fin 3) (ν : Fin 4) : frameBracket a.succ 0 ν = 0 := rfl
  refine Fin.cases ?_ (fun c => ?_) ν
  · have h (a b : Fin 3) : frameBracket a.succ b.succ 0 = 0 := rfl
    simp [Fin.sum_univ_succ (n := 3), h0, h1, h, frameConstants]
  · have h (a b : Fin 3) : frameBracket a.succ b.succ c.succ =
        inner ℝ (imUnit a * imUnit b - imUnit b * imUnit a) (imUnit c) := rfl
    have e0 (a) : (imUnit a).re = 0 := by fin_cases a <;> rfl
    have e1 (a) : (imUnit a).imI = if a = 0 then 1 else 0 := by fin_cases a <;> rfl
    have e2 (a) : (imUnit a).imJ = if a = 1 then 1 else 0 := by fin_cases a <;> rfl
    have e3 (a) : (imUnit a).imK = if a = 2 then 1 else 0 := by fin_cases a <;> rfl
    simp only [Fin.sum_univ_succ (n := 3), h0, h1, h, frameConstants, Fin.cons_succ,
      Fin.sum_univ_three, Quaternion.inner_def]
    fin_cases c <;> simp [e0, e1, e2, e3] <;> ring

/-- The covariant derivative in the orthonormal frame at a point. -/
private theorem sum_smul_gradient {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) (D B : Fin 4 → Fin 4 → V) (u : Fin 4 → V)
    (dR : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ ν, ∑ m, c m * R m ν = ∑ μ, R i μ * (dR μ ν + ∑ σ, R j σ * Γ μ σ ν)) :
    ∑ ν, (R j ν • ∑ μ, R i μ • D μ ν + (∑ μ, R i μ * dR μ ν) • u ν) +
        ∑ μ, ∑ ν, (R i μ * R j ν) • B μ ν - ∑ m, c m • ∑ ν, R m ν • u ν =
      ∑ μ, ∑ ν, (R i μ * R j ν) • (D μ ν + B μ ν - ∑ ρ, Γ μ ν ρ • u ρ) := by
  have h1 : ∑ m, c m • ∑ ν, R m ν • u ν = ∑ ν, (∑ μ, R i μ * dR μ ν) • u ν +
      ∑ μ, ∑ ν, (R i μ * R j ν) • ∑ ρ, Γ μ ν ρ • u ρ := by
    have h2 : ∑ m, c m • ∑ ν, R m ν • u ν = ∑ ν, (∑ m, c m * R m ν) • u ν := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h2]
    simp only [hc, mul_add, Finset.sum_add_distrib, add_smul]
    congr 1
    simp only [Finset.mul_sum, Finset.smul_sum, smul_smul, Finset.sum_smul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  have h2 : ∑ ν, R j ν • ∑ μ, R i μ • D μ ν = ∑ μ, ∑ ν, (R i μ * R j ν) • D μ ν := by
    simp only [Finset.smul_sum, smul_smul, mul_comm (R j _)]
    exact Finset.sum_comm
  rw [h1, Finset.sum_add_distrib, h2]
  simp only [smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- The Gram matrix of a metric is symmetric. -/
private theorem transpose_eq {R G : Matrix (Fin 4) (Fin 4) ℝ} (h : R * G * Rᵀ = 1) : Gᵀ = G := by
  have h1 : R * (G * Rᵀ) = 1 := by rw [← Matrix.mul_assoc, h]
  have h2 : R * (Gᵀ * Rᵀ) = 1 := by
    have h3 := congrArg Matrix.transpose h
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] at h3
  have h4 : Rᵀ * (R * G) = 1 := mul_eq_one_comm.1 h
  have h5 : Gᵀ * Rᵀ = G * Rᵀ := by
    rw [← Matrix.one_mul (Gᵀ * Rᵀ), ← mul_eq_one_comm.1 h1, Matrix.mul_assoc (G * Rᵀ), h2,
      Matrix.mul_one]
  have h6 := congrArg (· * (R * G)) h5
  simpa only [Matrix.mul_assoc, h4, Matrix.mul_one] using h6

end Algebra

section Point

/-- The derivatives along the frame as values of the differential. -/
private theorem surfaceDeriv_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → ℍ[ℝ] → V) (q : ℝ × ℍ[ℝ]) (μ : Fin 4) :
    surfaceDeriv f q (Pi.single μ 1) = alongFrame μ f q.1 q.2 :=
  Fin.cases (surfaceDeriv_single_zero f q) (surfaceDeriv_single_succ f q) μ

variable {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {t : ℝ} {x : ℍ[ℝ]}

/-- The derivatives of the Gram matrix and of the matrices of an orthonormal frame. -/
private theorem alongFrame_gram (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1})
    (hR : ∀ μ ν, IsSmoothOver W fun t x => R t x μ ν)
    (hG : ∀ μ ν, IsSmoothOver W fun t x => G t x μ ν)
    (h : ∀ {t : ℝ} {x : ℍ[ℝ]}, x ∈ W t → R t x * G t x * (R t x)ᵀ = 1) (hx : ‖x‖ = 1)
    (hxt : x ∈ W t) (μ : Fin 4) :
    let dR : Matrix (Fin 4) (Fin 4) ℝ := .of fun a b => alongFrame μ (fun t x => R t x a b) t x
    let dG : Matrix (Fin 4) (Fin 4) ℝ := .of fun a b => alongFrame μ (fun t x => G t x a b) t x
    dGᵀ = dG ∧ dR * G t x * (R t x)ᵀ + R t x * dG * (R t x)ᵀ + R t x * G t x * dRᵀ = 0 := by
  intro dR dG
  have hn : ‖x‖⁻¹ • x = x := by rw [hx, inv_one, one_smul]
  have hq : {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1} ∈ 𝓝 (t, x) :=
    hW.mem_nhds (show ‖x‖⁻¹ • x ∈ W t by rwa [hn])
  have hd {f : ℝ → ℍ[ℝ] → ℝ} (hf : IsSmoothOver W f) : HasFDerivAt
      (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2))
      (fderiv ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) (t, x)) (t, x) :=
    (((hf.contDiffAt hq).differentiableAt (by simp))).hasFDerivAt
  have ha {f : ℝ → ℍ[ℝ] → ℝ} (hf : IsSmoothOver W f) := alongFrame_eq_fderiv hx
    (hd hf).differentiableAt μ
  refine ⟨Matrix.ext fun a b => ?_, Matrix.ext fun a b => ?_⟩
  · refine (ha (hG b a)).trans ((congrArg (fun L : ℝ × ℍ[ℝ] →L[ℝ] ℝ => L (frameVector μ x))
      (EventuallyEq.fderiv_eq ?_)).trans (ha (hG a b)).symm)
    filter_upwards [hq] with q hq
    exact congrFun (congrFun (transpose_eq (h hq)) a) b
  · have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun κ _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
        ((hd (hR a κ)).mul (hd (hG κ ν))).mul (hd (hR b ν))
    have h2 := h1.unique ((hasFDerivAt_const ((1 : Matrix (Fin 4) (Fin 4) ℝ) a b)
      (t, x)).congr_of_eventuallyEq ?_)
    · have h3 := congrArg (fun L : ℝ × ℍ[ℝ] →L[ℝ] ℝ => L (frameVector μ x)) h2
      simp only [sum_apply, add_apply, smul_apply, Pi.mul_apply, hn, smul_eq_mul,
        ← ha (hR _ _), ← ha (hG _ _), zero_apply] at h3
      rw [Matrix.zero_apply, ← h3, Finset.sum_comm]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dR,
        dG, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => by ring
    · filter_upwards [hq] with q hq
      rw [← h hq, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
      exact Finset.sum_comm

end Point

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}
  {y : N}

namespace IsCobordismReading

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- The Gram matrices are smooth. -/
theorem isSmoothOver_gram (h : IsCobordismReading W G A₀ R F p) (μ ν : Fin 4) :
    IsSmoothOver W fun t x => G t x μ ν := by
  have h1 (i j : Fin 4) : IsSmoothOver W fun t x => ((R t x)ᵀ * R t x) i j :=
    show ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ∑ k, R q.1 (‖q.2‖⁻¹ • q.2) k i *
      R q.1 (‖q.2‖⁻¹ • q.2) k j) _ from
        ContDiffOn.sum fun k _ => (h.isSmoothOver k i).mul (h.isSmoothOver k j)
  refine (IsSmoothOver.matrix_inv (M := fun t x => (R t x)ᵀ * R t x) h1 (fun hx => by
    simpa using (h.det_pos hx).ne') μ ν).congr fun q hq => ?_
  have h2 : R q.1 (‖q.2‖⁻¹ • q.2) * (G q.1 (‖q.2‖⁻¹ • q.2) * (R q.1 (‖q.2‖⁻¹ • q.2))ᵀ) = 1 := by
    rw [← Matrix.mul_assoc, h.mul_mul_transpose hq]
  have h3 := mul_eq_one_comm.1 h2
  rw [Matrix.mul_assoc] at h3
  exact congrFun (congrFun (Matrix.inv_eq_left_inv h3).symm μ) ν

/-- **The covariant derivative** of a one-form in the orthonormal frame. -/
theorem deriv_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) (i j : Fin 4) :
    F.forms.deriv i (readPath R p u) y j =
      ∑ μ, ∑ ν, (R (p y).1 (p y).2 i μ * R (p y).1 (p y).2 j ν) •
        gradient G A₀ u μ ν (p y).1 (p y).2 := by
  have hG := h.isSmoothOver_gram
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  -- the derivatives of the entries of the frame
  have hR (i j ν : Fin 4) : Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j ν) y =
      ∑ μ, R (p y).1 (p y).2 i μ * alongFrame μ (fun t x => R t x j ν) (p y).1 (p y).2 := by
    rw [h.frameDeriv_comp (h.isSmoothOver j ν) hy, surfaceDeriv_eq_sum]
    simp only [surfaceDeriv_single, smul_eq_mul]
  -- the coefficients of the Levi-Civita connection
  have hI (ρ σ : Fin 4) : (G (p y).1 (p y).2)⁻¹ σ ρ = (G (p y).1 (p y).2)⁻¹ ρ σ := by
    have h1 := Matrix.transpose_nonsing_inv (G (p y).1 (p y).2)
    rw [transpose_eq (h.mul_mul_transpose hy)] at h1
    exact congrFun (congrFun h1 ρ) σ
  have hL (ν : Fin 4) := Supplements.sum_leviCivita_mul (h.mul_mul_transpose hy)
    (transpose_eq (h.mul_mul_transpose hy))
    (fun μ => .of fun a b => alongFrame μ (fun t x => R t x a b) (p y).1 (p y).2)
    (fun μ => .of fun a b => alongFrame μ (fun t x => G t x a b) (p y).1 (p y).2)
    (fun μ => (alongFrame_gram h.isOpen h.isSmoothOver hG h.mul_mul_transpose (h.norm_eq_one y) hy
      μ).1)
    (fun μ => (alongFrame_gram h.isOpen h.isSmoothOver hG h.mul_mul_transpose (h.norm_eq_one y) hy
      μ).2) frameBracket (fun i j m => T.bracket k i j m y)
    (fun μ ν ρ => ∑ σ, koszul G μ ν σ (p y).1 (p y).2 * (G (p y).1 (p y).2)⁻¹ σ ρ)
    frameBracket_swap (fun μ ν ρ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← hI ρ σ, koszul]
      simp only [Matrix.of_apply, frameBracket_swap σ μ, neg_mul, ← sub_eq_add_neg]
      have h1 : ∑ τ, (frameBracket μ ν τ * G (p y).1 (p y).2 τ σ -
          frameBracket ν σ τ * G (p y).1 (p y).2 τ μ - frameBracket μ σ τ * G (p y).1 (p y).2 τ ν) =
          ∑ τ, (frameBracket μ ν τ * G (p y).1 (p y).2 τ σ -
            frameBracket μ σ τ * G (p y).1 (p y).2 τ ν -
            frameBracket ν σ τ * G (p y).1 (p y).2 τ μ) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rw [h1]
      ring)
    (fun i j ν => by
      rw [h.sum_bracket_mul hk (fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩), hR, hR,
        frameConstants_eq_sum]
      rfl) i j ν
  -- the derivative in a gauge
  have h1 := MetricBundle.turn_deriv hk (h.isSmoothAt_readPath hu hy).isDiffAt i
  have h2 : F.forms.read k (readPath R p u) =ᶠ[𝓝 y] readPath R p u := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
    refine PiLp.ext fun j => (F.forms_turn_apply k z _ j).trans ?_
    simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply]
  have h3 : ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) ∞ (readPath R p u) y :=
    (PiLp.contDiff_toLp (p := 2) (n := ∞)).contMDiff.contMDiffAt.comp y
      (contMDiffAt_pi_space.2 (h.contMDiffAt_component hu hy))
  have h4 : Manifold.frameDeriv T.frame i (F.forms.read k (readPath R p u)) y j =
      ∑ ν, (R (p y).1 (p y).2 j ν • ∑ μ, R (p y).1 (p y).2 i μ •
        alongFrame μ (formComponent u ν) (p y).1 (p y).2 +
          (∑ μ, R (p y).1 (p y).2 i μ * alongFrame μ (fun t x => R t x j ν) (p y).1 (p y).2) •
            component u ν (p y).1 (p y).2) := by
    rw [Manifold.frameDeriv, h2.mfderiv_eq]
    refine (frameDeriv_clm_apply T.frame i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j)
      (h3.mdifferentiableAt (by simp))).symm.trans ?_
    change Manifold.frameDeriv T.frame i
      (fun z => ∑ ν, R (p z).1 (p z).2 j ν • component u ν (p z).1 (p z).2) y = _
    have hR' (ν) : MDifferentiableAt I 𝓘(ℝ) (fun z => R (p z).1 (p z).2 j ν) y :=
      (h.contMDiffAt_comp (h.isSmoothOver j ν) hy).mdifferentiableAt (by simp)
    have hu' (ν) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => component u ν (p z).1 (p z).2) y :=
      (h.contMDiffAt_comp (hu ν) hy).mdifferentiableAt (by simp)
    rw [frameDeriv_finsetSum (f := fun ν z => R (p z).1 (p z).2 j ν •
      component u ν (p z).1 (p z).2) _ _ _ fun ν _ => (hR' ν).smul (hu' ν)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [frameDeriv_fun_smul _ _ (hR' ν) (hu' ν), h.frameDeriv_comp (hu ν) hy,
      surfaceDeriv_eq_sum, hR]
    simp only [surfaceDeriv_single]
    rfl
  have h5 := congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v j) h1
  simp only [PiLp.add_apply, h4, F.forms_turn_apply, F.forms_form_apply, h2.eq_of_nhds,
    MetricFrame.connection, (hT y hk).2.1, (hT y hk).2.2.1, F.form_apply, (hT y hk).2.2.2,
    Matrix.one_apply, ite_mul, ite_smul, one_mul, one_smul, zero_mul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
  have h6 : ⁅readPath R p A₀ y i, readPath R p u y j⁆ = ∑ μ, ∑ ν,
      (R (p y).1 (p y).2 i μ * R (p y).1 (p y).2 j ν) •
        ⁅formComponent A₀ μ (p y).1 (p y).2, formComponent u ν (p y).1 (p y).2⁆ := by
    change ⁅∑ μ, R (p y).1 (p y).2 i μ • formComponent A₀ μ (p y).1 (p y).2,
      ∑ ν, R (p y).1 (p y).2 j ν • formComponent u ν (p y).1 (p y).2⁆ = _
    simp only [Ring.lie_def, Finset.sum_mul_sum, smul_sub, Finset.sum_sub_distrib,
      smul_mul_smul_comm]
    refine congrArg (_ - ·) (Finset.sum_comm.trans ?_)
    simp only [mul_comm (R (p y).1 (p y).2 j _)]
  have h7 := sum_smul_gradient (R (p y).1 (p y).2) i j
    (fun μ ν => alongFrame μ (formComponent u ν) (p y).1 (p y).2)
    (fun μ ν => ⁅formComponent A₀ μ (p y).1 (p y).2, formComponent u ν (p y).1 (p y).2⁆)
    (fun ν => formComponent u ν (p y).1 (p y).2) _ _ _ hL
  rw [h5, h6, ← add_sub_assoc]
  refine h7.trans ?_
  simp only [gradient, Finset.sum_smul]

end IsCobordismReading

end FurtherProofs.InstantonKnot
