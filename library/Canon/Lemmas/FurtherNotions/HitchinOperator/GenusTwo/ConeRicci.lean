/-
The density of homogeneous coordinates is that of a Ricci potential.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Operator.InvariantDensity
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeDensity

/-!
# The density of homogeneous coordinates and the Ricci form

In holomorphic coordinates of the moduli space the homogeneous coordinates and their derivatives
have a holomorphic determinant.  It relates the volume form to the Levi form of the norm, so the
density that the homogeneous coordinates give is that of a Ricci potential.

## Main results

* `FurtherNotions.HitchinOperator.levi_logDensity_coneDensity`
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn Disproofs
open scoped Manifold MatrixGroups Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

section Coefficients

variable {k r : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]

/-- The coefficients of `r + 1` sections in a holomorphic frame, and their derivatives. -/
def coeffMatrix (L : PositiveLine k r M P) (s : P → Fin (r + 1) → ℂ) (x : M) (w : Fin r → ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  of (Fin.cons (fun b => L.coeff 1 (fun p => s p b) x w) fun a b =>
    fderiv ℂ (L.coeff 1 (fun p => s p b) x) w (Pi.single a 1))

/-- The determinant of the coefficients and their derivatives is holomorphic. -/
theorem differentiableOn_det_coeffMatrix {L : PositiveLine k r M P} {s : P → Fin (r + 1) → ℂ}
    (hs : ∀ b, (fun p => s p b) ∈ L.holomorphicSections 1) (x : M) :
    DifferentiableOn ℂ (fun w => (coeffMatrix L s x w).det) (L.chart x).target := by
  have h : ∀ i j, DifferentiableOn ℂ (fun w => coeffMatrix L s x w i j) (L.chart x).target :=
    fun i j => Fin.cases ((hs j).2 x) (fun a => (StableMappingClass.Moduli.differentiableOn_fderiv
      (L.chart x).open_target ((hs j).2 x)).clm_apply (differentiableOn_const _)) i
  simp only [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul
    fun w hw => (HasFDerivAt.finsetProd fun i _ => ((h (σ i) i).differentiableAt
      ((L.chart x).open_target.mem_nhds hw)).hasFDerivAt).differentiableAt.differentiableWithinAt

end Coefficients

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

section Frame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {L : letI := Q.charted
    PositiveLine (moduliDim g n) r (irreducibleModuli g n d) (IrrTotal Q)}
  (hL : IsPrequantumLine Q h hh L) {x : irreducibleModuli g n d} {p : IrrTotal Q}
  (hp : letI := Q.charted; Q.projIrr p ∈ (L.chart x).source)
include hL hp

/-- The derivative of a holomorphic section along a horizontal vector, in a holomorphic frame. -/
theorem rawDeriv_section_eq {s : IrrTotal Q → ℂ}
    (hs : letI := Q.charted; s ∈ L.holomorphicSections 1)
    {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))} (hv : Q.θ p v = 0) :
    letI := Q.charted
    rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v =
      L.frame x p * fderiv ℂ (L.coeff 1 s x) (L.chart x (Q.projIrr p))
        (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) (L.chart x) (Q.projIrr p) (Q.dproj p v)) +
      covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1 (L.frame x) p v / L.frame x p * s p := by
  let := Q.charted
  let := Q.isManifold
  have hf := PositiveLine.IsLineOf.frame hL x
  have hc := PositiveLine.IsLineOf.chart hL x
  have h0 := hf.ne_zero p hp
  have hs1 := (hL.mem_smoothSections_iff (k := 1)).1 hs.1
  have h1 := rawDeriv_div_pow (k := 1) Q.θ ((hs1.1 p).mdifferentiableAt (by simp))
    ((hf.contMDiffAt p hp).mdifferentiableAt (by simp)) h0 v
  have h2 : (fun q => s q / L.frame x q ^ 1) =ᶠ[𝓝 p]
      L.coeff 1 s x ∘ L.chart x ∘ Q.projIrr := by
    filter_upwards [Q.contMDiff_proj.continuous.continuousAt.eventually
      ((L.chart x).open_source.mem_nhds hp)] with q hq
    have h3 : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
    have h4 := hs.1.1 x q (by rwa [h3])
    rw [h3] at h4
    rw [h4, mul_div_cancel_right₀ _ (pow_ne_zero 1 (hf.ne_zero q hq))]
    rfl
  have h3 := ((hs.2 x).differentiableAt ((L.chart x).open_target.mem_nhds
    ((L.chart x).map_source hp))).hasFDerivAt.restrictScalars ℝ
  have h4 := h3.hasMFDerivAt.comp p ((hc.mdifferentiable.mdifferentiableAt hp).hasMFDerivAt.comp p
    (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt)
  have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
    (h2.mfderiv_eq.trans h4.mfderiv)
  have h6 : covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1 s p v =
      rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v + ((1 : ℕ) * Q.θ p v : ℝ) * Complex.I * s p :=
    rfl
  have h7 := h1.symm.trans h5
  rw [h6, hv, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at h7
  refine Eq.trans ?_ (congrArg (L.frame x p * · + covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1 (L.frame x)
    p v / L.frame x p * s p) h7)
  field_simp
  push_cast
  ring

/-- The determinant of sections and their horizontal derivatives, in a holomorphic frame. -/
theorem det_section_eq {s : IrrTotal Q → Fin (r + 1) → ℂ}
    (hs : letI := Q.charted; ∀ b, (fun p => s p b) ∈ L.holomorphicSections 1)
    {v : Fin r → EuclideanSpace ℝ (Fin (moduliDim g n + 1))} (hv : ∀ a, Q.θ p (v a) = 0)
    (hv' : letI := Q.charted
      ∀ a, Q.dproj p (v a) = rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) (L.chart x).symm
        (L.chart x (Q.projIrr p)) (Pi.single a 1)) :
    letI := Q.charted
    (of (Fin.cons (s p) fun a b => rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => s p b) p
      (v a))).det = L.frame x p ^ (r + 1) * (coeffMatrix L s x (L.chart x (Q.projIrr p))).det := by
  let := Q.charted
  have h1 : ∀ b, s p b = L.frame x p *
      L.coeff 1 (fun p => s p b) x (L.chart x (Q.projIrr p)) := fun b => by
    have h2 : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
    have h3 := (hs b).1.1 x p (by rwa [h2])
    rw [h2, pow_one] at h3
    exact h3.trans (mul_comm _ _)
  refine (det_eq_of_forall_row_eq_smul_add_const (B := L.frame x p • coeffMatrix L s x
    (L.chart x (Q.projIrr p))) (Fin.cons 0 fun a => covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1
      (L.frame x) p (v a) / L.frame x p) 0 (Fin.cons_zero _ _) fun i b =>
        Fin.cases ?_ (fun a => ?_) i).trans (by rw [det_smul, Fintype.card_fin])
  · rw [Fin.cons_zero, zero_mul, add_zero]
    exact h1 b
  · have h2 := rawDeriv_section_eq hL hp (hs b) (hv a)
    rw [hv', h1 b] at h2
    have h3 := rawDeriv_chart_symm (L.contMDiffOn_chart x) (L.contMDiffOn_symm x)
      ((L.chart x).map_source hp) (Pi.single a 1)
    rw [(L.chart x).left_inv hp] at h3
    rw [h3] at h2
    exact h2

end Frame

variable {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin (r + 1) → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ}
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  (hm : moduliDim g n + 2 = 2 * (r + 1))

include hF hy hm in
/-- The volume form and the Levi form of the norm. -/
theorem det_kahlerMatrix_eq {p : IrrTotal Q} {τ : (Fin r → ℂ) → irreducibleModuli g n d}
    {w : Fin r → ℂ} (hτ : letI := Q.charted
      IsHolomorphicParam (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) τ w) (hp : Q.projIrr p = τ w)
    {v : Fin r → EuclideanSpace ℝ (Fin (moduliDim g n + 1))} (hv : ∀ a, Q.θ p (v a) = 0)
    (hv' : letI := Q.charted
      ∀ a, Q.dproj p (v a) = rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) τ w (Pi.single a 1)) :
    letI := Q.charted
    (kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ w).det =
      (‖(of (Fin.cons (Z y p.1) fun a b => rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun p : IrrTotal Q => Z y p.1 b) p (v a))).det‖ ^ 2 : ℝ) *
          (levi (coneNorm Z y) (Z y p.1)).det := by
  let := Q.charted
  let := Q.isManifold
  rw [show (fun a b => rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p : IrrTotal Q => Z y p.1 b) p
    (v a)) = fun a => rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin (r + 1) → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p (v a) from
        funext₂ fun a b => (hF.mfderiv_frame_apply hy p (v a) b).symm]
  set P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := of (Fin.cons (Z y p.1) fun a =>
    rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin (r + 1) → ℂ) (fun p : IrrTotal Q => Z y p.1) p (v a))
  set K := levi (coneNorm Z y) (Z y p.1)
  have hG : ∀ i k, (P * K * Pᴴ) i k = P i ⬝ᵥ K *ᵥ star (P k) := fun i k => by
    rw [Matrix.mul_assoc]
    rfl
  have hβ : ∀ c, ∃ β, IsFrameCovector Q (Z y) p (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (Q.projIrr p)) (Q.dproj p (v c)) β := fun c => by
    obtain ⟨v', h⟩ := (bijective_dproj_θ Q p).2 (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p (v c)), 0)
    exact ⟨_, hF.isFrameCovector_formDbar hy hm (Prod.ext_iff.1 h).1⟩
  choose β hβ using hβ
  have hK : ∀ c, K *ᵥ star (P (Fin.succ c)) = Complex.I • β c := fun c =>
    levi_coneNorm_rawDeriv hF hy hm (hv c) (hβ c)
  have h0 : ∀ k, (P * K * Pᴴ) 0 k = if k = 0 then 1 else 0 := fun k => by
    rw [hG]
    refine Fin.cases ?_ (fun c => ?_) k
    · rw [show K *ᵥ star (P 0) = _ from levi_coneNorm_self hF hy hm p, dotProduct_comm]
      exact hF.frameCovector_dotProduct_self hy hm p
    · rw [hK, dotProduct_smul, dotProduct_comm]
      exact (congrArg (Complex.I • ·) (hβ c).apply_self).trans (smul_zero _)
  have h1 : (P * K * Pᴴ).submatrix Fin.succ Fin.succ =
      kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ w := by
    ext a c
    rw [submatrix_apply, hG, hK, dotProduct_smul, dotProduct_comm]
    refine (congrArg (Complex.I • ·) ((hβ c).apply_mfderiv (v a))).trans ?_
    rw [hv', hv', hp]
    set D := rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) τ w
    have h2 : D (Complex.I • Pi.single c 1) = Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (τ w) (D (Pi.single c 1)) := hτ.map_smul_I.self_of_nhds _
    have h3 : Q.form (τ w) (D (Pi.single a 1)) (D (Complex.I • Pi.single c 1)) =
        Q.form (τ w) (D (Pi.single c 1)) (Q.complexStructure (C.lift y)
          (C.isTeichmullerPoint_lift y) (τ w) (D (Pi.single a 1))) := by
      rw [h2, form_swap, form_complexStructure_comm, form_swap, neg_neg]
    have h4 : ∀ X Y, Q.curvatureForm (τ w) X Y = 2 * Real.pi * Q.form (τ w) X Y := fun _ _ => rfl
    have h5 : kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ w a c = Real.pi *
      (Q.form (τ w) (D (Pi.single a 1)) (D (Complex.I • Pi.single c 1)) -
        Complex.I * Q.form (τ w) (D (Pi.single a 1)) (D (Pi.single c 1))) := rfl
    rw [h5, h3, h4, h4, form_swap (τ w) (D (Pi.single a 1)), smul_eq_mul]
    push_cast
    linear_combination (-Real.pi * Q.form (τ w) (D (Pi.single c 1)) (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (τ w) (D (Pi.single a 1))) : ℂ) * Complex.I_mul_I
  have h3 : (P * K * Pᴴ).det = ((P * K * Pᴴ).submatrix Fin.succ Fin.succ).det := by
    rw [det_succ_row_zero, Finset.sum_eq_single 0 (fun k _ hk => by rw [h0, if_neg hk]; simp)
      (fun h => absurd (Finset.mem_univ _) h), h0]
    simp
  rw [← h1, ← h3, det_mul, det_mul, det_conjTranspose, mul_right_comm]
  exact congrArg (· * _) ((Complex.mul_conj' _).trans (Complex.ofReal_pow _ 2).symm)

include hF hy hm in
/-- The density of homogeneous coordinates in a holomorphic chart. -/
theorem logDensity_coneDensity {L : letI := Q.charted
      PositiveLine (moduliDim g n) r (irreducibleModuli g n d) (IrrTotal Q)}
    (hL : IsPrequantumLine Q (C.lift y) (C.isTeichmullerPoint_lift y) L)
    {x : irreducibleModuli g n d} {w : Fin r → ℂ} (hw : letI := Q.charted; w ∈ (L.chart x).target) :
    letI := Q.charted
    (coeffMatrix L (fun p : IrrTotal Q => Z y p.1) x w).det ≠ 0 ∧
      logDensity (𝓡 (moduliDim g n)) Q.form (coneDensity Z y) (L.chart x).symm w =
        -(r + 1) * L.weight x w +
          Real.log (‖(coeffMatrix L (fun p : IrrTotal Q => Z y p.1) x w).det‖ ^ 2) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨p, hp⟩ := surjective_projIrr Q ((L.chart x).symm w)
  have hps : Q.projIrr p ∈ (L.chart x).source := hp ▸ (L.chart x).map_target hw
  have hpw : L.chart x (Q.projIrr p) = w := by rw [hp, (L.chart x).right_inv hw]
  have hc := (PositiveLine.IsLineOf.chart hL x).isHolomorphicParam hw
  choose v hv using fun a => (bijective_dproj_θ Q p).2
    (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) (L.chart x).symm w (Pi.single a 1), 0)
  have hv0 : ∀ a, Q.θ p (v a) = 0 := fun a => (Prod.ext_iff.1 (hv a)).2
  have hv1 : ∀ a, Q.dproj p (v a) = rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n))
    (L.chart x).symm w (Pi.single a 1) := fun a => (Prod.ext_iff.1 (hv a)).1
  have h1 := det_kahlerMatrix_eq hF hy hm hc hp hv0 hv1
  have h2 := det_section_eq hL hps (s := fun p : IrrTotal Q => Z y p.1) (fun b =>
    (hL.mem_holomorphicSections_iff (k := 1)).2 ⟨(hF.mem_verlindeFibre y hy b).1,
      (hF.mem_verlindeFibre y hy b).2.1⟩) hv0 (by rwa [hpw])
  have h5 := L.norm_frame x p (by rwa [PositiveLine.IsLineOf.proj_eq hL])
  rw [PositiveLine.IsLineOf.proj_eq hL, hpw] at h5
  rw [h2, hpw, norm_mul, norm_pow, mul_pow, pow_right_comm, h5] at h1
  have hK := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm p)).1
  have h3 := (Complex.pos_iff.1 ((isKahlerForm_form Q _).posDef hc).det_pos).1
  rw [h1, Complex.re_ofReal_mul] at h3
  have h4 := (pos_of_mul_pos_left h3 hK.le).ne'
  refine ⟨fun h0 => h4 (by simp [h0]), ?_⟩
  rw [logDensity, h1, Complex.re_ofReal_mul, ← hp, coneDensity_projIrr hF hy hm,
    Real.log_mul h4 hK.ne', Real.log_mul (left_ne_zero_of_mul h4) (right_ne_zero_of_mul h4),
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  ring

/-- **The density of homogeneous coordinates** is that of a Ricci potential. -/
theorem levi_logDensity_coneDensity {m : ℕ} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V) (hm : moduliDim g n + 2 = 2 * m)
    {τ : (Fin r → ℂ) → irreducibleModuli g n d} {w : Fin r → ℂ} (hτ : letI := Q.charted
      IsHolomorphicParam (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) τ w) :
    letI := Q.charted
    levi (logDensity (𝓡 (moduliDim g n)) Q.form (coneDensity Z y) τ) w =
      (-m : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ w := by
  let := Q.charted
  let := Q.isManifold
  have hr : r * 2 = moduliDim g n := by
    have h1 := (LinearEquiv.ofBijective (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) τ
      w).toLinearMap hτ.bijective).finrank_eq
    simpa [Module.finrank_pi_fintype] using h1
  obtain rfl : m = r + 1 := by omega
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨L, hL⟩ : ∃ L : PositiveLine (moduliDim g n) r (irreducibleModuli g n d) (IrrTotal Q),
      IsPrequantumLine Q (C.lift y) hh L := by
    obtain rfl : r = (n ^ 2 - 1) * (g - 1) := by
      have h1 : moduliDim g n = 2 * ((n ^ 2 - 1) * (g - 1)) := rfl
      omega
    exact exists_isPrequantumLine (hasHolomorphicFunctionsAt_complexStructure Q hh)
  obtain ⟨x, hx⟩ : ∃ x, τ w = x := ⟨_, rfl⟩
  have hc := PositiveLine.IsLineOf.chart hL x
  have hxs := L.mem_source x
  refine (isKahlerForm_form Q hh).levi_logDensity_congr (isSmoothFunction_coneDensity hF hy hm) hτ
    (hc.isHolomorphicParam ((L.chart x).map_source hxs)) (hx.trans ((L.chart x).left_inv hxs).symm)
      ?_
  have hz := (L.chart x).map_source hxs
  have h1 := levi_comp_add (L.chart x).open_target hz differentiableOn_id (L.chart x).open_target
    (φ := fun w => -(r + 1) * L.weight x w) (contDiffOn_const.mul (L.contDiffOn_weight x))
    (fun _ h => h) (differentiableOn_det_coeffMatrix (fun b =>
      (hL.mem_holomorphicSections_iff (k := 1)).2 ⟨(hF.mem_verlindeFibre y hy b).1,
        (hF.mem_verlindeFibre y hy b).2.1⟩) x)
    (fun w hw => (logDensity_coneDensity hF hy hm hL hw).1)
    fun w hw => (logDensity_coneDensity hF hy hm hL hw).2
  have h2 : jacobian (id : (Fin r → ℂ) → Fin r → ℂ) (L.chart x x) = 1 := by
    ext b a
    simp [jacobian, one_apply, Pi.single_apply]
  have h3 := levi_sum_mul (s := {()}) (a := -(r + 1)) (φ := fun _ => L.weight x)
    fun _ _ => (L.contDiffOn_weight x).contDiffAt ((L.chart x).open_target.mem_nhds hz)
  simp only [Finset.sum_singleton] at h3
  rw [h1, h2, id, h3, hL.levi_weight hz]
  simp

end FurtherNotions.HitchinOperator

end
