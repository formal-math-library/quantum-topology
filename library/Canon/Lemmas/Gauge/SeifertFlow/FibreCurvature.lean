/-
The curvature along the fibres of forms which read as constant along the fibres.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Pullback
import Canon.Lemmas.Gauge.SeifertFlow.ContactInvariant
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Reading
import Canon.Lemmas.Gauge.SeifertFlow.Value
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear

/-!
# Vanishing curvature along the fibres

If one-forms `a`, `b` with matrix values read in frames over the chart as forms which do not
depend on the fibre coordinate and whose fibre components are constant and commute with the other
components, the curvature of `X ↦ a X - X b` vanishes on the generator of the circle action, as
the calculus along the fibres asks for.

## Main results

* `Gauge.SeifertFlow.IsFibreFlat`: the vanishing on the chart, with `IsFibreFlat.of_hasReading`.
* `Gauge.SeifertFlow.IsFibreFlat.of_isFibreConstant`, `of_lineForm`: the forms of the chain.
* `Gauge.SeifertFlow.twistedCurvature_field_eq_zero`: the vanishing on the manifold.
-/

open Set Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The curvature `dD + D ∧ D` of a form with matrix values on a vector space. -/
def formCurvature (D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (p u v : V) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fderiv ℝ D p u v - fderiv ℝ D p v u + (D p u * D p v - D p v * D p u)

/-- The derivative of a value of a moved form. -/
theorem fderiv_gaugeForm_apply {g : V → Matrix (Fin 2) (Fin 2) ℂ}
    {D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hg : ContDiffAt ℝ 2 g p)
    (hD : DifferentiableAt ℝ D p) (u v : V) :
    fderiv ℝ (gaugeForm g D) p u v =
      fderiv ℝ g p u * D p v * star (g p) + g p * fderiv ℝ D p u v * star (g p) +
        g p * D p v * star (fderiv ℝ g p u) -
        (fderiv ℝ (fderiv ℝ g) p u v * star (g p) + fderiv ℝ g p v * star (fderiv ℝ g p u)) := by
  have hg1 : DifferentiableAt ℝ g p := hg.differentiableAt (by simp)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDv : DifferentiableAt ℝ (fun q => D q v) p := hD.clm_apply (differentiableAt_const v)
  have hgv : DifferentiableAt ℝ (fun q => fderiv ℝ g q v) p :=
    hg2.clm_apply (differentiableAt_const v)
  have hG : DifferentiableAt ℝ (gaugeForm g D) p := by
    have hR := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip.differentiableAt
      (x := star (g p))
    have hflip := hR.comp p hg1.star
    have hleft := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).differentiableAt.comp p hg1
    exact ((hflip.clm_comp hleft).clm_comp hD).sub (hflip.clm_comp hg2)
  have e : fderiv ℝ (gaugeForm g D) p u v = fderiv ℝ (fun q => gaugeForm g D q v) p u := by
    rw [fderiv_clm_apply hG (differentiableAt_const v)]
    simp
  have e1 : fderiv ℝ (fun q => D q v) p u = fderiv ℝ D p u v := by
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    simp
  have e2 : fderiv ℝ (fun q => fderiv ℝ g q v) p u = fderiv ℝ (fderiv ℝ g) p u v := by
    rw [fderiv_clm_apply hg2 (differentiableAt_const v)]
    simp
  rw [e, show (fun q => gaugeForm g D q v) =
      fun q => g q * D q v * star (g q) - fderiv ℝ g q v * star (g q) from
        funext fun q => gaugeForm_apply g D q v,
    fderiv_fun_sub ((hg1.fun_mul hDv).fun_mul hg1.star) (hgv.fun_mul hg1.star),
    fderiv_fun_mul' (hg1.fun_mul hDv) hg1.star, fderiv_fun_mul' hg1 hDv,
    fderiv_fun_mul' hgv hg1.star, fderiv_star]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e1, e2, starL'_apply, add_mul]
  abel

/-- **The curvature of a moved form** is the moved curvature. -/
theorem formCurvature_gaugeForm {g : V → Matrix (Fin 2) (Fin 2) ℂ}
    {D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hg : ContDiffAt ℝ 2 g p)
    (hu : ∀ᶠ q in 𝓝 p, g q * star (g q) = 1 ∧ star (g q) * g q = 1)
    (hD : DifferentiableAt ℝ D p) (u v : V) :
    formCurvature (gaugeForm g D) p u v = g p * formCurvature D p u v * star (g p) := by
  have hg1 : DifferentiableAt ℝ g p := hg.differentiableAt (by simp)
  have hs : fderiv ℝ (fderiv ℝ g) p u v = fderiv ℝ (fderiv ℝ g) p v u :=
    (hg.isSymmSndFDerivAt (by simp)).eq u v
  have h1 : star (g p) * g p = 1 := hu.self_of_nhds.2
  -- the derivative of the adjoint
  have hst : ∀ w, star (fderiv ℝ g p w) = -(star (g p) * fderiv ℝ g p w * star (g p)) := fun w => by
    have h0 : fderiv ℝ (fun q => g q * star (g q)) p w = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (hu.mono fun q hq => hq.1)]
      simp
    rw [fderiv_fun_mul' hg1 hg1.star, fderiv_star] at h0
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      starL'_apply] at h0
    have h2 := congrArg (star (g p) * ·) h0
    simp only [mul_add, ← mul_assoc, h1, one_mul, mul_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have c1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, star (g p) * (g p * X) = X := fun X => by
    rw [← mul_assoc, h1, one_mul]
  simp only [formCurvature, fderiv_gaugeForm_apply hg hD, gaugeForm_apply, hst, hs]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, c1]
  abel

/-- The curvature depends on the form near the point. -/
theorem formCurvature_congr {D D' : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V}
    (h : D =ᶠ[𝓝 p] D') (u v : V) : formCurvature D p u v = formCurvature D' p u v := by
  simp only [formCurvature, h.fderiv_eq, h.eq_of_nhds]

/-- A form which does not depend on the fibre coordinate, with constant fibre component commuting
with the others, has no curvature on the fibre direction. -/
theorem formCurvature_fibre {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {φ : ℝ} {z : ℂ}
    (hD : DifferentiableAt ℝ D (φ, z)) (hinv : ∀ s, D (s, z) = D (φ, z))
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : ∀ᶠ q in 𝓝 (φ, z), D q (1, 0) = C)
    (hcomm : ∀ v, Commute C (D (φ, z) v)) (v : ℝ × ℂ) :
    formCurvature D (φ, z) (1, 0) v = 0 := by
  have h1 : fderiv ℝ D (φ, z) (1, 0) = 0 := by
    have hl : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × ℂ)) (1, 0) φ :=
      (hasDerivAt_id φ).prodMk (hasDerivAt_const φ z)
    have h := hD.hasFDerivAt.comp_hasDerivAt φ hl
    rw [show (D ∘ fun s : ℝ => ((s, z) : ℝ × ℂ)) = fun _ => D (φ, z) from funext hinv] at h
    exact h.unique (hasDerivAt_const φ _)
  have h2 : fderiv ℝ D (φ, z) v (1, 0) = 0 := by
    have h := fderiv_clm_apply hD (differentiableAt_const ((1, 0) : ℝ × ℂ))
    have h' := congrArg (fun L : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) h
    rw [Filter.EventuallyEq.fderiv_eq hC] at h'
    simpa using h'.symm
  rw [formCurvature, h1, h2, hC.self_of_nhds, (hcomm v).eq]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b)

/-- The curvature of the form vanishes on the fibre direction of the chart. -/
def IsFibreFlat (f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v,
    formCurvature (pullbackForm f B.chart) p (1, 0) v = 0

variable {B} {f f' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}

/-- A form that reads in a frame as constant along the fibre, with constant fibre component
commuting with the others, has no curvature on the fibre direction. -/
theorem IsFibreFlat.of_hasReading {n : Fin 3 → Fin 2 → ℤ} {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsPantsFrame α β a b n G) {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ContDiffOn ℝ ∞ D (univ ×ˢ {0, 1}ᶜ))
    (hinv : ∀ φ ψ z, z ∈ ({0, 1} : Set ℂ)ᶜ → D (φ, z) = D (ψ, z))
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = C)
    (hcomm : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v, Commute C (D p v))
    (hf : HasReading B G D f) : IsFibreFlat B f := fun p hp v => by
  have hP : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (((finite_singleton _).insert _).isClosed.isOpen_compl)
  have hev : ∀ᶠ q in 𝓝 p, q ∈ (univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ :=
    hP.mem_nhds ⟨mem_univ _, hp⟩
  have he : pullbackForm f B.chart =ᶠ[𝓝 p] gaugeForm G D := hev.mono fun q hq =>
    ContinuousLinearMap.ext fun w => by rw [pullbackForm_apply]; exact hf q hq.2 w
  rw [formCurvature_congr he, formCurvature_gaugeForm
    ((hG.contDiffOn.contDiffAt (hP.mem_nhds ⟨mem_univ _, hp⟩)).of_le (by norm_cast))
    (hev.mono fun q hq => ⟨Matrix.mem_unitaryGroup_iff.1 (hG.mem_unitaryGroup q.1 q.2 hq.2),
      Matrix.mem_unitaryGroup_iff'.1 (hG.mem_unitaryGroup q.1 q.2 hq.2)⟩)
    ((hD.contDiffAt (hP.mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt (by simp)),
    formCurvature_fibre (φ := p.1) (z := p.2)
      ((hD.contDiffAt (hP.mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt (by simp))
      (fun s => hinv s p.1 p.2 hp) (hev.mono fun q hq => hC q hq.2) (hcomm p hp) v,
    mul_zero, zero_mul]

/-- Forms constant along the fibre with scalar fibre component have no curvature there. -/
theorem IsFibreFlat.of_isFibreConstant {n : Fin 3 → Fin 2 → ℤ}
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G) {c : ℝ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : IsFibreConstant α β n (fun _ => c) D) (hf : HasReading B G D f) : IsFibreFlat B f :=
  .of_hasReading hG hD.contDiffOn hD.invariant (fun p hp => hD.fibre p hp)
    (fun p _ v => by
      rw [imagDiag_apply, ← Matrix.smul_one_eq_diagonal]
      exact (Commute.one_left _).smul_left _) hf

/-- Configurations of two lines have no curvature on the fibre direction. -/
theorem IsFibreFlat.of_lineForm {n : Fin 3 → Fin 2 → ℤ} {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsPantsFrame α β a b n G) {c : Fin 2 → ℝ} (hf : HasReading B G (lineForm α β n c) f) :
    IsFibreFlat B f :=
  .of_hasReading hG contDiffOn_lineForm (fun φ ψ z _ => lineForm_periodic n c φ ψ z)
    (fun p _ => lineForm_fibre p)
    (fun p _ v => by
      rw [lineForm_apply, imagDiag_apply, imagDiag_apply]
      exact Matrix.commute_diagonal _ _) hf

/-- The zero form has no curvature. -/
theorem isFibreFlat_zero : IsFibreFlat B (0 : (x : M) →
    TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) := fun p _ v => by
  have he : pullbackForm (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ) B.chart = 0 := funext fun q => ContinuousLinearMap.ext fun w => by
    rw [pullbackForm_apply]
    rfl
  simp [formCurvature, he]

variable (hβ : ∀ i, 0 < β i)

include hβ in
/-- The derivative of a smooth form on the chart. -/
theorem extDeriv_chart (hf : Manifold.IsSmoothForm (𝓡 3) f) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1} : Set ℂ)ᶜ) (u v : ℝ × ℂ) :
    Manifold.extDeriv (𝓡 3) f (B.chart p) ![chartVector B p u, chartVector B p v] =
      fderiv ℝ (pullbackForm f B.chart) p u v - fderiv ℝ (pullbackForm f B.chart) p v u := by
  have hs := contDiffAt_pullback_chart (B := B) hβ hf hp
  have h1 := Manifold.extDeriv_pullback_apply (eventually_contMDiffAt_chart (B := B) hβ hp)
    ((hf.contDiffWithinAt (B.chart p)).differentiableWithinAt (by simp))
  have h3 := Manifold.extDeriv_oneForm_apply (hs.differentiableAt (by simp)) u v
  rw [h1, Manifold.pullback_apply] at h3
  have hd : DifferentiableAt ℝ (pullbackForm f B.chart) p := by
    refine (((oneForm (F := ℝ × ℂ)).symm.contDiff.contDiffAt.comp p hs).differentiableAt
      (by simp)).congr_of_eventuallyEq (.of_forall fun q => ContinuousLinearMap.ext fun w => ?_)
    rw [pullbackForm_apply]
    refine (pullback_chart_one (B := B) f q w).symm.trans
      (congrArg (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart f q) ?_)
    funext k
    fin_cases k
    rfl
  have hw : ∀ w : ℝ × ℂ, (fun q => (show (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart f q) ![w]) =
        fun q => pullbackForm f B.chart q w := fun w => funext fun q => by
    rw [pullbackForm_apply]
    exact pullback_chart_one (B := B) f q w
  have hap : ∀ s w : ℝ × ℂ, fderiv ℝ (fun q => pullbackForm f B.chart q w) p s =
      fderiv ℝ (pullbackForm f B.chart) p s w := fun s w => by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [← hap, ← hap, ← hw, ← hw]
  refine Eq.trans (congrArg (Manifold.extDeriv (𝓡 3) f (B.chart p)) (funext fun k => ?_)) h3
  fin_cases k <;> rfl

include hβ in
/-- **The curvature of the coefficient of a pair vanishes on the generator.** -/
theorem twistedCurvature_field_eq_zero {a' b' : skewHermitianForms (𝓡 3) M}
    (ha : IsFibreFlat B a'.1) (hb : IsFibreFlat B b'.1) (x : M) (w : TangentSpace (𝓡 3) x) :
    twistedCurvature (matrixPair (𝓡 3) M (a', b')).1 x ((B.fibreData hβ).field x) w = 0 := by
  set Φ := (matrixPair (𝓡 3) M (a', b')).1 with hΦdef
  have hΦ : Manifold.IsSmoothForm (𝓡 3) Φ := (matrixPair (𝓡 3) M (a', b')).2.1
  -- the curvature as a smooth two-form
  set F := Manifold.extDeriv (𝓡 3) Φ + Manifold.wedgeOne (𝓡 3)
    (ContinuousLinearMap.compL ℝ MatrixValues MatrixValues MatrixValues) Φ Φ
  have hF : Manifold.IsSmoothForm (𝓡 3) F :=
    hΦ.extDeriv.add (Manifold.IsSmoothForm.wedgeOne _ hΦ hΦ)
  have hFv : ∀ (y : M) (u v : TangentSpace (𝓡 3) y),
      F y ![u, v] = twistedCurvature Φ y u v := fun y u v => by
    simp only [F, Pi.add_apply, ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply_one,
      twistedCurvature, ContinuousLinearMap.compL_apply, add_sub_assoc]
  have hzero : (B.fibreData hβ).contractForm 1 F = 0 := by
    refine B.eq_zero_of_forall_chart hβ (FibreData.isSmoothForm_contractForm
      finrank_euclideanSpace_fin (hasSmoothStar _ o _) 1 F hF) fun p hp => ?_
    refine ContinuousAlternatingMap.ext fun s => ?_
    obtain ⟨v, hv⟩ := (B.bijective_mfderiv_chart hβ hp).2 (s 0)
    have hX : (B.fibreData hβ).field (B.chart p) = chartVector B p (1, 0) :=
      B.circleField_chart hβ hp
    rw [FibreData.contractForm_apply, show Matrix.vecCons ((B.fibreData hβ).field (B.chart p)) s =
      ![chartVector B p (1, 0), chartVector B p v] from by
        funext k; fin_cases k <;> simp [hX, chartVector, hv], hFv]
    refine ContinuousLinearMap.ext fun X => valueMatrix.injective ?_
    have hd : Manifold.extDeriv (𝓡 3) Φ (B.chart p)
        ![chartVector B p (1, 0), chartVector B p v] =
      matrixMulLeft (Manifold.extDeriv (𝓡 3) a'.1 (B.chart p)
        ![chartVector B p (1, 0), chartVector B p v]) -
      matrixMulRight (Manifold.extDeriv (𝓡 3) b'.1 (B.chart p)
        ![chartVector B p (1, 0), chartVector B p v]) := by
      have e : Φ = (fun y => matrixMulLeft.compContinuousAlternatingMap (a'.1 y)) +
          fun y => (-matrixMulRight).compContinuousAlternatingMap (b'.1 y) :=
        oneForm_ext fun y u => ContinuousLinearMap.ext fun X => by
          simp [hΦdef, coe_matrixPair, matrixPairForm, compForm_apply, sub_eq_add_neg]
      rw [e, Manifold.extDeriv_add (Manifold.IsSmoothForm.clm_comp contMDiff_const a'.2.1)
        (Manifold.IsSmoothForm.clm_comp contMDiff_const b'.2.1), Pi.add_apply,
        ContinuousAlternatingMap.add_apply, Manifold.extDeriv_comp_continuousLinearMap _ a'.2.1,
        Manifold.extDeriv_comp_continuousLinearMap _ b'.2.1]
      simp [sub_eq_add_neg]
    have h1 := ha p hp v
    have h2 := hb p hp v
    have k1 := extDeriv_chart (B := B) hβ a'.2.1 hp (1, 0) v
    have k2 := extDeriv_chart (B := B) hβ b'.2.1 hp (1, 0) v
    simp only [formCurvature] at h1 h2
    erw [← k1, pullbackForm_apply, pullbackForm_apply] at h1
    erw [← k2, pullbackForm_apply, pullbackForm_apply] at h2
    rw [twistedCurvature, hd]
    simp only [_root_.add_apply, _root_.sub_apply, map_add, map_sub,
      ContinuousLinearMap.comp_apply, valueMatrix_mulLeft, valueMatrix_mulRight, hΦdef,
      coe_matrixPair, valueMatrix_matrixPairForm, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, _root_.zero_apply, map_zero]
    rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
    simp only [chartVector]
    noncomm_ring
  rw [← hFv, ← FibreData.contractForm_apply, hzero]
  rfl

end Gauge.SeifertFlow

end
