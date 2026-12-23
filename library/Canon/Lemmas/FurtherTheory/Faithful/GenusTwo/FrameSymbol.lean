/-
The symbols of Hitchin's operators in homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameClauses

/-!
# The symbols of Hitchin's operators in homogeneous coordinates

The symbol of the operator of `frameOperator` is given by its quadratic coefficients, so it is that
of Hitchin's operator.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.isFrameCovector_dHol`
* `FurtherTheory.Faithful.IsHitchinFrame.hasSecondOrderSymbol_frameOperator`
-/

open FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups Matrix

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The differential of a smooth function on the moduli space, lifted to the circle bundle. -/
theorem mfderiv_comp_projIrr {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => (f (Q.projIrr p) : ℂ)) p v) : ℂ) =
      Q.dFunction f (Q.projIrr p) (Q.dproj p v) := by
  let := Q.charted
  have h1 := (hf.mdifferentiable (by simp) (Q.projIrr p)).hasMFDerivAt
  have h2 := h1.comp p (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt
  have h3 := (Complex.ofRealCLM.hasMFDerivAt (x := f (Q.projIrr p))).comp p h2
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h3.mfderiv

namespace IsHitchinFrame

variable {C : TeichmullerCoordinates g N} {W : Set (EuclideanSpace ℝ (Fin N))}
  {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}
  {s s' : IrrTotal Q → ℂ}

include hF hy

/-- The multiples by `√-1` of the derivatives of the coordinates. -/
theorem exists_I_smul_mfderiv (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    ∃ v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
        (Q.dproj p v) ∧
      Complex.I • (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
          (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) =
        ((Q.θ p v : ℝ) : ℂ) • Z y p.1 + (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
          (fun p : IrrTotal Q => Z y p.1) p v') : Fin m → ℂ) := by
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), 0)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
  refine ⟨v', h1, funext fun a => ?_⟩
  have h3 : Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v' =
      Complex.I * Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v :=
    (hF.mem_verlindeFibre y hy a).2.1 p v v' h1
  simp only [QuantumModuli.cov, covDeriv] at h3
  have h4 : Q.θ p v' = 0 := h2
  rw [h4] at h3
  rw [Pi.smul_apply, Pi.add_apply, hF.mfderiv_frame_apply hy, hF.mfderiv_frame_apply hy,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [PNat.one_coe, Nat.cast_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h3
  linear_combination (-1 : ℂ) * h3 - ((Q.θ p v : ℝ) : ℂ) * Z y p.1 a * Complex.I_sq

variable (hm : moduliDim g n + 2 = 2 * m)

include hm

/-- The functions on the cone of smooth functions on the moduli space are smooth. -/
theorem contDiffAt_coneFunction_projIrr {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) (p : IrrTotal Q) :
    ContDiffAt ℝ ∞ (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
      fun p => (f (Q.projIrr p) : ℂ)) (Z y p.1) := by
  let := Q.charted
  have h : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun p => (f (Q.projIrr p) : ℂ) :=
    Complex.ofRealCLM.contMDiff.comp (hf.comp Q.contMDiff_proj)
  exact ContDiffAt.comp (Z y p.1) (g := fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) =>
    coneFunction (fun p : IrrTotal Q => Z x.1 p.1) 0 (fun p => (f (Q.projIrr p) : ℂ)) x.2)
      (f := fun z => (y, z)) (Faithful.contDiffAt_coneFunction
        (Z := fun y (p : IrrTotal Q) => Z y p.1) (S := fun _ p => (f (Q.projIrr p) : ℂ))
        (hF.contMDiffAt_frame hy p) (hF.eq_zero_of_smul_add hy p) (by omega)
        (h.comp contMDiff_snd).contMDiffAt ((hF.isOpen.eventually_mem hy).mono fun y hy =>
          hF.isHomogeneousAlong_proj hy fun m => (f m : ℂ))) (by fun_prop)

/-- The derivatives of type `(1, 0)` of the functions with the differential `ω(X, ·)`. -/
theorem isFrameCovector_dHol {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    {p : IrrTotal Q} {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X fun a =>
        dHol (Pi.single a 1) (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
          fun p => (f (Q.projIrr p) : ℂ)) (Z y p.1) := by
  have hφ := (hF.contDiffAt_coneFunction_projIrr hy hm hf p).differentiableAt (by simp)
  have hh := hF.isHomogeneousAlong_proj hy fun m => (f m : ℂ)
  set φ := coneFunction (fun p : IrrTotal Q => Z y p.1) 0 fun p => (f (Q.projIrr p) : ℂ)
  have hφf : ∀ p : IrrTotal Q, φ (Z y p.1) = f (Q.projIrr p) := fun p => by
    simpa using hh.coneFunction_apply one_ne_zero p
  have h0 : ∀ a : ℂ, fderiv ℝ φ (Z y p.1) (a • Z y p.1) = 0 := fun a => by
    rw [fderiv_smul_self hφ (k := 0), Nat.cast_zero, zero_mul, zero_mul]
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact hh.coneFunction_smul_apply ha _
  have h1 : ∀ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      fderiv ℝ φ (Z y p.1) (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) =
          Q.curvatureForm (Q.projIrr p) X (Q.dproj p v) := fun v => by
    have h := hφ.hasFDerivAt.hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h' : (φ ∘ fun p : IrrTotal Q => Z y p.1) = fun p => (f (Q.projIrr p) : ℂ) := funext hφf
    rw [h'] at h
    rw [hX, ← mfderiv_comp_projIrr hf]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
      h.mfderiv).symm
  have h2 : ∀ e : Fin m → ℂ, (fun a => dHol (Pi.single a 1) φ (Z y p.1)) ⬝ᵥ e =
      dHol e φ (Z y p.1) := fun e => by
    rw [dHol_eq_sum, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨?_, fun v => ?_⟩
  · have h3 := h0 1
    rw [one_smul] at h3
    rw [h2, dHol, wirtinger, h3, h0, smul_zero, add_zero, smul_zero]
  · obtain ⟨v', hv', hIv⟩ := hF.exists_I_smul_mfderiv hy p v
    rw [h2, dHol, wirtinger, hIv, map_add, h0, h1, h1, hv', smul_eq_mul, smul_eq_mul]
    ring

/-- **The symbol of Hitchin's operators in homogeneous coordinates.** -/
theorem hasSecondOrderSymbol_frameOperator (l : ℕ) (i : Fin N) :
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) k l X) (frameOperator Z q k l y i) := by
  let c : (irreducibleModuli g n d → ℝ) → (Fin m → ℂ) → ℂ := fun F =>
    coneFunction (fun p : IrrTotal Q => Z y p.1) 0 fun p => (F (Q.projIrr p) : ℂ)
  have hc : ∀ (F : irreducibleModuli g n d → ℝ) (p : IrrTotal Q) (a : ℂ), a ≠ 0 →
      c F (a • Z y p.1) = F (Q.projIrr p) := fun F p a ha => by
    have h := (hF.isHomogeneousAlong_proj hy fun m => (F m : ℂ)).coneFunction_apply ha p
    rwa [pow_zero, one_mul] at h
  have hc0 : ∀ (F : irreducibleModuli g n d → ℝ) (p : IrrTotal Q), F (Q.projIrr p) = 0 →
      c F (Z y p.1) = 0 := fun F p h => by
    have h1 := hc F p 1 one_ne_zero
    rwa [one_smul, h, Complex.ofReal_zero] at h1
  -- products of functions on the moduli space with sections
  have hpr : ∀ {s}, s ∈ Q.smoothSections k → ∀ (F : irreducibleModuli g n d → ℝ)
      (ψ : (Fin m → ℂ) → ℂ) (p : IrrTotal Q), (∀ (p : IrrTotal Q) (a : ℂ), a ≠ 0 →
        ψ (a • Z y p.1) = F (Q.projIrr p)) →
      coneFunction (fun p : IrrTotal Q => Z y p.1) k (fun p => (F (Q.projIrr p) : ℂ) * s p)
        =ᶠ[𝓝 (Z y p.1)] fun w => ψ w * coneFunction (fun p : IrrTotal Q => Z y p.1) k s w :=
    fun {s} hs F ψ p hψ => by
    have hh := hF.isHomogeneousAlong hy hs
    refine hF.coneFunction_eventuallyEq hy hm (fun p p' a h => ?_) (.of_forall fun p' a ha => ?_)
    · have h1 := hF.isHomogeneousAlong_proj hy (fun m => (F m : ℂ)) p p' a h
      beta_reduce at h1 ⊢
      rw [hh p p' a h, h1]
      ring
    · rw [hψ p' a ha, hh.coneFunction_apply ha]
      ring
  refine ⟨fun s hs a b e ha hb he p ha0 hb0 he0 => ?_, fun s hs f hf p X hf0 hX => ?_⟩
  · have h1 := hpr hs (fun m => a m * b m * e m) (fun w => c a w * (c b w * c e w)) p
      fun p' r hr => by
        rw [hc a _ r hr, hc b _ r hr, hc e _ r hr]
        push_cast
        ring
    have hφ := hF.contDiffAt_coneFunction hy hm hs p
    have ha' : ContDiffAt ℝ ∞ (c a) (Z y p.1) := hF.contDiffAt_coneFunction_projIrr hy hm ha p
    have hb' : ContDiffAt ℝ ∞ (c b) (Z y p.1) := hF.contDiffAt_coneFunction_projIrr hy hm hb p
    have he' : ContDiffAt ℝ ∞ (c e) (Z y p.1) := hF.contDiffAt_coneFunction_projIrr hy hm he p
    simp only [mul_assoc] at h1 ⊢
    rw [frameOperator, polynomialOperator_congr h1, h1.fderiv_eq, polynomialOperator_mul_mul_mul
      ha' hb' he' hφ (hc0 a p ha0) (hc0 b p hb0) (hc0 e p he0), fderiv_fun_mul
      (ha'.differentiableAt (by simp)) ((hb'.mul (he'.mul hφ)).differentiableAt (by simp)),
      hc0 a p ha0, hc0 b p hb0]
    simp
  · have h1 := hpr hs (fun m => f m ^ 2) (fun w => c f w * c f w) p fun p' r hr => by
      rw [hc f _ r hr]
      push_cast
      ring
    have hφ := hF.contDiffAt_coneFunction hy hm hs p
    have hf' : ContDiffAt ℝ ∞ (c f) (Z y p.1) := hF.contDiffAt_coneFunction_projIrr hy hm hf p
    have hφs := (hF.isHomogeneousAlong hy hs).coneFunction_apply one_ne_zero p
    rw [one_smul, one_pow, one_mul] at hφs
    simp only [mul_assoc] at h1
    beta_reduce
    rw [frameOperator, polynomialOperator_congr h1, h1.fderiv_eq, polynomialOperator_sq_mul hf' hφ
      (hc0 f p hf0), fderiv_fun_mul (hf'.differentiableAt (by simp))
      ((hf'.mul hφ).differentiableAt (by simp)), hc0 f p hf0, hφs,
      hF.sum_tensor y hy i p X _ (hF.isFrameCovector_dHol hy hm hf hX), hitchinSymbolValue,
      zero_mul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, zero_mul, zero_mul]
    ring

end IsHitchinFrame

end FurtherTheory.Faithful

end
