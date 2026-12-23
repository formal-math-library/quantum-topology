/-
The maps between the homogeneous coordinates of two complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerVolume
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeVolume

/-!
# The maps between the homogeneous coordinates of two complex structures

The homogeneous coordinates for two complex structures of the surface identify the line bundle
without its zeros with two cones in `ℂ ^ m`.  The map between the cones preserves the symplectic
form of the line bundle, so its determinant is the quotient of the densities of the coordinates.

## Main definition and results

* `FurtherNotions.HitchinOperator.coneMap`: the map between the cones.
* `FurtherNotions.HitchinOperator.im_fderiv_coneMap`: it preserves the symplectic form.
* `FurtherNotions.HitchinOperator.abs_det_fderiv_coneMap`: its determinant.
-/

open FurtherTheory.Faithful Filter Matrix QuantumRep.SUn Disproofs
open scoped ComplexOrder ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The map between the homogeneous coordinates of the complex structures `y₀` and `y`, on the cones
over the moduli space, as a function of `y` and the coordinates for `y₀`. -/
def coneMap (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ) (y₀ : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ)) : Fin m → ℂ := fun a =>
  coneFunction (fun p : IrrTotal Q => Z y₀ p.1) (1 : ℕ+) (fun p => Z x.1 p.1 a) x.2

variable (hF : IsHitchinFrame Q C V Z q) {y₀ y : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ V)
  (hy : y ∈ V) {c : ℂ} (hc : c ≠ 0)
include hF hy₀ hy hc

/-- The map at the coordinates of a point. -/
theorem coneMap_smul_frame (p : IrrTotal Q) :
    coneMap Z y₀ (y, c • Z y₀ p.1) = c • Z y p.1 := funext fun a => by
  have h := (hF.isHomogeneousAlong hy₀ (hF.mem_verlindeFibre y hy a).1).coneFunction_apply hc p
  rwa [PNat.one_coe, pow_one] at h

/-- The map is homogeneous. -/
theorem coneMap_smul (z : Fin m → ℂ) :
    coneMap Z y₀ (y, c • z) = c • coneMap Z y₀ (y, z) := funext fun a => by
  have h := (hF.isHomogeneousAlong hy₀ (hF.mem_verlindeFibre y hy a).1).coneFunction_smul_apply hc z
  rwa [PNat.one_coe, pow_one] at h

/-- The map is smooth in the complex structure and the point together. -/
theorem contDiffAt_coneMap (hm : moduliDim g n + 2 = 2 * m) (p : IrrTotal Q) :
    ContDiffAt ℝ ∞ (coneMap Z y₀) (y, c • Z y₀ p.1) := by
  have h1 : ContDiffAt ℝ ∞ (coneMap Z y₀) (y, c⁻¹ • c • Z y₀ p.1) := by
    rw [inv_smul_smul₀ hc]
    exact contDiffAt_pi.2 fun a => contDiffAt_coneFunction (T := EuclideanSpace ℝ (Fin N))
      (Z := fun _ (p : IrrTotal Q) => Z y₀ p.1) (S := fun y p => Z y p.1 a)
      (ContMDiffAt.comp (g := fun p : IrrTotal Q => Z y₀ p.1) (f := Prod.snd) (y, p)
        (hF.contMDiff_frame hy₀ p) contMDiffAt_snd) (hF.eq_zero_of_smul_add hy₀ p) (by omega)
      (contMDiffAt_pi_space.1 (hF.contMDiffAt_frame hy p) a)
      (eventually_of_mem (hF.isOpen.mem_nhds hy) fun t ht =>
        hF.isHomogeneousAlong hy₀ (hF.mem_verlindeFibre t ht a).1)
  refine ((ContDiffAt.comp (f := fun x => (x.1, c⁻¹ • x.2)) (y, c • Z y₀ p.1) h1
    (by fun_prop)).const_smul c).congr_of_eventuallyEq ?_
  filter_upwards [(hF.isOpen.preimage continuous_fst).mem_nhds hy] with x hx
  exact (smul_inv_smul₀ hc x.2 ▸ coneMap_smul hF hy₀ hx hc (c⁻¹ • x.2) :)

/-- The derivative of the map. -/
theorem fderiv_coneMap_apply (hm : moduliDim g n + 2 = 2 * m) (p : IrrTotal Q) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (c • Z y₀ p.1) (c • (t • Z y₀ p.1 +
      rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y₀ p.1) p v)) =
      c • (t • Z y p.1 +
        rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) := by
  have hd : HasFDerivAt (fun z => coneMap Z y₀ (y, z))
      (fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (c • Z y₀ p.1)) (c • Z y₀ p.1) :=
    ((ContDiffAt.comp (f := fun z => (y, z)) (c • Z y₀ p.1) (contDiffAt_coneMap hF hy₀ hy hc hm p)
      (by fun_prop)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (c • Z y₀ p.1)
  have h1 : D (c • Z y₀ p.1) = c • Z y p.1 := by
    have h2 : ∀ z : Fin m → ℂ, HasDerivAt (fun s : ℝ => s • z) z 1 := fun z => by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have h3 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by rwa [one_smul]) (h2 (c • Z y₀ p.1))
    refine h3.unique ((h2 (c • Z y p.1)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℝ))] with s hs
    have h4 := coneMap_smul_frame hF hy₀ hy (mul_ne_zero (Complex.ofReal_ne_zero.2 hs) hc) p
    rwa [mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul] at h4
  have h2 : D (c • rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y₀ p.1) p v) = c • rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v := by
    have h2 : ∀ y ∈ V, HasMFDerivAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => c • Z y p.1) p ((c • ContinuousLinearMap.id ℝ (Fin m → ℂ)).comp
          (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p)) :=
      fun y hy => (c • ContinuousLinearMap.id ℝ (Fin m → ℂ)).hasMFDerivAt.comp p
        ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h3 := hd.hasMFDerivAt.comp p (h2 y₀ hy₀)
    have h4 : (fun z => coneMap Z y₀ (y, z)) ∘ (fun p : IrrTotal Q => c • Z y₀ p.1) =
      fun p => c • Z y p.1 := funext fun p => coneMap_smul_frame hF hy₀ hy hc p
    rw [h4] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] Fin m → ℂ => L v)
      (h3.mfderiv.symm.trans (h2 y hy).mfderiv)
  rw [smul_add, smul_comm c t, map_add, map_smul, h1, h2, smul_add, smul_comm c t]

/-- **The map preserves the symplectic form** of the line bundle. -/
theorem im_fderiv_coneMap (hm : moduliDim g n + 2 = 2 * m) (p : IrrTotal Q) (u v : Fin m → ℂ) :
    (fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (c • Z y₀ p.1) u ⬝ᵥ levi (coneNorm Z y) (Z y p.1) *ᵥ
      star (fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (c • Z y₀ p.1) v)).im =
        (u ⬝ᵥ levi (coneNorm Z y₀) (Z y₀ p.1) *ᵥ star v).im := by
  have h1 : ∀ u, ∃ (t : ℝ) (w : EuclideanSpace ℝ (Fin (moduliDim g n + 1))), u = c • (t • Z y₀ p.1 +
      rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y₀ p.1) p w) :=
    fun u => by
      obtain ⟨t, w, h⟩ := hF.exists_eq_smul_add hy₀ hm p (c⁻¹ • u)
      exact ⟨t, w, ((inv_smul_eq_iff₀ hc).1 h)⟩
  obtain ⟨t, u, rfl⟩ := h1 u
  obtain ⟨s, v, rfl⟩ := h1 v
  rw [fderiv_coneMap_apply hF hy₀ hy hc hm, fderiv_coneMap_apply hF hy₀ hy hc hm]
  have h2 : ∀ (L : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ),
      ((c • u) ⬝ᵥ L *ᵥ star (c • v)).im = ‖c‖ ^ 2 * (u ⬝ᵥ L *ᵥ star v).im := fun L u v => by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul, Complex.im_ofReal_mul]
  rw [h2, h2, im_dotProduct_levi_coneNorm hF hy hm, im_dotProduct_levi_coneNorm hF hy₀ hm]

omit hc in
/-- **The determinant of the map** is the quotient of the densities of the coordinates. -/
theorem abs_det_fderiv_coneMap (hm : moduliDim g n + 2 = 2 * m) (p : IrrTotal Q) :
    |(fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (Z y₀ p.1)).det| =
      Real.exp (coneDensity Z y (Q.projIrr p) - coneDensity Z y₀ (Q.projIrr p)) := by
  have h1 : ‖(levi (coneNorm Z y₀) (Z y₀ p.1)).det‖ =
      |(fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (Z y₀ p.1)).det| *
        ‖(levi (coneNorm Z y) (Z y p.1)).det‖ := by
    rw [← det_transpose, ← det_transpose (levi (coneNorm Z y) _)]
    refine norm_det_eq_abs_det_mul _ fun u v => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    exact (one_smul ℂ (Z y₀ p.1) ▸ im_fderiv_coneMap hF hy₀ hy one_ne_zero hm p u v).symm
  have h2 : ∀ y ∈ V, Real.exp (coneDensity Z y (Q.projIrr p)) =
      ‖(levi (coneNorm Z y) (Z y p.1)).det‖⁻¹ := fun y hy => by
    have h3 := det_levi_coneNorm_pos hF hy hm p
    rw [coneDensity_projIrr hF hy hm, Complex.re_eq_norm.2 h3.le, Real.exp_neg,
      Real.exp_log (norm_pos_iff.2 h3.ne')]
  rw [Real.exp_sub, h2 y hy, h2 y₀ hy₀, h1, div_inv_eq_mul, mul_comm, mul_inv_cancel_right₀
    (norm_ne_zero_iff.2 (det_levi_coneNorm_pos hF hy hm p).ne')]

end FurtherNotions.HitchinOperator

end
