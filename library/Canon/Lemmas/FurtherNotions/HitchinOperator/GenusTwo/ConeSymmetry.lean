/-
The density of homogeneous coordinates as a function of two variables.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeDensity

/-!
# The density is smooth in both variables

The density that homogeneous coordinates give on the moduli space is smooth in the point of
Teichmüller space and that of the moduli space together.

## Main result

* `FurtherNotions.HitchinOperator.contMDiffAt_coneDensity`
-/

open FurtherTheory.Faithful QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

section Family

variable {T E F : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {t : T}

/-- The derivatives of a smooth family of functions are smooth in the parameter and the point. -/
theorem contDiffAt_wirtinger_prod {f : T → E → F} {z : E}
    (hf : ContDiffAt ℝ ∞ (fun x : T × E => f x.1 x.2) (t, z)) (c : ℂ) (e : E) :
    ContDiffAt ℝ ∞ (fun x : T × E => wirtinger c e (f x.1) x.2) (t, z) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : T × E => fderiv ℝ (f x.1) x.2) (t, z) :=
    ContDiffAt.fderiv (f := fun x : T × E => f x.1) (g := Prod.snd) (n := ∞)
      (ContDiffAt.comp (g := fun x : T × E => f x.1 x.2) (f := fun x => (x.1.1, x.2))
        ((t, z), z) hf (by fun_prop)) contDiffAt_snd (by simp)
  have h2 := fun v : E => h1.clm_apply (contDiffAt_const (c := v))
  exact ((h2 e).add ((h2 _).const_smul c)).const_smul (2 : ℂ)⁻¹

/-- The Levi form of a smooth family of functions is smooth in the parameter and the point. -/
theorem contDiffAt_levi_prod {m : ℕ} {f : T → (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hf : ContDiffAt ℝ ∞ (fun x : T × (Fin m → ℂ) => f x.1 x.2) (t, z)) (a b : Fin m) :
    ContDiffAt ℝ ∞ (fun x : T × (Fin m → ℂ) => levi (f x.1) x.2 a b) (t, z) :=
  contDiffAt_wirtinger_prod (f := fun t => dHol (Pi.single a 1) fun w => (f t w : ℂ))
    (contDiffAt_wirtinger_prod (f := fun t w => (f t w : ℂ))
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (t, z) hf) _ _) _ _

end Family

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The norm is smooth in the point of Teichmüller space and that of the cone. -/
theorem contDiffAt_coneNorm_prod (p : IrrTotal Q) : ContDiffAt ℝ ∞
    (fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) => coneNorm Z x.1 x.2) (y, Z y p.1) := by
  obtain ⟨ρ, σ, hρ, -, hρ1, -, hx⟩ := exists_polar (T := EuclideanSpace ℝ (Fin N))
    (Z := fun t (p : IrrTotal Q) => Z t p.1) (hF.contMDiffAt_frame hy p)
    (hF.eq_zero_of_smul_add hy p) (by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Fin m → ℂ), Complex.finrank_real_complex,
        Module.finrank_fin_fun]
      omega)
  refine (hρ.pow 2).congr_of_eventuallyEq ?_
  filter_upwards [hx, hρ.continuousAt.eventually_ne (by rw [hρ1]; exact one_ne_zero),
    continuousAt_fst.eventually (hF.isOpen.mem_nhds hy)] with x hx h0 hV
  have h1 := coneNorm_smul_frame hF hV hm (σ x) (Complex.ofReal_ne_zero.2 h0)
  rwa [Complex.coe_smul, ← hx, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1

/-- **The density is smooth in both variables**, the point of Teichmüller space and that of the
moduli space. -/
theorem contMDiffAt_coneDensity (x : irreducibleModuli g n d) : letI := Q.charted
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => coneDensity Z q.1 q.2)
      (y, x) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨σ, hσp, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  have hσp : σ (Q.projIrr p) = p := hσp
  have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) =>
      -Real.log (levi (coneNorm Z x.1) x.2).det.re) (y, Z y p.1) :=
    ((Complex.reCLM.contDiff.contDiffAt.comp (y, Z y p.1) (contDiffAt_det fun a b =>
      contDiffAt_levi_prod (contDiffAt_coneNorm_prod hF hy hm p) a b)).log
        (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm p)).1.ne').neg
  have h2 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × (Fin m → ℂ)) ∞
      (fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => (q.1, Z q.1 (σ q.2).1))
      (y, Q.projIrr p) := by
    have h3 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) ∞
        (fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => (q.1, σ q.2))
        (y, Q.projIrr p) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (y, Q.projIrr p) hσ.self_of_nhds contMDiffAt_snd)
    exact contMDiffAt_fst.prodMk_space (ContMDiffAt.comp
      (g := fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => Z x.1 x.2.1) (y, Q.projIrr p)
      (by rw [hσp]; exact hF.contMDiffAt_frame hy p) h3)
  refine (ContMDiffAt.comp (y, Q.projIrr p) (by rw [hσp]; exact h1.contMDiffAt)
    h2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (hF.isOpen.mem_nhds hy),
    continuousAt_snd.eventually hσπ] with q hq hq'
  have hq' : Q.projIrr (σ q.2) = q.2 := hq'
  conv_lhs => rw [← hq']
  exact coneDensity_projIrr hF hq hm (σ q.2)

end FurtherNotions.HitchinOperator

end
