/-
Parallel copies of the core of the solid torus as families of bands.
-/
import Canon.Homfly.FramedSkein
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The core of the solid torus

* `Skein.SolidTorus.injective_mfderiv_pair`: when a map into `S¹ × ℂ` given by an angle and a
  point of the plane is an immersion.
* `Skein.SolidTorus.coreBands`: parallel copies of the core, run in one direction.
* `Skein.SolidTorus.isBandFamily_coreBands`: they are a family of bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.SolidTorus

/-- A pair of smooth maps to the circle and the plane is a map to the solid torus whose
differential is injective where that of the map to `ℂ × ℂ` is. -/
theorem injective_mfderiv_pair {A : ℝ × ℝ → ℝ} {B : ℝ × ℝ → ℂ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (x : ℝ × ℝ)
    (h : ∀ v, fderiv ℝ A x v = 0 → fderiv ℝ B x v = 0 → v = 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun p => (Circle.exp (A p), B p)) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => h v ?_ ?_
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun p => (Circle.exp (A p), B p)) x :=
      ((contMDiff_circleExp.comp hA.contMDiff).prodMk hB.contMDiff).mdifferentiableAt (by simp)
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have hc : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (fun q : Circle × ℂ => (q.1 : ℂ))
        (Circle.exp (A x), B x) :=
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := (∞ : ℕ∞ω))).comp contMDiff_fst).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ (fun p => (Circle.exp (A p) : ℂ)) x v = 0 := by
      rw [← mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        ((fun q : Circle × ℂ => (q.1 : ℂ)) ∘ fun p => (Circle.exp (A p), B p)) x v = 0
      rw [mfderiv_comp x hc hd, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hda : HasFDerivAt (fun p => (Circle.exp (A p) : ℂ))
        (((Circle.exp (A x) : ℂ) * Complex.I) • Complex.ofRealCLM.comp (fderiv ℝ A x)) x := by
      have hA' := Complex.ofRealCLM.hasFDerivAt.comp x
        ((hA.differentiable (by simp)) x).hasFDerivAt
      have := (hA'.mul_const Complex.I).cexp
      simpa [Circle.coe_exp, Function.comp_def, smul_smul] using this
    rw [hda.fderiv] at h1
    have h1' : ((Circle.exp (A x) : ℂ) * Complex.I) * ((fderiv ℝ A x v : ℝ) : ℂ) = 0 := h1
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1').resolve_left
      (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero))
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun p => (Circle.exp (A p), B p)) x :=
      ((contMDiff_circleExp.comp hA.contMDiff).prodMk hB.contMDiff).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (Prod.snd ∘ fun p => (Circle.exp (A p), B p)) x v = 0
    rw [mfderiv_comp x mdifferentiableAt_snd hd, ContinuousLinearMap.comp_apply, hv, map_zero]

/-- Parallel copies of the core, all run in the direction `e`. -/
def coreBands (e : ℝ) (k : ℕ) : Fin k → ℝ × ℝ → Circle × ℂ :=
  fun i p => (Circle.exp (e * (2 * Real.pi * p.1)), ((3 * (i : ℝ) + p.2 / 2 : ℝ) : ℂ))

/-- Parallel copies of the core are a family of bands. -/
theorem isBandFamily_coreBands {e : ℝ} (he : |e| = 1) (k : ℕ) :
    IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) (coreBands e k) := by
  have he' : e = 1 ∨ e = -1 := (abs_eq zero_le_one).1 he
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => e * (2 * Real.pi * p.1) := by fun_prop
  have hB : ∀ i : Fin k, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((3 * (i : ℝ) + p.2 / 2 : ℝ) : ℂ) :=
    fun i => Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_snd.div_const 2))
  refine ⟨fun i => (contMDiff_circleExp.comp hA.contMDiff).prodMk (hB i).contMDiff,
    fun i s t => ?_, fun i s t _ => injective_mfderiv_pair hA (hB i) (s, t) fun v h1 h2 => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · refine Prod.ext ?_ rfl
    refine Circle.exp_eq_exp.2 ?_
    rcases he' with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  · have d1 : HasFDerivAt (fun p : ℝ × ℝ => e * (2 * Real.pi * p.1))
        (e • (2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (2 * Real.pi)).const_mul e
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => ((3 * (i : ℝ) + p.2 / 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := by
      refine Complex.ofRealCLM.hasFDerivAt.comp _ ?_
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).const_mul (1 / 2 : ℝ)).const_add
        (3 * (i : ℝ))
      have e : (fun p : ℝ × ℝ => 3 * (i : ℝ) + p.2 / 2) =
          fun p => 3 * (i : ℝ) + 1 / 2 * p.2 := funext fun p => by ring
      exact e ▸ this
    rw [d1.fderiv] at h1
    rw [d2.fderiv] at h2
    rcases he' with rfl | rfl <;> simp [Real.pi_ne_zero] at h1 h2 <;> exact Prod.ext h1 h2
  · have h2 : 3 * (i : ℝ) + t / 2 = 3 * (j : ℝ) + t' / 2 := Complex.ofReal_injective
      (congrArg Prod.snd h)
    have h1 := abs_le.1 ht
    have h1' := abs_le.1 ht'
    have hij : i = j := by
      refine Fin.ext ?_
      have a1 : (i : ℝ) < (j : ℝ) + 1 := by linarith
      have a2 : (j : ℝ) < (i : ℝ) + 1 := by linarith
      have b1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast a1
      have b2 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast a2
      omega
    subst hij
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    refine ⟨rfl, by linarith, ?_⟩
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rcases he' with rfl | rfl
    · exact ⟨-m, by push_cast; nlinarith⟩
    · exact ⟨m, by nlinarith⟩

end Skein.SolidTorus
