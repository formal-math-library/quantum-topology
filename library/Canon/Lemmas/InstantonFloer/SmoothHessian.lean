/-
The extended Hessian of a smooth connection preserves smooth pairs.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators

/-!
# The extended Hessian on smooth pairs

On an open part of the three-sphere the derivatives of a smooth function along the left-invariant
frame are smooth.  So the extended Hessian of a smooth connection for a smooth metric carries smooth
pairs to smooth pairs.

## Main results

* `SingularInstanton.SmoothOn.frameDeriv`: derivatives along the frame.
* `SingularInstanton.smoothOn_extendedHessian`: the extended Hessian.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]} (hV : V ⊆ sphere 0 1) (ho : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V})
include hV ho

/-- **Derivatives along the frame are smooth.** -/
theorem SmoothOn.frameDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (a : Fin 3) : SmoothOn (frameDeriv a f) V := by
  have h1 {x : ℍ[ℝ]} (hx : ‖x‖⁻¹ • x ∈ V) : ContDiffAt ℝ ∞ (fun z => f (‖z‖⁻¹ • z)) x :=
    (hf x hx).contDiffAt (ho.mem_nhds hx)
  have h2 {x : ℍ[ℝ]} (hx : ‖x‖⁻¹ • x ∈ V) : ‖‖x‖⁻¹ • x‖⁻¹ • ‖x‖⁻¹ • x ∈ V := by
    rwa [mem_sphere_zero_iff_norm.1 (hV hx), inv_one, one_smul]
  intro x hx
  have hx0 : x ≠ 0 := fun h => by simpa [h] using hV hx
  have h3 := contDiffAt_inv_norm_smul hx0
  have h4 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => f (‖z‖⁻¹ • z)) (‖z‖⁻¹ • z)
      (‖z‖⁻¹ • z * imUnit a)) x :=
    (ContDiffAt.comp (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) x
      ((h1 (h2 hx)).fderiv_right (m := ∞) (by simp)) h3).clm_apply (h3.mul contDiffAt_const)
  refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ho.mem_nhds hx] with z hz
  rw [← frameDeriv_radial a f (mem_sphere_zero_iff_norm.1 (hV hz)), frameDeriv_eq_of_hasFDerivAt a
    ((h1 (h2 hz)).differentiableAt (by simp)).hasFDerivAt]

variable {G : Gram} (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
  {A : Form} (hA : ∀ a, SmoothOn (A a) V) {u : Pair} (h1 : SmoothOn u.1 V)
  (h2 : ∀ a, SmoothOn (u.2 a) V)
include hG hdet hA h1 h2

/-- **The extended Hessian of a smooth pair is smooth.** -/
theorem smoothOn_extendedHessian : SmoothOn (extendedHessian G A u).1 V ∧
    ∀ a, SmoothOn ((extendedHessian G A u).2 a) V := by
  obtain ⟨hd, hd', hi⟩ := smoothOn_sqrt_det hG hdet
  have hl {f g : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V) (hg : SmoothOn g V) :
      SmoothOn (fun x => ⁅f x, g x⁆) V := (hf.mul hg).sub (hg.mul hf)
  have hs (a : Fin 3) : SmoothOn (starOne G u.2 a) V :=
    hd.smul (ContDiffOn.sum fun d _ => (hi a d).smul (h2 d))
  have hc (a : Fin 3) : SmoothOn (covCurl A u.2 a) V :=
    (((((h2 (a + 2)).frameDeriv hV ho (a + 1)).sub ((h2 (a + 1)).frameDeriv hV ho (a + 2))).sub
      ((h2 a).const_smul (2 : ℝ))).add (hl (hA (a + 1)) (h2 (a + 2)))).sub
        (hl (hA (a + 2)) (h2 (a + 1)))
  exact ⟨hd'.smul (ContDiffOn.sum fun a _ => ((hs a).frameDeriv hV ho a).add (hl (hA a) (hs a))),
    fun a => (hd'.smul (ContDiffOn.sum fun d _ => (hG a d).smul (hc d))).sub
      ((h1.frameDeriv hV ho a).add (hl (hA a) h1))⟩

end SingularInstanton
