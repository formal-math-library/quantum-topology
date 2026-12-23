/-
Constant functions of connections as holonomy perturbations, and the variation of a multiple.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.PerturbationSpace

/-!
# Constant perturbations and multiples

* A constant function is a holonomy perturbation with a differentiable gradient over every open
  subset of the sphere.
* Where a function of connections has a variation, each multiple has the multiple of it.
-/

open scoped Quaternion ContDiff
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

variable {V U : Set ℍ[ℝ]}

/-- A constant function has a differentiable gradient, zero. -/
theorem hasDifferentiableGradient_const (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (G : Gram)
    (M : Form) (c : ℝ) : HasDifferentiableGradient V G M fun _ => c := by
  refine fun B _ => ⟨⟨0, fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl,
    fun b _ _ _ => ?_⟩, fun u _ a x _ => ?_⟩
  · rw [show (sphereIntegral fun x => ∑ a, inner ℝ ((0 : Form) a x) (b a x)) = 0 by
      simp [sphereIntegral]]
    exact hasDerivAt_const (0 : ℝ) c
  · simp only [variation_const hU hV c]
    exact differentiableAt_const _

/-- A constant function is a holonomy perturbation over an open subset of the sphere. -/
theorem isHolonomyPerturbation_const (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (G : Gram)
    (M : Form) (c : ℝ) : IsHolonomyPerturbation V G M fun _ => c :=
  ⟨fun _ _ => 1, fun _ => 1,
    isPerturbationSpace_const hU hV _ _ (K := 1) (fun _ => one_pos) (fun _ => by simp),
    Pi.single 0 c, summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp [Finset.notMem_singleton.1 hk],
    funext fun _ => by simp [tsum_eq_single 0 (f := fun k => (Pi.single 0 c : ℕ → ℝ) k)
      (fun k hk => by simp [hk])]⟩

/-- A multiple of a function with a variation has the multiple of it as its variation. -/
theorem variation_const_mul (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : Form → ℝ} {B : Form}
    (hf : ∃ ν, IsVariation V f B ν) (c : ℝ) :
    variation V (fun B => c * f B) B = c • variation V f B := by
  have h := Classical.choose_spec hf
  have hm : IsVariation V (fun B => c * f B) B (c • Classical.choose hf) := by
    refine ⟨fun a => ContDiffOn.const_smul c (h.1 a), fun a x => by simp [h.2.1 a x],
      fun a x hx => by simp [h.2.2.1 a x hx], fun b hb hre hK => ?_⟩
    refine ((h.2.2.2 b hb hre hK).const_mul c).congr_deriv ?_
    simp only [sphereIntegral, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [inner_smul_left, Finset.mul_sum]
  rw [variation, dif_pos ⟨_, hm⟩, variation, dif_pos hf]
  have h' := Classical.choose_spec (⟨_, hm⟩ : ∃ ν, IsVariation V (fun B => c * f B) B ν)
  exact form_eq_of_forall_sphere_integral_eq hU hV h'.1 hm.1 h'.2.1 hm.2.1 h'.2.2.1 hm.2.2.1
    fun b hb₁ hb₂ hb₃ => (h'.2.2.2 b hb₁ hb₂ hb₃).unique (hm.2.2.2 b hb₁ hb₂ hb₃)

end SingularInstanton

end
