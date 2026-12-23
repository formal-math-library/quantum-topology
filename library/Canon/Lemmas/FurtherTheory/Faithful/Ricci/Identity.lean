/-
The local identity behind the Ricci class of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Calculus

/-!
# The pointwise curvature identity

A family of flat bundles on a surface, its holomorphic one-forms `Θ`, the dual classes `ε` and the
constant term `n` of the kernel that inverts `∂̄` are functions of the parameter and the point.  The
derivative along a parameter of the density `tr (n β) + tr (ε D)`, for the variation `β` of the
complex structure of the bundle and the derivative `D` of `Θ` along it, is the sum of a curvature
term, the derivative of the connection of the bundle of holomorphic forms, and an exact term.

## Main result

* `FurtherTheory.Faithful.cderiv_density`
-/

open Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The covariant derivative of the family `Θ` along the antiholomorphic direction `η`. -/
def covForms (η : X × X) (Θ : X → V →L[ℂ] W) (A' : X → V →L[ℂ] V) (y : X) : V →L[ℂ] W :=
  cderiv η Θ y + Θ y ∘L A' y

/-- The curvature of the connection with components `A` along `ξ` and `A'` along `η`. -/
def curvature (ξ η : X × X) (A A' : X → V →L[ℂ] V) (y : X) : V →L[ℂ] V :=
  cderiv ξ A' y - cderiv η A y - A y ∘L A' y + A' y ∘L A y

/-- **The pointwise identity.** -/
theorem cderiv_density {ξ η ζ : X × X} {x : X} {A A' n α : X → V →L[ℂ] V} {Θ : X → V →L[ℂ] W}
    {ε σ : X → W →L[ℂ] V} {G : X → W →L[ℂ] W} {c : ℂ}
    (hA : ContDiffAt ℝ ∞ A x) (hA' : ContDiffAt ℝ ∞ A' x) (hn : ContDiffAt ℝ ∞ n x)
    (hΘ : ContDiffAt ℝ ∞ Θ x) (hε : ContDiffAt ℝ ∞ ε x) (hσ : ContDiffAt ℝ ∞ σ x)
    (hG : ContDiffAt ℝ ∞ G x)
    (h1 : ∀ᶠ y in 𝓝 x, cderiv ζ A y = 0) (h2 : ∀ᶠ y in 𝓝 x, cderiv ζ Θ y = 0)
    (h3 : ∀ᶠ y in 𝓝 x, cderiv ξ Θ y = G y ∘L Θ y - Θ y ∘L A y)
    (h4 : cderiv ζ n x = -(ε x ∘L Θ x))
    (h5 : cderiv ξ n x = σ x ∘L Θ x + c • α x + A x ∘L n x - n x ∘L A x)
    (h6 : cderiv ξ ε x = A x ∘L ε x - cderiv ζ σ x - ε x ∘L G x) :
    cderiv ξ (fun y => traceCLM V (n y ∘L (-cderiv ζ A' y)) +
        traceCLM V (ε y ∘L covForms η Θ A' y)) x =
      c * traceCLM V (α x ∘L (-cderiv ζ A' x)) + traceCLM V (ε x ∘L cderiv η G x ∘L Θ x) -
        cderiv ζ (fun y => traceCLM V (σ y ∘L covForms η Θ A' y) +
          traceCLM V (n y ∘L curvature ξ η A A' y)) x := by
  have hcΘ := contDiffAt_cderiv (ξ := η) hΘ
  have hΘA' := contDiffAt_clm_comp hΘ hA'
  have hD : ContDiffAt ℝ ∞ (covForms η Θ A') x := hcΘ.add hΘA'
  have hF : ContDiffAt ℝ ∞ (curvature ξ η A A') x :=
    (((contDiffAt_cderiv hA').sub (contDiffAt_cderiv hA)).sub (contDiffAt_clm_comp hA hA')).add
      (contDiffAt_clm_comp hA' hA)
  have hB : ContDiffAt ℝ ∞ (fun y => -cderiv ζ A' y) x := (contDiffAt_cderiv hA').neg
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the derivatives of the factors
  have eB : cderiv ξ (fun y => -cderiv ζ A' y) x = -cderiv ζ (cderiv ξ A') x := by
    rw [cderiv_neg, cderiv_comm hA']
  have eΘ : cderiv ξ (cderiv η Θ) x = cderiv η G x ∘L Θ x + G x ∘L cderiv η Θ x -
      (cderiv η Θ x ∘L A x + Θ x ∘L cderiv η A x) := by
    rw [cderiv_comm hΘ, cderiv_congr h3, cderiv_sub
      ((contDiffAt_clm_comp hG hΘ).differentiableAt t)
      ((contDiffAt_clm_comp hΘ hA).differentiableAt t),
      cderiv_comp (hG.differentiableAt t) (hΘ.differentiableAt t),
      cderiv_comp (hΘ.differentiableAt t) (hA.differentiableAt t)]
  have eD : cderiv ξ (covForms η Θ A') x = cderiv ξ (cderiv η Θ) x +
      (cderiv ξ Θ x ∘L A' x + Θ x ∘L cderiv ξ A' x) := by
    unfold covForms
    rw [cderiv_add (hcΘ.differentiableAt t) (hΘA'.differentiableAt t),
      cderiv_comp (hΘ.differentiableAt t) (hA'.differentiableAt t)]
  have zA : cderiv ζ (cderiv η A) x = 0 := by
    rw [cderiv_comm hA, cderiv_congr h1, cderiv_const]
  have zΘ : cderiv ζ (cderiv η Θ) x = 0 := by
    rw [cderiv_comm hΘ, cderiv_congr h2, cderiv_const]
  have zD : cderiv ζ (covForms η Θ A') x = Θ x ∘L cderiv ζ A' x := by
    unfold covForms
    rw [cderiv_add (hcΘ.differentiableAt t) (hΘA'.differentiableAt t),
      cderiv_comp (hΘ.differentiableAt t) (hA'.differentiableAt t), zΘ, h2.self_of_nhds]
    simp
  have zF : cderiv ζ (curvature ξ η A A') x = cderiv ζ (cderiv ξ A') x -
      A x ∘L cderiv ζ A' x + cderiv ζ A' x ∘L A x := by
    unfold curvature
    rw [cderiv_add _ ((contDiffAt_clm_comp hA' hA).differentiableAt t), cderiv_sub _
      ((contDiffAt_clm_comp hA hA').differentiableAt t), cderiv_sub
      ((contDiffAt_cderiv hA').differentiableAt t) ((contDiffAt_cderiv hA).differentiableAt t),
      cderiv_comp (hA'.differentiableAt t) (hA.differentiableAt t),
      cderiv_comp (hA.differentiableAt t) (hA'.differentiableAt t), zA, h1.self_of_nhds]
    · simp
    · exact ((contDiffAt_cderiv hA').sub (contDiffAt_cderiv hA)).differentiableAt t
    · exact (((contDiffAt_cderiv hA').sub (contDiffAt_cderiv hA)).sub
        (contDiffAt_clm_comp hA hA')).differentiableAt t
  have tr : ∀ {f : X → V →L[ℂ] V} {χ : X × X}, ContDiffAt ℝ ∞ f x →
      cderiv χ (fun y => traceCLM V (f y)) x = traceCLM V (cderiv χ f x) := fun hf =>
    cderiv_clm _ (hf.differentiableAt t)
  have dif : ∀ {f : X → V →L[ℂ] V}, ContDiffAt ℝ ∞ f x →
      DifferentiableAt ℝ (fun y => traceCLM V (f y)) x := fun hf =>
    ((traceCLM V).restrictScalars ℝ).differentiableAt.comp x (hf.differentiableAt t)
  rw [cderiv_add (dif (contDiffAt_clm_comp hn hB)) (dif (contDiffAt_clm_comp hε hD)),
    cderiv_add (dif (contDiffAt_clm_comp hσ hD)) (dif (contDiffAt_clm_comp hn hF)),
    tr (contDiffAt_clm_comp hn hB), tr (contDiffAt_clm_comp hε hD),
    tr (contDiffAt_clm_comp hσ hD), tr (contDiffAt_clm_comp hn hF),
    cderiv_comp (hn.differentiableAt t) (hB.differentiableAt t),
    cderiv_comp (hε.differentiableAt t) (hD.differentiableAt t),
    cderiv_comp (hσ.differentiableAt t) (hD.differentiableAt t),
    cderiv_comp (hn.differentiableAt t) (hF.differentiableAt t),
    eB, eD, eΘ, zD, zF, h4, h5, h6, h3.self_of_nhds]
  unfold covForms curvature
  have c1 := traceCLM_comp_comm (A x) (n x ∘L cderiv ζ A' x)
  have c2 := traceCLM_comp_comm (A x) (ε x ∘L cderiv η Θ x)
  have c3 := traceCLM_comp_comm (A x) (ε x ∘L Θ x ∘L A' x)
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp, map_add, map_sub, map_neg,
    map_smul, smul_eq_mul, ContinuousLinearMap.comp_assoc] at c1 c2 c3 ⊢
  linear_combination -c1 + c2 + c3

end FurtherTheory.Faithful
