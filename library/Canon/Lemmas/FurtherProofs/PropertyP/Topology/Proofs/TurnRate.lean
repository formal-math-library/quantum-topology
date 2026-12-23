/-
Turn rates of products, exponentials and composites with the maps that turn near one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CutMap

/-!
# Rules for turn rates

The rate at which a map to the circle turns along a field is the imaginary part of its logarithmic
derivative.  So the rates of the factors of a product add.

## Main results

* `FurtherProofs.PropertyP.turnRate_eq_im`
* `FurtherProofs.PropertyP.turnRate_mul`, `FurtherProofs.PropertyP.turnRate_exp`
* `FurtherProofs.PropertyP.turnRate_cutMap`
-/

noncomputable section

open Set Filter Function Topology Complex Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {X : N → EuclideanSpace ℝ (Fin 3)} {E F : N → ℂ} {x : N}

/-- The rate of a complex function along a field. -/
def complexRate (X : N → EuclideanSpace ℝ (Fin 3)) (E : N → ℂ) (x : N) : ℂ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x (X x)

/-- The rate of a composite with a smooth function. -/
theorem complexRate_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}
    {u : N → V} (hf : DifferentiableAt ℝ f (u x)) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) u x) :
    complexRate X (fun y => f (u y)) x =
      fderiv ℝ f (u x) (mfderiv (𝓡 3) 𝓘(ℝ, V) u x (X x)) := by
  rw [complexRate, show (fun y => f (u y)) = f ∘ u from rfl,
    mfderiv_comp x hf.mdifferentiableAt hu, mfderiv_eq_fderiv]
  rfl

/-- The real and imaginary parts of the rate. -/
theorem rateAlong_re_im (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) :
    rateAlong X (fun y => (E y).re) x = (complexRate X E x).re ∧
      rateAlong X (fun y => (E y).im) x = (complexRate X E x).im :=
  ⟨DFunLike.congr_fun (reCLM.hasMFDerivAt.comp x hE.hasMFDerivAt).mfderiv (X x),
    DFunLike.congr_fun (imCLM.hasMFDerivAt.comp x hE.hasMFDerivAt).mfderiv (X x)⟩

/-- The turn rate is the imaginary part of the logarithmic derivative. -/
theorem turnRate_eq_im (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) :
    turnRate X E x = (conj (E x) * complexRate X E x).im := by
  obtain ⟨h1, h2⟩ := rateAlong_re_im (X := X) hE
  rw [turnRate, h1, h2, mul_im, conj_re, conj_im]
  ring

/-- A map to the circle moves along the circle. -/
theorem complexRate_eq (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) (h1 : ∀ᶠ y in 𝓝 x, ‖E y‖ = 1) :
    complexRate X E x = turnRate X E x * I * E x := by
  have h2 : rateAlong X (fun y => (E y).re * (E y).re + (E y).im * (E y).im) x = 0 := by
    have h3 : (fun y => (E y).re * (E y).re + (E y).im * (E y).im) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [h1] with y hy
      rw [← normSq_apply, normSq_eq_norm_sq, hy, one_pow]
    rw [rateAlong, h3.mfderiv_eq, mfderiv_const]
    rfl
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).re) x :=
    MDifferentiableAt.comp x reCLM.differentiableAt.mdifferentiableAt hE
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).im) x :=
    MDifferentiableAt.comp x imCLM.differentiableAt.mdifferentiableAt hE
  have h3 := rateAlong_add X (u := fun y => (E y).re * (E y).re) (v := fun y => (E y).im * (E y).im)
    (hre.mul hre) (him.mul him)
  rw [h2, rateAlong_mul X hre hre, rateAlong_mul X him him, (rateAlong_re_im hE).1,
    (rateAlong_re_im hE).2] at h3
  have h4 := h1.self_of_nhds
  have h5 : (E x).re * (E x).re + (E x).im * (E x).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, h4, one_pow]
  rw [turnRate_eq_im hE]
  apply Complex.ext
  · simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination -(complexRate X E x).re * h5 - (E x).re / 2 * h3
  · simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination -(complexRate X E x).im * h5 - (E x).im / 2 * h3

/-- The negative of a map to the circle turns like the map. -/
theorem turnRate_neg (X : N → EuclideanSpace ℝ (Fin 3)) (F : N → ℂ) (x : N) :
    turnRate X (fun y => -F y) x = turnRate X F x := by
  have h1 : ∀ u : N → ℝ, rateAlong X (fun y => -u y) x = -rateAlong X u x := fun u => by
    rw [rateAlong, show (fun y => -u y) = -u from rfl, mfderiv_neg]
    rfl
  simp only [turnRate, neg_im, neg_re, h1]
  ring

/-- The turn rates of the factors of a product add. -/
theorem turnRate_mul (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x)
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F x) (hE1 : ‖E x‖ = 1) (hF1 : ‖F x‖ = 1) :
    turnRate X (fun y => E y * F y) x = turnRate X E x + turnRate X F x := by
  have h1 : complexRate X (fun y => E y * F y) x =
      E x * complexRate X F x + F x * complexRate X E x := by
    have h := (hE.hasMFDerivAt.mul hF.hasMFDerivAt).mfderiv
    rw [complexRate, show (fun y => E y * F y) = E * F from rfl, h]
    rfl
  have hE2 : E x * conj (E x) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hE1]; norm_num
  have hF2 : F x * conj (F x) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hF1]; norm_num
  rw [turnRate_eq_im (E := fun y => E y * F y) (hE.mul hF), turnRate_eq_im hE, turnRate_eq_im hF,
    ← add_im, h1, map_mul]
  congr 1
  linear_combination conj (F x) * complexRate X F x * hE2 + conj (E x) * complexRate X E x * hF2

/-- The turn rate of an exponential. -/
theorem turnRate_exp {u : N → ℝ} (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) :
    turnRate X (fun y => exp (u y * I)) x = rateAlong X u x := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (u x * I) * I) (u x) := by
    simpa using ((hasDerivAt_id (u x)).ofReal_comp.mul_const I).cexp
  have h2 : complexRate X (fun y => exp (u y * I)) x = rateAlong X u x * (exp (u x * I) * I) := by
    rw [complexRate_comp (f := fun t : ℝ => exp (t * I)) h1.differentiableAt hu,
      h1.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply _ _ _
  have h3 : exp (u x * I) * conj (exp (u x * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
  rw [turnRate_eq_im (E := fun y => exp (u y * I))
    (MDifferentiableAt.comp (g := fun t : ℝ => exp (t * I)) x h1.differentiableAt.mdifferentiableAt
      hu), h2, show conj (exp (u x * I)) * (rateAlong X u x * (exp (u x * I) * I)) =
    rateAlong X u x * I by linear_combination rateAlong X u x * I * h3]
  simp

/-- **The turn rate of `cutMap`.** -/
theorem turnRate_cutMap {p c : N → ℝ} (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) p x)
    (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c x) (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x)
    (hc0 : 0 < c x) (hE1 : ∀ᶠ y in 𝓝 x, ‖E y‖ = 1) :
    turnRate X (fun y => cutMap (p y) (c y) (E y)) x =
      (4 * c x * turnRate X E x - 4 * (E x).im * rateAlong X c x +
        2 * normSq (E x - 1) * rateAlong X p x) / normSq (cutRoot (p x) (c x) (E x)) := by
  have h1 := hE1.self_of_nhds
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) (p x, c x, E x) :=
    (contDiffAt_cutMap hc0 h1).differentiableAt (by simp)
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℂ) (fun y => (p y, c y, E y)) x :=
    hp.prodMk_space (hc.prodMk_space hE)
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ × ℂ,
      v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℂ) (fun y => (p y, c y, E y)) x (X x) := ⟨_, rfl⟩
  have h2 : v = (rateAlong X p x, rateAlong X c x, turnRate X E x * I * E x) := by
    rw [← complexRate_eq hE hE1, hv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).hasMFDerivAt.comp x
        hu.hasMFDerivAt).mfderiv (X x)).symm
    · exact (DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasMFDerivAt.comp x
        hu.hasMFDerivAt).mfderiv (X x)).symm
    · exact (DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasMFDerivAt.comp x
        hu.hasMFDerivAt).mfderiv (X x)).symm
  have h3 := complexRate_comp (X := X) (f := fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) hd hu
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => cutMap (p y) (c y) (E y)) x :=
    MDifferentiableAt.comp (g := fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2)
      (f := fun y => (p y, c y, E y)) x (DifferentiableAt.mdifferentiableAt hd) hu
  have h4 := turnRate_eq_im (X := X) hF
  have h5 := im_conj_mul_cutMap (p := p x) hc0 h1 (rateAlong X p x) (rateAlong X c x)
    (turnRate X E x)
  rw [h4, h3, ← hv, h2]
  exact h5

end FurtherProofs.PropertyP
