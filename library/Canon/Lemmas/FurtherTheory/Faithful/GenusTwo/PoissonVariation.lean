/-
The variation of a frame and of its covector along the marking.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RankOne
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondOrder
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Variations of a frame and of its covector

Let `Z` and `b` be smooth families of vector functions with `⟨b, Z⟩ = 1`, and let the one-form
`⟨b, dZ⟩` not depend on the parameter.  If the derivative of `Z` along the parameter is
`q(Z) b` up to a multiple of `Z`, it is a velocity whose variation is that of `b`.

## Main definitions and results

* `FurtherTheory.Faithful.SecondOrder.velocity`
* `FurtherTheory.Faithful.SecondOrder.IsVariation`
* `FurtherTheory.Faithful.SecondOrder.isVariation`
-/

open MvPolynomial Matrix
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.SecondOrder

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity `q(Z) b + μ Z`. -/
def velocity (q : Fin m → Fin m → MvPolynomial (Fin m) ℂ) (Z b : E → Fin m → ℂ) (μ : E → ℂ)
    (x : E) (a : Fin m) : ℂ :=
  ∑ e, eval (Z x) (q a e) * b x e + μ x * Z x a

/-- `(velocity, c)` is the variation of `(Z, b)` on `O` for which `⟨b, Z⟩` and the one-form
`⟨b, dZ⟩` do not change. -/
structure IsVariation (q : Fin m → Fin m → MvPolynomial (Fin m) ℂ) (Z b : E → Fin m → ℂ)
    (O : Set E) (c : E → Fin m → ℂ) (μ : E → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ c O
  contDiffOn_scalar : ContDiffOn ℝ ∞ μ O
  sum_eq_zero : ∀ x ∈ O, ∑ a, (c x a * Z x a + b x a * velocity q Z b μ x a) = 0
  sum_fderiv_eq_zero : ∀ x ∈ O, ∀ v, ∑ a, (c x a * fderiv ℝ (fun x => Z x a) x v +
    b x a * fderiv ℝ (fun x => velocity q Z b μ x a) x v) = 0

/-- The evaluation of a polynomial on a smooth family of points is smooth. -/
theorem contDiffAt_eval (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun x => eval (f x) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p r hp hr => simpa using hp.add hr
  | mul_X p a hp => simpa using hp.mul (contDiffAt_pi.1 hf a)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The derivatives of a frame and of its covector along a parameter** are a variation. -/
theorem isVariation {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ} {W : Set Y} (hW : IsOpen W)
    {O : Set E} (hO : IsOpen O) {Z b : Y × E → Fin m → ℂ} (hZ : ContDiffOn ℝ ∞ Z (W ×ˢ O))
    (hb : ContDiffOn ℝ ∞ b (W ×ˢ O)) (hbZ : ∀ y ∈ W, ∀ x ∈ O, b (y, x) ⬝ᵥ Z (y, x) = 1)
    {ϑ : E → E → ℂ} (hϑ : ∀ y ∈ W, ∀ x ∈ O, ∀ v, b (y, x) ⬝ᵥ fderiv ℝ Z (y, x) (0, v) = ϑ x v)
    {y : Y} (hy : y ∈ W) {w : Y}
    (hi : ∀ x ∈ O, ∃ μ : ℂ, fderiv ℝ Z (y, x) (w, 0) =
      (Matrix.of fun a e => eval (Z (y, x)) (q a e)) *ᵥ b (y, x) + μ • Z (y, x)) :
    IsVariation q (fun x => Z (y, x)) (fun x => b (y, x)) O
      (fun x => fderiv ℝ b (y, x) (w, 0))
      (fun x => b (y, x) ⬝ᵥ fderiv ℝ Z (y, x) (w, 0) -
        b (y, x) ⬝ᵥ (Matrix.of fun a e => eval (Z (y, x)) (q a e)) *ᵥ b (y, x)) := by
  have hn : ∀ x ∈ O, W ×ˢ O ∈ 𝓝 (y, x) := fun x hx => (hW.prod hO).mem_nhds ⟨hy, hx⟩
  have hZ' : ∀ x ∈ O, ContDiffAt ℝ ∞ Z (y, x) := fun x hx => hZ.contDiffAt (hn x hx)
  have hb' : ∀ x ∈ O, ContDiffAt ℝ ∞ b (y, x) := fun x hx => hb.contDiffAt (hn x hx)
  have hyx : ∀ x, ContDiffAt ℝ ∞ (fun x : E => (y, x)) x := fun x =>
    contDiffAt_const.prodMk contDiffAt_id
  -- smoothness of the derivative along `w`
  have hd : ∀ {f : Y × E → Fin m → ℂ} {x : E}, ContDiffAt ℝ ∞ f (y, x) → ∀ v : Y × E,
      ContDiffAt ℝ ∞ (fun p => fderiv ℝ f p v) (y, x) := fun hf v =>
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hdot : ∀ {f g : E → Fin m → ℂ} {x : E}, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x →
      ContDiffAt ℝ ∞ (fun x => f x ⬝ᵥ g x) x := fun hf hg =>
    ContDiffAt.sum fun a _ => (contDiffAt_pi.1 hf a).mul (contDiffAt_pi.1 hg a)
  -- the velocity is the derivative of `Z`
  have hv : ∀ x ∈ O, ∀ a, velocity q (fun x => Z (y, x)) (fun x => b (y, x))
      (fun x => b (y, x) ⬝ᵥ fderiv ℝ Z (y, x) (w, 0) -
        b (y, x) ⬝ᵥ (Matrix.of fun a e => eval (Z (y, x)) (q a e)) *ᵥ b (y, x)) x a =
      fderiv ℝ Z (y, x) (w, 0) a := by
    intro x hx a
    obtain ⟨μ, hμ⟩ := hi x hx
    rw [velocity, hμ, dotProduct_add, dotProduct_smul, hbZ y hy x hx]
    simp [mulVec, dotProduct]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · exact ((hd (hb' x hx) (w, 0)).comp x (hyx x)).contDiffWithinAt
  · have h1 := (hb' x hx).comp x (hyx x)
    have h2 := (hZ' x hx).comp x (hyx x)
    have h3 := (hd (hZ' x hx) (w, 0)).comp x (hyx x)
    refine ((hdot h1 h3).sub (hdot h1 ?_)).contDiffWithinAt
    exact contDiffAt_pi.2 fun a => hdot (contDiffAt_pi.2 fun e => contDiffAt_eval (q a e) h2) h1
  · simp only [hv x hx]
    have h1 := fderiv_dotProduct ((hb' x hx).differentiableAt (by simp))
      ((hZ' x hx).differentiableAt (by simp)) (w, 0)
    have h2 : (fun p => b p ⬝ᵥ Z p) =ᶠ[𝓝 (y, x)] fun _ => 1 :=
      Filter.eventually_of_mem (hn x hx) fun p hp => hbZ p.1 hp.1 p.2 hp.2
    rw [h2.fderiv_eq, fderiv_fun_const] at h1
    simpa [dotProduct, Finset.sum_add_distrib] using h1.symm
  · have hs : ∀ {f : Y × E → Fin m → ℂ}, ContDiffAt ℝ ∞ f (y, x) → ∀ a,
        fderiv ℝ (fun x => f (y, x) a) x v = fderiv ℝ f (y, x) (0, v) a := fun hf a => by
      have h1 := (hasFDerivAt_pi'.1 (hf.differentiableAt (by simp)).hasFDerivAt a).comp x
        (hasFDerivAt_prodMk_right y x)
      exact DFunLike.congr_fun h1.fderiv v
    have hb1 := (hb' x hx).differentiableAt (by simp)
    have hZ1 := (hd (hZ' x hx) (0, v)).differentiableAt (by simp)
    -- the symmetry of the second derivative
    have hsymm : fderiv ℝ (fun p => fderiv ℝ Z p (w, 0)) (y, x) (0, v) =
        fderiv ℝ (fun p => fderiv ℝ Z p (0, v)) (y, x) (w, 0) := by
      have h1 : DifferentiableAt ℝ (fderiv ℝ Z) (y, x) :=
        ((hZ' x hx).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
      have h2 := (hZ' x hx).isSymmSndFDerivAt (n := ∞)
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
        (0, v) (w, 0)
      rw [fderiv_clm_apply h1 (differentiableAt_const _),
        fderiv_clm_apply h1 (differentiableAt_const _)]
      simpa using h2
    have hvel : ∀ a, fderiv ℝ (fun x => velocity q (fun x => Z (y, x)) (fun x => b (y, x))
        (fun x => b (y, x) ⬝ᵥ fderiv ℝ Z (y, x) (w, 0) -
          b (y, x) ⬝ᵥ (Matrix.of fun a e => eval (Z (y, x)) (q a e)) *ᵥ b (y, x)) x a) x v =
        fderiv ℝ (fun p => fderiv ℝ Z p (0, v)) (y, x) (w, 0) a := fun a => by
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hO.mem_nhds hx) fun x hx =>
        hv x hx a), hs (hd (hZ' x hx) (w, 0)), hsymm]
    have hF : DifferentiableAt ℝ (fun p => b p ⬝ᵥ fderiv ℝ Z p (0, v)) (y, x) :=
      DifferentiableAt.fun_sum fun a _ =>
        (differentiableAt_pi.1 hb1 a).mul (differentiableAt_pi.1 hZ1 a)
    have h1 := HasFDerivAt.comp (f := fun y => (y, x)) y hF.hasFDerivAt
      (hasFDerivAt_prodMk_left y x)
    have h2 := DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (ϑ x v) y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW.mem_nhds hy) fun y hy => hϑ y hy x hx v))) w
    have h3 := fderiv_dotProduct hb1 hZ1 (w, 0)
    simp only [hvel, hs (hZ' x hx), Finset.sum_add_distrib]
    exact h3.symm.trans h2

end FurtherTheory.Faithful.SecondOrder
