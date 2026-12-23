/-
Zeros of the gradient with a parallel spinor are non-degenerate.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.CriticalPoints

/-!
# Parallel spinors are non-degenerate

Let the Chern-Simons-Dirac functional be perturbed by a constant one-form and a constant spinor.  A
zero of the gradient whose spinor is parallel and not zero is non-degenerate: a variation that
the derivative of the gradient takes to a gauge direction is a gauge direction.

A variation orthogonal to gauge directions is `(b, -P ψ i)` for an imaginary quaternion valued
function `P`.  If its image is the gauge direction of `f`, then `d* P = -f`, `∗dP = -b / 2` and
`∗db = 2 c P - 2 df` with `c = |ψ|²`, so `-∫ |b|² / 2 = 2 c ∫ |P|² + 2 ∫ f²`.

## Main results

* `FurtherProofs.MonopoleKnot.fieldDerivative_gradient_const`: the derivative of the gradient.
* `FurtherProofs.MonopoleKnot.exists_eq_orbitDirection_of_parallel`: non-degeneracy.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The derivative of a quadratic polynomial at zero. -/
theorem hasDerivAt_quadratic_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B C : V) : HasDerivAt (fun s : ℝ => A + s • B + s ^ 2 • C) B 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const C)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rfl)
  simp

/-- The quadratic map is symmetric. -/
theorem cliffordCLM_mul_comm (k : Fin 3) (n : Fin 3 → ℝ) (φ χ : ℍ[ℝ]) :
    cliffordCLM k φ (χ * imQ n) = cliffordCLM k χ (φ * imQ n) := by
  simp only [cliffordCLM_apply, Quaternion.inner_def]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The part of order zero of the signature operator on one-forms, through the spin connection. -/
theorem zeroOrder_eq_sum {x : M} {q : ℍ[ℝ]} (hq : q.re = 0) :
    zeroOrder he x q = ∑ i, imQ (Pi.single i 1) *
      ((1 / 2 : ℝ) • (spinCoeff he i x * q - q * spinCoeff he i x)) := by
  have hc := fun i j k => Manifold.structureFunction_swap he i j k x
  have c0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  have h0 : ∀ i, (spinCoeff he i x).re = 0 := fun i => rfl
  have h1 : ∀ i, (spinCoeff he i x).imI = frameLeviCivitaCoeff he i 1 2 x := fun i => rfl
  have h2 : ∀ i, (spinCoeff he i x).imJ = frameLeviCivitaCoeff he i 2 0 x := fun i => rfl
  have h3 : ∀ i, (spinCoeff he i x).imK = frameLeviCivitaCoeff he i 0 1 x := fun i => rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  ext <;>
  simp [zeroOrder, frameDivergence, Fin.sum_univ_three, imCoord_apply, unit, h0, h1, h2, h3,
    frameLeviCivitaCoeff, hq, imQ_re, imQ_imI, imQ_imJ, imQ_imK, e11, e12, e21, e22, c0, hc 1 0,
    hc 2 1, hc 0 2] <;> ring

/-- The exterior derivative of a linear combination of one-forms. -/
theorem frameCurl_add_smul {μ ν : Fin 3 → M → ℝ} {x : M}
    (hμ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ l) x) (hν : ∀ l, MDifferentiableAt I 𝓘(ℝ) (ν l) x)
    (s : ℝ) (k : Fin 3) : frameCurl he (fun l y => μ l y + s * ν l y) k x =
      frameCurl he μ k x + s * frameCurl he ν k x := by
  have hd : ∀ i j, frameDeriv e i (fun y => μ j y + s * ν j y) x =
      frameDeriv e i (μ j) x + s * frameDeriv e i (ν j) x := fun i j => by
    simpa using frameDeriv_comb (e := e) (hμ j) (hν j) 1 s i
  simp only [frameCurl, hd, Fin.sum_univ_three]
  ring

/-- The covariant derivative of the product of a function and a spinor field. -/
theorem nabla_smul {u : (x : M) → TangentSpace I x} {a : M → Fin 3 → ℝ} {ψ : M → ℍ[ℝ]} {g : M → ℝ}
    {x : M} (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x)
    (i : Fin 3) : nabla he u a (fun y => g y • ψ y) i x =
      frameDeriv e i g x • ψ x + g x • nabla he u a ψ i x := by
  simp only [nabla, spinorDeriv, frameDeriv_fun_smul e i hg hψ, mul_smul_comm, smul_mul_assoc]
  module

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {w x h : MonopoleFloer.Field Y}

/-- **The derivative of the gradient** with a constant perturbation. -/
theorem fieldDerivative_gradient_const (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (gradient he u fun _ => w) ![h] x =
      (fun y k => frameCurl he (fun i z => h.1 z i) k y +
        2 * cliffordCLM k (h.2 y) (x.2 y * imQ (direction he u y)),
      fun y => diracOperator he u x.1 h.2 y +
        (1 / 2 : ℝ) • (imQ (h.1 y) * (x.2 y * imQ (direction he u y)))) := by
  have hd : ∀ (s : ℝ) (y : Y) (k : Fin 3), frameCurl he (fun i z => x.1 z i + s * h.1 z i) k y =
      frameCurl he (fun i z => x.1 z i) k y + s * frameCurl he (fun i z => h.1 z i) k y :=
    fun s y k => frameCurl_add_smul
      (fun j => (contMDiff_pi_space.1 hx.1 j).mdifferentiableAt (by simp))
      (fun j => (contMDiff_pi_space.1 hh.1 j).mdifferentiableAt (by simp)) s k
  have hd' : ∀ (s : ℝ) (y : Y) (i : Fin 3), frameDeriv e i (x.2 + s • h.2) y =
      frameDeriv e i x.2 y + s • frameDeriv e i h.2 y := fun s y i => by
    have h1 := frameDeriv_comb (e := e) (hx.2.mdifferentiableAt (x := y) (by simp))
      (hh.2.mdifferentiableAt (by simp)) 1 s i
    simp only [one_smul] at h1
    exact h1
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · change deriv (fun s : ℝ => (gradient he u (fun _ => w) (x + s • h)).1 y) 0 = _
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_)
    refine (hasDerivAt_quadratic_zero ((gradient he u (fun _ => w) x).1 y k) _
      (cliffordCLM k (h.2 y) (h.2 y * imQ (direction he u y)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    have h2 := cliffordCLM_mul_comm k (direction he u y) (x.2 y) (h.2 y)
    simp only [gradient, im_quadratic_eq_cliffordCLM, starCurvature_eq_frameCurl_sub, hd,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, smul_mul_assoc, map_add, map_smul, _root_.add_apply, _root_.smul_apply, h2]
    ring
  · change deriv (fun s : ℝ => (gradient he u (fun _ => w) (x + s • h)).2 y) 0 = _
    refine HasDerivAt.deriv ?_
    refine (hasDerivAt_quadratic_zero ((gradient he u (fun _ => w) x).2 y) _
      ((1 / 2 : ℝ) • (imQ (h.1 y) * (h.2 y * imQ (direction he u y))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    have h3 : imQ (h.1 y) = ∑ i, h.1 y i • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [gradient, diracOperator_eq, nabla, spinorDeriv, hd', h3, Fin.sum_univ_three,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm]
    module

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)

/-- The Dirac operator on the Clifford product of a one-form and a parallel spinor. -/
theorem diracOperator_mul {P : Y → ℍ[ℝ]} (hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P)
    (hP0 : ∀ y, (P y).re = 0) (hx : IsSmoothField x) (hpar : ∀ y i, nabla he u x.1 x.2 i y = 0)
    (y : Y) : diracOperator he u x.1 (fun z => P z * x.2 z) y = -(signature he P y * x.2 y) := by
  simp only [diracOperator_eq, nabla_mul (hP.mdifferentiableAt (by simp))
    (hx.2.mdifferentiableAt (by simp)), hpar, mul_zero, add_zero, signature, signatureAt_apply,
    zeroOrder_eq_sum (hP0 y), Finset.sum_mul, ← Finset.sum_add_distrib, ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitMul_apply, unit, ← mul_add]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

include hdir hu in
/-- **A zero of the gradient with a parallel spinor is non-degenerate.** -/
theorem exists_eq_orbitDirection_of_parallel {c : ℝ} (hc : 0 < c) (hx : IsSmoothField x)
    (hψ : ∀ y, ‖x.2 y‖ ^ 2 = c) (hpar : ∀ y i, nabla he u x.1 x.2 i y = 0) (hh : IsSmoothField h)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hD : fieldDerivative (gradient he u fun _ => w) ![h] x = orbitDirection he u x f) :
    ∃ f' : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ h = orbitDirection he u x f' := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set n : Y → ℍ[ℝ] := fun y => imQ (direction he u y) with hndef
  have hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n := imQCLM.contMDiff.comp hdir
  have hnn : ∀ y, direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 :=
    fun y => direction_sq_add_sq_add_sq he u (hu y)
  have hn1 : ∀ y, n y * n y = -1 := fun y => (direction_relations hdir hnn y).1
  have hmul : ∀ {p q : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => p y * q y :=
    fun hp hq => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  have hψn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => x.2 y * n y := hmul hx.2 hns
  have hψ0 : ∀ y, x.2 y ≠ 0 := fun y h => hc.ne' (by simpa [h] using (hψ y).symm)
  -- the gauge direction that is subtracted
  set g : Y → ℝ := fun y => -(c⁻¹ * ⟪h.2 y, x.2 y * n y⟫) with hg
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_const.mul (contMDiff_bilin (innerSL ℝ) hh.2 hψn)).neg
  set b : Y → Fin 3 → ℝ := fun y k => h.1 y k + 2 * frameDeriv e k g y with hb
  set η : Y → ℍ[ℝ] := fun y => h.2 y + g y • (x.2 y * n y) with hη
  have hbs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_pi_space.2 fun k =>
    (contMDiff_pi_space.1 hh.1 k).add (contMDiff_const.mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hgs))
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η := hh.2.add (hgs.smul hψn)
  suffices H : ∀ y, b y = 0 ∧ η y = 0 by
    refine ⟨g, hgs, Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)⟩
    · have h1 := congrFun (H y).1 k
      simp only [hb, Pi.zero_apply] at h1
      simp only [orbitDirection]
      linarith
    · have h1 := (H y).2
      simp only [hη] at h1
      rw [eq_neg_of_add_eq_zero_left h1]
      simp [orbitDirection, spinorSMul, hndef]
  rw [fieldDerivative_gradient_const hx hh] at hD
  -- its image is the same gauge direction
  have hgd : ∀ {j : Fin 3} {y : Y}, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (frameDeriv e j g) y :=
    fun {j y} => (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j)
      hgs).mdifferentiableAt h0
  have E1 : ∀ y k, frameCurl he (fun i z => b z i) k y + 2 * cliffordCLM k (η y) (x.2 y * n y) =
      -2 * frameDeriv e k f y := fun y k => by
    have h1 : cliffordCLM k (x.2 y * n y) (x.2 y * n y) = 0 := by
      rw [cliffordCLM_apply, inner_mul_self_left, imQ_re, zero_mul]
    have h2 := congrFun (congrFun (congrArg Prod.fst hD) y) k
    simp only [orbitDirection] at h2
    simp only [hb, hη, map_add, map_smul, _root_.add_apply, _root_.smul_apply, h1, ← h2]
    rw [frameCurl_add_smul (fun j => (contMDiff_pi_space.1 hh.1 j).mdifferentiableAt h0)
      (fun j => hgd), frameCurl_frameDeriv he hgs]
    simp [hndef]
  have hsum : ∀ v : Fin 3 → ℝ, imQ v = ∑ i, v i • imQ (Pi.single i 1) := fun v => by
    ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hparn : ∀ y i, nabla he u x.1 (fun z => x.2 z * n z) i y = 0 := fun y i => by
    rw [nabla_mul_direction hdir hnn (hx.2.mdifferentiableAt h0), hpar, zero_mul]
  have E2 : ∀ y, diracOperator he u x.1 η y + (1 / 2 : ℝ) • (imQ (b y) * (x.2 y * n y)) =
      -(f y • (x.2 y * n y)) := fun y => by
    have h1 : ∀ i, nabla he u x.1 η i y =
        nabla he u x.1 h.2 i y + frameDeriv e i g y • (x.2 y * n y) := fun i => by
      have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => g z • (x.2 z * n z) := hgs.smul hψn
      have h4 := nabla_comb (he := he) (u := u) (a := x.1) (hh.2.mdifferentiableAt (x := y) h0)
        (h3.mdifferentiableAt h0) 1 1 i
      simp only [one_smul] at h4
      rw [hη, h4, nabla_smul (hgs.mdifferentiableAt h0) (hψn.mdifferentiableAt h0), hparn,
        smul_zero, add_zero]
    have h2 : diracOperator he u x.1 h.2 y + (1 / 2 : ℝ) • (imQ (h.1 y) * (x.2 y * n y)) =
        -(f y • (x.2 y * n y)) := by
      refine (congrFun (congrArg Prod.snd hD) y).trans ?_
      simp [orbitDirection, spinorSMul, hndef]
    simp only [diracOperator_eq, hsum (h.1 y), Fin.sum_univ_three, add_mul, smul_mul_assoc] at h2
    rw [hsum (b y)]
    simp only [diracOperator_eq, h1, hb, Fin.sum_univ_three, mul_add, mul_smul_comm,
      smul_mul_assoc, add_mul]
    linear_combination (norm := module) h2
  -- the variation of the spinor is the Clifford product of an imaginary function and the spinor
  have hn2 : ∀ y, (n y).re = 0 ∧ ‖n y‖ = 1 := fun y => re_eq_zero_and_norm_eq_one (hn1 y)
  have hψn2 : ∀ y, ‖x.2 y * n y‖ ^ 2 = c := fun y => by rw [norm_mul, (hn2 y).2, mul_one, hψ]
  have hηψ : ∀ y, ⟪η y, x.2 y * n y⟫ = 0 := fun y => by
    simp only [hη, hg, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hψn2]
    field_simp
    ring
  set P : Y → ℍ[ℝ] := fun y => c⁻¹ • (η y * n y * star (x.2 y)) with hP
  have hPs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => star (x.2 y) :=
      (((2 : ℝ) • reCoord.smulRight (1 : ℍ[ℝ]) - ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        hx.2).congr fun y => by
        ext <;> simp [reCoord_apply]
        ring
    exact (c⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hmul (hmul hηs hns) h1)
  have hPψ : ∀ y, P y * x.2 y = η y * n y := fun y => by
    simp only [hP, smul_mul_assoc, mul_assoc, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, ← sq, hψ]
    rw [← Quaternion.coe_commutes, ← mul_assoc, ← Quaternion.coe_commutes, mul_assoc,
      Quaternion.coe_mul_eq_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hPre : ∀ y, (P y).re = 0 := fun y => by
    have h1 := hηψ y
    have h2 : star (n y) = -n y := by
      ext <;> simp [(hn2 y).1]
    rw [Quaternion.inner_def, star_mul, h2, neg_mul, mul_neg, Quaternion.re_neg, neg_eq_zero,
      ← mul_assoc] at h1
    simp [hP, h1]
  have E3 : ∀ y, signature he P y = -((1 / 2 : ℝ) • imQ (b y)) - (f y : ℍ[ℝ]) := fun y => by
    have h1 := diracOperator_mul hPs hPre hx hpar y
    have h2 : diracOperator he u x.1 (fun z => η z * n z) y = diracOperator he u x.1 η y * n y := by
      simp only [diracOperator_eq, hndef, nabla_mul_direction hdir hnn (hηs.mdifferentiableAt h0),
        neg_mul, Finset.sum_mul, mul_assoc]
    have h3 := E2 y
    refine mul_right_cancel₀ (hψ0 y) ?_
    rw [funext hPψ, h2, eq_sub_of_add_eq h3] at h1
    rw [← neg_eq_iff_eq_neg.2 h1]
    simp only [sub_mul, neg_mul, smul_mul_assoc, mul_assoc, hn1, mul_neg, mul_one,
      Quaternion.coe_mul_eq_smul]
    module
  have E4 : ∀ y k, frameCurl he (fun i z => b z i) k y =
      2 * c * imCoord k (P y) - 2 * frameDeriv e k f y := fun y k => by
    have h1 : η y = -(P y * (x.2 y * n y)) := by
      rw [← mul_assoc, hPψ, mul_assoc, hn1, mul_neg_one, neg_neg]
    have h2 : ∀ X Y q : ℍ[ℝ], ⟪X * q, Y * q⟫ = ‖q‖ ^ 2 * ⟪X, Y⟫ := fun X Y q => by
      rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc, ← mul_assoc q,
        Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
        Quaternion.coe_mul_eq_smul, mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
    have h3 := E1 y k
    rw [h1, cliffordCLM_apply, inner_neg_left, h2, hψn2, real_inner_comm] at h3
    have h4 : ⟪imQ (Pi.single k 1), P y⟫ = imCoord k (P y) := rfl
    rw [h4] at h3
    linarith
  -- the two integrations by parts
  have hbq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQCLM (b y) := contMDiff_imQCLM hbs
  have hfq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => FrameHodge.mk (f y) 0 := contMDiff_mk_zero hf
  have i1 := integral_inner_signature he hbq hPs
  have i2 := integral_inner_signature he hfq hPs
  have hI : ∀ {p q : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
      Integrable (fun y => ⟪p y, q y⟫) (frameVolume e) := fun hp hq =>
    integrable_frameVolume he (hp.continuous.inner hq.continuous)
  have key : ∀ y, (1 / 2) * ∑ k, b y k ^ 2 + 2 * c * ∑ k, imCoord k (P y) ^ 2 + 2 * f y ^ 2 =
      (⟪signature he (fun y => imQCLM (b y)) y, P y⟫ - ⟪imQCLM (b y), signature he P y⟫) +
        2 * (⟪signature he (fun y => FrameHodge.mk (f y) 0) y, P y⟫ -
          ⟪FrameHodge.mk (f y) 0, signature he P y⟫) := fun y => by
    have h1 : reCoord (P y) = 0 := by rw [reCoord_apply, hPre]
    have h2 : signature he P y = FrameHodge.mk (-f y) (fun k => -(1 / 2) * b y k) := by
      rw [E3]
      ext <;> simp [FrameHodge.mk, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [signature_imQCLM he (hbs.mdifferentiableAt h0), signature_mk_zero he
      (hf.mdifferentiableAt h0), h2, imQCLM_eq_mk, inner_mk, inner_mk]
    simp only [inner_eq_coord, reCoord_mk, imCoord_mk, h1, E4, Fin.sum_univ_three, Pi.zero_apply]
    ring
  have H : ∀ y, (1 / 2) * ∑ k, b y k ^ 2 + 2 * c * ∑ k, imCoord k (P y) ^ 2 + 2 * f y ^ 2 = 0 := by
    refine eq_zero_of_integral_le_zero he ?_ (fun y => by positivity) (le_of_eq ?_)
    · have := fun k => (contMDiff_pi_space.1 hbs k).continuous
      have := fun k => (imCoord k).continuous.comp hPs.continuous
      have := hf.continuous
      simp only [Function.comp_def] at *
      fun_prop
    · have j1 := hI (contMDiff_signature he hbq) hPs
      have j2 := hI hbq (contMDiff_signature he hPs)
      have j3 := hI (contMDiff_signature he hfq) hPs
      have j4 := hI hfq (contMDiff_signature he hPs)
      have j5 : Integrable (fun y => ⟪signature he (fun y => imQCLM (b y)) y, P y⟫ -
          ⟪imQCLM (b y), signature he P y⟫) (frameVolume e) := j1.sub j2
      have j6 : Integrable (fun y => 2 * (⟪signature he (fun y => FrameHodge.mk (f y) 0) y, P y⟫ -
          ⟪FrameHodge.mk (f y) 0, signature he P y⟫)) (frameVolume e) := (j3.sub j4).const_mul 2
      rw [integral_congr_ae (ae_of_all _ key), integral_add j5 j6, integral_sub j1 j2,
        integral_const_mul, integral_sub j3 j4, i1, i2, sub_self, sub_self, mul_zero, add_zero]
  intro y
  have h1 : ∀ k, b y k = 0 ∧ imCoord k (P y) = 0 := fun k => by
    have h2 := H y
    have h3 := Finset.single_le_sum (f := fun k => b y k ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
    have h4 := Finset.single_le_sum (f := fun k => imCoord k (P y) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    have h6 := mul_nonneg hc.le (sq_nonneg (imCoord k (P y)))
    have h7 := sq_nonneg (b y k)
    have h8 := sq_nonneg (f y)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (show c * imCoord k (P y) ^ 2 = 0 by linarith)).resolve_left hc.ne')⟩
  refine ⟨funext fun k => (h1 k).1, ?_⟩
  have h2 : P y = 0 := by
    have h3 := fun k => (h1 k).2
    simp only [imCoord_apply] at h3
    exact Quaternion.ext _ _ (hPre y) (h3 0) (h3 1) (h3 2)
  have h3 : η y * n y = 0 := by rw [← hPψ, h2, zero_mul]
  exact (mul_eq_zero.1 h3).resolve_right (norm_ne_zero_iff.1 (by simp [(hn2 y).2]))

end FurtherProofs.MonopoleKnot

end
