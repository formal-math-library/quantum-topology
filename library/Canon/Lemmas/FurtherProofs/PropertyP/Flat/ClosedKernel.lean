/-
One-forms with values in a flat bundle over a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleKernel
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInterior
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ClosedKernel

/-!
# Forms with values in a flat bundle

At a flat connection the product of the covariant exterior derivative of a one-form with itself is a
divergence.  So its integral vanishes if the form has compact support, and a square integrable form
whose derivative is square integrable and anti-self-dual is closed.

## Main results

* `FurtherProofs.PropertyP.integral_inner_covExtDeriv_eq_zero`: forms of compact support.
* `FurtherProofs.PropertyP.covExtDeriv_eq_zero_of_selfDual`: anti-self-dual derivatives.
* `FurtherProofs.PropertyP.exists_isSmoothJet_of_flat`: the kernel of the deformation operator.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The algebra behind the fact that the square of `a ∧ a` vanishes in dimension four. -/
private theorem sum_inner_lie_lie (a : Fin 4 → ℍ[ℝ]) :
    ∑ i : Fin 3, ⟪⁅a 0, a i.succ⁆, ⁅a (i + 1).succ, a (i + 2).succ⁆⟫ = 0 := by
  have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (1 : Fin 3) + 2 = 0 := rfl
  have a3 : (2 : Fin 3) + 1 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, s0, s1, s2, a1, a2, a3, a4, Ring.lie_def,
    Quaternion.inner_def]
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A a : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem covExtDeriv_swap (he : IsLocalFrameOn I E ∞ e univ) (A a : Fin 4 → M → ℍ[ℝ]) (i k : Fin 4)
    (x : M) : covExtDeriv he A a i k x = -covExtDeriv he A a k i x := by
  rw [covExtDeriv, covExtDeriv, extDeriv_swap]
  abel

/-- The square of the covariant exterior derivative at a flat connection is a divergence. -/
private theorem sum_frameDeriv_wedgeField_covExtDeriv (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hF : ∀ i k x, curvature he A i k x = 0)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (ha0 : ∀ i x, (a i x).re = 0) (x : M) :
    ∑ l, (frameDeriv e l (fun y => wedgeField (fun i => a i y)
          (fun i k => covExtDeriv he A a i k y) l) x +
        frameDivergence he l x * wedgeField (fun i => a i x)
          (fun i k => covExtDeriv he A a i k x) l) =
      -2 * ∑ i : Fin 3, ⟪covExtDeriv he A a 0 i.succ x,
        covExtDeriv he A a (i + 1).succ (i + 2).succ x⟫ := by
  have hAd : ∀ i y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) y := fun i y =>
    (hA i).mdifferentiableAt (by simp)
  have had : ∀ i y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) y := fun i y =>
    (ha i).mdifferentiableAt (by simp)
  have hm : ∀ i k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => a i x * a k x := fun i k =>
    contDiff_mul.comp_contMDiff ((ha i).prodMk_space (ha k))
  set W : Fin 4 → M → ℝ := fun l y => wedgeField (fun i => a i y)
    (fun i k => covExtDeriv he A a i k y) l
  set Z : Fin 4 → M → ℝ := fun l y => wedgeField (fun i => a i y) (fun i k => ⁅a i y, a k y⁆) l
  have hW : ∀ l, MDifferentiableAt I 𝓘(ℝ) (W l) x := fun l =>
    (contMDiff_wedgeField ha (contMDiff_covExtDeriv he hA ha) l).mdifferentiableAt (by simp)
  have hZ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (Z l) x := fun l =>
    (contMDiff_wedgeField ha (fun i k => (hm i k).sub (hm k i)) l).mdifferentiableAt (by simp)
  have key : ∀ s : ℝ, s * ∑ l, (frameDeriv e l (W l) x + frameDivergence he l x * W l x) +
      s ^ 2 * ∑ l, (frameDeriv e l (Z l) x + frameDivergence he l x * Z l x) =
        -∑ i : Fin 3, (⟪covExtDeriv he A a 0 i.succ x + (2 * s) • ⁅a 0 x, a i.succ x⁆,
            s • covExtDeriv he A a (i + 1).succ (i + 2).succ x +
              s ^ 2 • ⁅a (i + 1).succ x, a (i + 2).succ x⁆⟫ +
          ⟪s • covExtDeriv he A a 0 i.succ x + s ^ 2 • ⁅a 0 x, a i.succ x⁆,
            covExtDeriv he A a (i + 1).succ (i + 2).succ x +
              (2 * s) • ⁅a (i + 1).succ x, a (i + 2).succ x⁆⟫) := fun s => by
    have h1 := sum_frameDeriv_wedgeField he (A := A + s • a) (fun i =>
      (hA i).add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha i)))
        (fun i y => by simp [hA0, ha0]) ha x
    have h2 : ∀ l y, wedgeField (fun i => a i y)
        (fun i k => s • covExtDeriv he A a i k y + s ^ 2 • ⁅a i y, a k y⁆) l =
          s * W l y + s ^ 2 * Z l y := fun l y => wedgeField_add_smul _ _ _ _ _ _
    simp only [curvature_add_smul he (fun i => hAd i _) (fun i => had i _), hF, zero_add, h2,
      covExtDeriv_add_smul] at h1
    rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : ∀ (r : ℝ) {T : M → ℝ}, MDifferentiableAt I 𝓘(ℝ) T x →
        frameDeriv e l (fun y => r * T y) x = r * frameDeriv e l T x := fun r _ hT =>
      frameDeriv_clm_apply e l (r • ContinuousLinearMap.id ℝ ℝ) hT
    rw [frameDeriv_fun_add e l (f := fun y => s * W l y) (g := fun y => s ^ 2 * Z l y)
      ((hW l).const_smul s) ((hZ l).const_smul (s ^ 2)), h3 _ (hW l), h3 _ (hZ l)]
    ring
  have h1 := key 1
  have h2 := key (-1)
  have h3 := sum_inner_lie_lie fun i => a i x
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at h1 h2 h3 ⊢
  linear_combination (h1 - h2) / 2 - 4 * h3

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {τ : M → ℝ} (hτ : IsExhaustion e τ)
  (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
  (hF : ∀ i k x, curvature he A i k x = 0) (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
  (ha0 : ∀ i x, (a i x).re = 0) (ha2 : ∀ i, MemLp (a i) 2 (frameVolume e))
  (hd : ∀ i k, MemLp (covExtDeriv he A a i k) 2 (frameVolume e))
include hτ hA hA0 hF ha ha0 ha2 hd

/-- **The product of the covariant exterior derivative with itself** has the integral zero at a flat
connection. -/
theorem integral_inner_covExtDeriv_eq_zero :
    ∫ x, ∑ i : Fin 3, ⟪covExtDeriv he A a 0 i.succ x,
      covExtDeriv he A a (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0 := by
  have key := fun x => sum_frameDeriv_wedgeField_covExtDeriv hA hA0 hF ha ha0 x
  have hi : Integrable (fun x => -2 * ∑ i : Fin 3, ⟪covExtDeriv he A a 0 i.succ x,
      covExtDeriv he A a (i + 1).succ (i + 2).succ x⟫) (frameVolume e) :=
    (integrable_finsetSum _ fun i _ => ((hd 0 i.succ).norm.integrable_mul (hd _ _).norm).mono'
      ((hd _ _).aestronglyMeasurable.inner (hd _ _).aestronglyMeasurable)
        (ae_of_all _ fun x => norm_inner_le_norm _ _)).const_mul _
  have h0 := integral_divergence_eq_zero he hτ
    (fun l => contMDiff_wedgeField ha (contMDiff_covExtDeriv he hA ha) l)
    (integrable_wedgeField ha2 hd) (hi.congr (ae_of_all _ fun x => (key x).symm))
  simp only [key, integral_const_mul] at h0
  linarith

/-- **Forms with an anti-self-dual derivative are closed** at a flat connection. -/
theorem covExtDeriv_eq_zero_of_selfDual
    (h : ∀ i x, selfDual (fun k l => covExtDeriv he A a k l x) i = 0) (i k : Fin 4) (x : M) :
    covExtDeriv he A a i k x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have h' : ∀ (i : Fin 3) x, covExtDeriv he A a (i + 1).succ (i + 2).succ x =
      -covExtDeriv he A a 0 i.succ x := fun i x => eq_neg_of_add_eq_zero_right (h i x)
  have h0 := integral_inner_covExtDeriv_eq_zero hτ hA hA0 hF ha ha0 ha2 hd
  simp only [h', inner_neg_right, real_inner_self_eq_norm_sq, Finset.sum_neg_distrib,
    integral_neg, neg_eq_zero] at h0
  have hc : Continuous fun x => ∑ i : Fin 3, ‖covExtDeriv he A a 0 i.succ x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (contMDiff_covExtDeriv he hA ha _ _).continuous.norm.pow 2
  have hz := congrFun ((hc.ae_eq_iff_eq (frameVolume e) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => by positivity)
      (integrable_finsetSum _ fun i _ => (hd 0 i.succ).integrable_norm_pow two_ne_zero)).1 h0)) x
  have h1 : ∀ i : Fin 3, covExtDeriv he A a 0 i.succ x = 0 := fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 hz i
      (Finset.mem_univ i)
  have h2 := sum_norm_sq_eq_of_neg (F := fun i k => covExtDeriv he A a i k x) fun i k =>
    covExtDeriv_swap he A a i k x
  simp only [h', norm_neg, h1, norm_zero, zero_pow two_ne_zero, add_zero, Finset.sum_const_zero,
    mul_zero] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h2 i (Finset.mem_univ i)
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).1 h3 k (Finset.mem_univ k)

omit hA hA0 ha ha0 ha2 hd

/-- **The kernel of the deformation operator** at a flat connection consists of closed and coclosed
forms. -/
theorem exists_isSmoothJet_of_flat {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
    {B : ℝ} (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) (ht : IsTwist e q)
    {hA : IsConnection I q A} (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C)
    {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
    {J : TwistedJets (twistForm q) imaginaryForms he} (hJ : deformationOperator ht hA hm J = 0) :
    ∃ w, IsSmoothJet J w ∧ (∀ i k x, covExtDeriv he A (components w) i k x = 0) ∧
      ∀ x, covDivergence he A (components w) x = 0 := by
  obtain ⟨w, hw, hw0⟩ := exists_deformationAt_eq_zero ht hJ
  have h1 : ∀ x i, deformation he A (components w) i x = 0 := fun x i =>
    congrArg (fun v : FormSpace => v i) ((deformationAt_eq
      (hw.contMDiff.mdifferentiableAt (x := x) (by simp))).symm.trans (hw0 x))
  have h2 : ∀ i k, MemLp (fun x => ⁅A i x, components w k x⁆) 2 (frameVolume e) := fun i k => by
    obtain ⟨C, hC⟩ := hA'
    have h3 := (hA i).1.continuous
    have h4 := (hw.isConnection k).1.continuous
    refine (hw.memLp_components k).1.of_le_mul (c := 2 * C)
      ((h3.mul h4).sub (h4.mul h3)).aestronglyMeasurable (.of_forall fun x => ?_)
    refine (Local.norm_lie_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC i x) (norm_nonneg _))
      zero_le_two
  refine ⟨w, hw, covExtDeriv_eq_zero_of_selfDual hτ (fun i => (hA i).1) (fun i => (hA i).2.1) hF
    (fun i => (hw.isConnection i).1) (fun i => (hw.isConnection i).2.1)
    (fun i => (hw.memLp_components i).1) (fun i k => ?_) fun i x => h1 x i.succ, fun x => h1 x 0⟩
  exact ((hw.memLp_extDeriv hB i k).add (h2 i k)).sub (h2 k i)

end FurtherProofs.PropertyP
