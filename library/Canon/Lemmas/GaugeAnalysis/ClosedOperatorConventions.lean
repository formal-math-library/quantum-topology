/-
Values that separate the conventions of the operators of Floer's instanton complex.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.GaugeAnalysis.ClosedGradientWitness
import Canon.Lemmas.InstantonFloer.ConstantFamily

/-!
# The operators of the instanton complex and their conventions

Right multiplication by the first field commutes with every extended Hessian of the flat torus,
so with its symbol.  The linearised operator of a moving path is taken at the moving connection,
and the linearised gradient of a perturbation at the connection where the Hessian is taken.

* `GaugeAnalysis.hessian_constantFamily_pairI`: the complex structure commutes with the torus Hessian.
* `GaugeAnalysis.linearizedOperator_moving_line`: a value of the linearised operator along a line.
* `GaugeAnalysis.exists_gradientDeriv_ne_at_zero`: the linearised gradient depends on the connection.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed
open SingularInstanton (imUnit)

noncomputable section

namespace GaugeAnalysis

/-- The derivative along the torus frame of the opposite function is the opposite one. -/
theorem torusModel_deriv_neg (a : Fin 3) (f : Manifold.FlatTorus 3 → ℍ[ℝ])
    (x : Manifold.FlatTorus 3) :
    torusModel.deriv a (-f) x = -torusModel.deriv a f x := by
  unfold OrientedFrame.deriv Manifold.frameDeriv
  rw [mfderiv_neg]
  rfl

/-- **The complex structure of the first field commutes with the extended Hessian** of the flat
torus, at every form and on every pair. -/
theorem hessian_constantFamily_pairI (A : Form (Manifold.FlatTorus 3))
    (u : Pair (Manifold.FlatTorus 3)) :
    hessian constantFamily constantFamily.zero A (pairI u) =
      pairI (hessian constantFamily constantFamily.zero A u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [hessian, gradientDeriv_constantFamily, pairI, extendedHessian, covAdjoint, covDeriv,
      starCovCurl, Fin.sum_univ_three, torusModel_frameDivergence, torusModel_structureFunction,
      torusModel_deriv_neg, Ring.lie_def]
    abel
  · fin_cases a <;>
      simp [hessian, gradientDeriv_constantFamily, pairI, extendedHessian, covAdjoint, covDeriv,
        starCovCurl, Fin.sum_univ_three, torusModel_frameDivergence, torusModel_structureFunction,
        torusModel_deriv_neg, Ring.lie_def] <;>
      abel

/-- **The linearised operator follows the path**: along `t ↦ t i dx₀` it sends the function `t j`
at the time `1` to the velocity `j` less the 1-form `2k dx₀`. -/
theorem linearizedOperator_moving_line :
    linearizedOperator constantFamily constantFamily.zero
        (fun t => (fun a _ => ![t • imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)))
        (fun t => ((fun _ => t • imUnit 1 : Manifold.FlatTorus 3 → ℍ[ℝ]), 0)) 1 =
      ((fun _ => imUnit 1), fun a _ => ![-((2 : ℝ) • imUnit 2), 0, 0] a) := by
  have hc : ∀ (a : Fin 3) (q : ℍ[ℝ]) (p : Manifold.FlatTorus 3),
      torusModel.deriv a (fun _ => q) p = 0 := fun a q p => torusModel_deriv_const a q p
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · have hd : deriv (fun s : ℝ => s • imUnit 1) 1 = imUnit 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (imUnit 1)).deriv
    simp [linearizedOperator, timeDeriv, hessian, gradientDeriv_constantFamily, extendedHessian,
      covAdjoint, hd, hc, Pi.zero_def, Ring.lie_def]
  · fin_cases a <;>
      simp [linearizedOperator, timeDeriv, hessian, gradientDeriv_constantFamily, extendedHessian,
        covDeriv, starCovCurl, hc, Pi.zero_def, Ring.lie_def, torusModel_structureFunction] <;>
      (try ext) <;>
      simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
      simp [imUnit] <;> norm_num

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}

/-- **The linearised gradient is no constant operator**: where a gradient of the family is not
zero, some perturbation has at some connection another linearised gradient than at the trivial
one.  A cylinder function is bounded, so its gradient is affine along no line in its own
direction. -/
theorem exists_gradientDeriv_ne_at_zero {i : ℕ} {A : Form M} (hA : IsConnection A)
    (hne : P.grad i A ≠ 0) :
    ∃ (π : P.Element) (B b : Form M), IsConnection B ∧ IsConnection b ∧
      P.gradientDeriv π B b ≠ P.gradientDeriv π 0 b := by
  set π : P.Element := ⟨Pi.single i 1, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩ with hπ
  set ν : Form M := P.grad i A with hν
  set d : Form M := P.gradientDeriv π 0 ν with hd0
  have hνc : IsConnection ν := (P.isGradient i A hA).1
  have hline : ∀ s : ℝ, IsConnection (A + s • ν) := fun s => hA.add (hνc.smul s)
  have hgrad : ∀ B : Form M, P.gradient π B = P.grad i B := fun B => by
    funext a x
    rw [PerturbationFamily.gradient, tsum_eq_single i fun j hj => by
      simp [hπ, Pi.single_eq_of_ne hj]]
    simp [hπ]
  by_contra! hall
  -- the gradient is affine along the line
  have hd : ∀ s a x, HasDerivAt (fun r : ℝ => P.grad i (A + r • ν) a x) (d a x) s := fun s a x => by
    have h := hasDerivAt_gradient_zero P π (hline s) hνc a x
    rw [hall π _ _ (hline s) hνc] at h
    simp only [hgrad, add_assoc, ← add_smul] at h
    rw [← sub_self s] at h
    simpa using h.comp_sub_const s s
  have haff : ∀ s, P.grad i (A + s • ν) = ν + s • d := fun s => funext fun a => funext fun x => by
    have hk : ∀ r, HasDerivAt (fun r : ℝ => P.grad i (A + r • ν) a x - r • d a x) 0 r := fun r =>
      ((hd r a x).sub ((hasDerivAt_id r).smul_const (d a x))).congr_deriv (by simp)
    have h := is_const_of_deriv_eq_zero (fun r => (hk r).differentiableAt)
      (fun r => (hk r).deriv) s 0
    simpa [hν, sub_eq_iff_eq_add] using h
  -- the odd part of the function is linear along it
  set C := l2Inner e ν ν
  set f := fun r : ℝ => (P.data i).eval e (A + r • ν) with hfd
  have hf : ∀ s, HasDerivAt f (l2Inner e (ν + s • d) ν) s := fun s => by
    have h := (P.isGradient i _ (hline s)).2 ν hνc fun _ => .of_compactSpace _
    simp only [haff, add_assoc, ← add_smul] at h
    rw [← sub_self s] at h
    simpa [hfd] using h.comp_sub_const s s
  have hdc : IsConnection d := by
    have h : IsConnection (P.grad i (A + (1 : ℝ) • ν) + (-1 : ℝ) • ν) :=
      ((P.isGradient i _ (hline 1)).1).add (hνc.smul (-1))
    rwa [haff, one_smul, neg_one_smul, add_right_comm, add_neg_cancel, zero_add] at h
  have hodd : ∀ s, HasDerivAt (fun r => f r - f (-r)) (2 * C) s := fun s => by
    refine ((hf s).sub ((hf (-s)).comp s (hasDerivAt_neg s))).congr_deriv ?_
    have hc : ∀ (w : Form M), IsConnection w → ∀ a, Continuous (w a) := fun w hw a =>
      (hw a).1.continuous
    have hs := fun r : ℝ => integrable_inner_forms (e := e) (hc _ (hνc.add (hdc.smul r))) (hc _ hνc)
    simp only [mul_neg, mul_one, sub_neg_eq_add, C, l2Inner]
    rw [← integral_add (hs s) (hs (-s)), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hC : C = 0 := by
    obtain ⟨K, -, hK⟩ := P.exists_abs_data_eval_le
    by_contra hC
    have hk : ∀ s, HasDerivAt (fun r => f r - f (-r) - 2 * C * r) 0 s := fun s =>
      ((hodd s).sub ((hasDerivAt_id s).const_mul (2 * C))).congr_deriv (by simp)
    set R := (2 * |K * P.weight i| + 1) / C
    have hlin : f R - f (-R) - 2 * C * R = f 0 - f (-0) - 2 * C * 0 :=
      is_const_of_deriv_eq_zero (fun r => (hk r).differentiableAt) (fun r => (hk r).deriv) R 0
    have h1 := abs_le.1 (hK i _ (hline R))
    have h2 := abs_le.1 (hK i _ (hline (-R)))
    have hR : C * R = 2 * |K * P.weight i| + 1 := by
      simp only [R]
      field_simp
    simp only [hfd, neg_zero, sub_self, mul_zero] at hlin
    linarith [le_abs_self (K * P.weight i), abs_nonneg (K * P.weight i)]
  -- hence the gradient vanishes
  have hc : ∀ a, Continuous (ν a) := fun a => (hνc a).1.continuous
  have hz := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun a _ => (hc a).inner (hc a))
    (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    (integrable_inner_forms e hc hc) hC
  exact hne (funext fun a => funext fun x => inner_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a
      (Finset.mem_univ a)))

end GaugeAnalysis

end
