/-
The kernel of the formal adjoint of the deformation operator of the connection zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint

/-!
# The kernel of the formal adjoint

The formal adjoint of the deformation operator takes a function `f` and a self-dual two-form to the
one-form `-df` plus the codifferential of the two-form.  If it vanishes, then by the formula of
Green the derivative of `f` vanishes, and the two-form is closed.

## Main definitions

* `FurtherProofs.PropertyP.selfDualTwoForm`: a self-dual two-form in terms of its components.

## Main results

* `FurtherProofs.PropertyP.isClosedTwoForm_selfDualTwoForm`: the two-form is closed.
* `FurtherProofs.PropertyP.frameDeriv_eq_zero_of_adjoint`: the function is locally constant.
* `FurtherProofs.PropertyP.eq_zero_of_deformationAdjointAt`: when the kernel vanishes.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- The self-dual two-form with the given components on the first field and the others. -/
def selfDualTwoForm {V : Type*} [AddGroup V] (p : Fin 3 → V) : Fin 4 → Fin 4 → V :=
  ![![0, p 0, p 1, p 2], ![-p 0, 0, p 2, -p 1], ![-p 1, -p 2, 0, p 0], ![-p 2, p 1, -p 0, 0]]

/-- The components of the self-dual part of a value are not longer than the value. -/
theorem norm_selfDualTwoForm_le (w : FormSpace) (i l : Fin 4) :
    ‖selfDualTwoForm (fun k : Fin 3 => w k.succ) i l‖ ≤ ‖w‖ := by
  have h : ∀ k, ‖w k‖ ≤ ‖w‖ := PiLp.norm_apply_le w
  fin_cases i <;> fin_cases l <;> simp [selfDualTwoForm, h]

/-- The pairing of a self-dual two-form with itself. -/
theorem sum_inner_selfDualTwoForm (p : Fin 3 → ℍ[ℝ]) :
    ∑ i : Fin 3, ⟪selfDualTwoForm p 0 i.succ, selfDualTwoForm p (i + 1).succ (i + 2).succ⟫ =
      ∑ i, ‖p i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
  rw [← real_inner_self_eq_norm_sq]
  fin_cases i <;> rfl

/-- The self-dual part of a value is not longer than the value. -/
theorem norm_toLp_cons_zero_le (w : FormSpace) :
    ‖(WithLp.toLp 2 (Fin.cons 0 fun i : Fin 3 => w i.succ) : FormSpace)‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_succ, Fin.sum_univ_succ (n := 3)]
  simp

/-- The adjoint of the symbol of the deformation operator. -/
theorem adjoint_deformationSymbol_apply (k : Fin 4) (w : FormSpace) (m : Fin 4) :
    ContinuousLinearMap.adjoint (deformationSymbol k) w m =
      (if k = m then w 0 else 0) + selfDualTwoForm (fun i => w i.succ) k m := by
  have h : ContinuousLinearMap.adjoint (deformationSymbol k) w = WithLp.toLp 2 fun m =>
      (if k = m then w 0 else 0) + selfDualTwoForm (fun i => w i.succ) k m := by
    refine ext_inner_left ℝ fun a => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_succ, deformationSymbol_apply_zero,
      deformationSymbol_apply_succ, selfDual, selfDualTwoForm]
    fin_cases k <;> simp [inner_add_left, inner_add_right] <;> ring
  rw [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {w : M → FormSpace}
  {x : M}

/-- The adjoint of the part of order zero of the deformation operator of the connection zero. -/
theorem adjoint_deformationPotential_zero_apply (x : M) (w : FormSpace) (m : Fin 4) :
    ContinuousLinearMap.adjoint (deformationPotential he 0 x) w m =
      frameDivergence he m x • w 0 -
        ∑ i : Fin 3, selfDual (fun j l => structureFunction he j l m x) i • w i.succ := by
  have h : ContinuousLinearMap.adjoint (deformationPotential he 0 x) w = WithLp.toLp 2 fun m =>
      frameDivergence he m x • w 0 -
        ∑ i : Fin 3, selfDual (fun j l => structureFunction he j l m x) i • w i.succ := by
    refine ext_inner_left ℝ fun a => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h0 : ∀ v : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), v⁆ = 0 := fun v => by simp [Ring.lie_def]
    simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3), deformationPotential_apply_zero,
      deformationPotential_apply_succ, selfDual, Pi.zero_apply, h0, add_zero, sub_zero, zero_sub,
      inner_add_left, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      Fin.sum_univ_three, inner_add_right, add_smul]
    ring
  rw [h]


/-- The algebra of the closedness of self-dual forms without codifferential. -/
private theorem components_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Fin 4 → Fin 3 → V} {v : Fin 3 → V} {c : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hc : ∀ i j k, c j i k = -c i j k)
    (h : ∀ m, ∑ k, (selfDualTwoForm (p k) k m + (∑ j, c j k j) • selfDualTwoForm v k m) +
      ∑ i : Fin 3, selfDual (fun j l => c j l m) i • v i = 0) {T : Fin 4 → Fin 4 → Fin 4 → V}
    (hT : ∀ i j k, T i j k = selfDualTwoForm (p i) j k + selfDualTwoForm (p j) k i +
      selfDualTwoForm (p k) i j - ∑ l, (c i j l • selfDualTwoForm v l k +
        c j k l • selfDualTwoForm v l i + c k i l • selfDualTwoForm v l j)) :
    T 1 2 3 = 0 ∧ T 0 1 2 = 0 ∧ T 0 1 3 = 0 ∧ T 0 2 3 = 0 := by
  have hc0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, selfDual, selfDualTwoForm, hc0, hc 0 1, hc 0 2,
    hc 0 3, hc 1 2, hc 1 3, hc 2 3, Fin.reduceSucc, Fin.reduceAdd, zero_add] at h hT
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨(hT 1 2 3).trans (Eq.trans ?_ (neg_eq_zero.2 h0)), (hT 0 1 2).trans (Eq.trans ?_ h3),
    (hT 0 1 3).trans (Eq.trans ?_ (neg_eq_zero.2 h2)), (hT 0 2 3).trans (Eq.trans ?_ h1)⟩
  · simp only [Matrix.cons_val, hc 1 3]
    module
  · simp only [Matrix.cons_val, hc 0 2]
    module
  · simp only [Matrix.cons_val, hc 0 3]
    module
  · simp only [Matrix.cons_val, hc 0 3]
    module

/-- An alternating form on four indices vanishes if its four components vanish. -/
private theorem eq_zero_of_alternating {T : Fin 4 → Fin 4 → Fin 4 → ℍ[ℝ]}
    (h1 : ∀ i j k, T j i k = -T i j k) (h2 : ∀ i j k, T j k i = T i j k) (h123 : T 1 2 3 = 0)
    (h012 : T 0 1 2 = 0) (h013 : T 0 1 3 = 0) (h023 : T 0 2 3 = 0) (i j k : Fin 4) :
    T i j k = 0 := by
  have h3 : ∀ i k, T i i k = 0 := fun i k => by
    have h3 := eq_neg_iff_add_eq_zero.1 (h1 i i k)
    rw [← two_smul ℝ] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h4 : ∀ i k, T i k k = 0 := fun i k => (h2 i k k).symm.trans (h3 k i)
  have h5 : ∀ i k, T i k i = 0 := fun i k => (h2 i i k).trans (h3 i k)
  have h6 : ∀ {i j k}, T i j k = 0 → T j i k = 0 ∧ T j k i = 0 ∧ T k i j = 0 ∧ T i k j = 0 ∧
      T k j i = 0 := fun {i j k} h => by
    refine ⟨by rw [h1, h, neg_zero], by rw [h2, h], by rw [← h2, h], ?_, ?_⟩
    · rw [← h2, ← h2, h1, h, neg_zero]
    · rw [h1, h2, h, neg_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact h3 _ _ | exact h4 _ _ | exact h5 _ _
    | exact h123 | exact h012 | exact h013 | exact h023
    | exact (h6 h123).1 | exact (h6 h012).1 | exact (h6 h013).1 | exact (h6 h023).1
    | exact (h6 h123).2.1 | exact (h6 h012).2.1 | exact (h6 h013).2.1 | exact (h6 h023).2.1
    | exact (h6 h123).2.2.1 | exact (h6 h012).2.2.1 | exact (h6 h013).2.2.1 | exact (h6 h023).2.2.1
    | exact (h6 h123).2.2.2.1 | exact (h6 h012).2.2.2.1 | exact (h6 h013).2.2.2.1
    | exact (h6 h023).2.2.2.1 | exact (h6 h123).2.2.2.2 | exact (h6 h012).2.2.2.2
    | exact (h6 h013).2.2.2.2 | exact (h6 h023).2.2.2.2

/-- The formal adjoint of the deformation operator of the connection zero. -/
theorem deformationAdjointAt_zero_apply (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x)
    (m : Fin 4) : deformationAdjointAt he 0 w x m = -frameDeriv e m (fun y => w y 0) x -
      (∑ k, (selfDualTwoForm (fun i : Fin 3 => frameDeriv e k (fun y => w y i.succ) x) k m +
        frameDivergence he k x • selfDualTwoForm (fun i => w x i.succ) k m) +
        ∑ i : Fin 3, selfDual (fun j l => structureFunction he j l m x) i • w x i.succ) := by
  have h1 : ∀ k i, frameDeriv e k w x i = frameDeriv e k (fun y => w y i) x := fun k i =>
    (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i) hw).symm
  simp only [deformationAdjointAt, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.neg_apply, sub_apply, PiLp.sub_apply, FunLike.coe_sum, smul_apply, PiLp.smul_apply,
    adjoint_deformationSymbol_apply, adjoint_deformationPotential_zero_apply, h1]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, smul_add, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  module

/-- **Self-dual forms in the kernel of the adjoint** are closed. -/
theorem isClosedTwoForm_selfDualTwoForm (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (h : ∀ x, deformationAdjointAt he 0 w x = 0)
    (h0 : ∀ m x, frameDeriv e m (fun y => w y 0) x = 0) :
    IsClosedTwoForm he fun i l x => selfDualTwoForm (fun k => w x k.succ) i l := by
  have hw' : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w x k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hw
  have hs : ∀ i l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => selfDualTwoForm (fun k : Fin 3 => w x k.succ) i l := fun i l => by
    fin_cases i <;> fin_cases l <;> first
      | exact contMDiff_const | exact hw' 1 | exact hw' 2 | exact hw' 3
      | exact (hw' 1).neg | exact (hw' 2).neg | exact (hw' 3).neg
  have hneg : ∀ (p : Fin 3 → ℍ[ℝ]) i l, selfDualTwoForm p l i = -selfDualTwoForm p i l :=
    fun p i l => by
      fin_cases i <;> fin_cases l <;> simp [selfDualTwoForm]
  refine ⟨hs, fun i l x => hneg _ i l, fun i j k x => sub_eq_zero.1 ?_⟩
  set p : Fin 4 → Fin 3 → ℍ[ℝ] := fun i k => frameDeriv e i (fun y => w y k.succ) x
  set v : Fin 3 → ℍ[ℝ] := fun k => w x k.succ
  have hn : ∀ (i : Fin 4) (f : M → ℍ[ℝ]), frameDeriv e i (fun y => -f y) x = -frameDeriv e i f x :=
    fun i f => DFunLike.congr_fun (mfderiv_neg (I := I) (f := f) (x := x)) (e i x)
  have hd : ∀ i j l, frameDeriv e i (fun y => selfDualTwoForm (fun k : Fin 3 => w y k.succ) j l) x =
      selfDualTwoForm (p i) j l := fun i j l => by
    fin_cases j <;> fin_cases l <;> first
      | exact frameDeriv_fun_const e i 0 x | rfl | exact hn i _
  simp only [hd]
  have h1 := components_eq_zero (p := p) (v := v) (c := fun i j k => structureFunction he i j k x)
    (fun i j k => structureFunction_neg he i j k x) (fun m => by
      have h2 := congrArg (fun v : FormSpace => v m) (h x)
      dsimp only at h2
      rw [deformationAdjointAt_zero_apply he ((hw x).mdifferentiableAt (by simp)), h0, neg_zero,
        zero_sub, PiLp.zero_apply, neg_eq_zero] at h2
      exact h2) (fun i j k => rfl)
  refine eq_zero_of_alternating (T := fun i j k => selfDualTwoForm (p i) j k +
    selfDualTwoForm (p j) k i + selfDualTwoForm (p k) i j -
      ∑ l, (structureFunction he i j l x • selfDualTwoForm v l k +
        structureFunction he j k l x • selfDualTwoForm v l i +
          structureFunction he k i l x • selfDualTwoForm v l j)) (fun i j k => ?_) (fun i j k => ?_)
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 i j k
  · have h2 : ∀ l, structureFunction he j i l x • selfDualTwoForm v l k +
        structureFunction he i k l x • selfDualTwoForm v l j +
          structureFunction he k j l x • selfDualTwoForm v l i =
        -(structureFunction he i j l x • selfDualTwoForm v l k +
          structureFunction he j k l x • selfDualTwoForm v l i +
            structureFunction he k i l x • selfDualTwoForm v l j) := fun l => by
      rw [structureFunction_neg he i j, structureFunction_neg he k i, structureFunction_neg he j k]
      module
    simp only [h2, Finset.sum_neg_distrib, hneg (p i) j k, hneg (p j) k i, hneg (p k) i j]
    abel
  · have h2 : ∀ l, structureFunction he j k l x • selfDualTwoForm v l i +
        structureFunction he k i l x • selfDualTwoForm v l j +
          structureFunction he i j l x • selfDualTwoForm v l k =
        structureFunction he i j l x • selfDualTwoForm v l k +
          structureFunction he j k l x • selfDualTwoForm v l i +
            structureFunction he k i l x • selfDualTwoForm v l j := fun l => by abel
    simp only [h2]
    abel

/-- The formal adjoint on the product with a function. -/
theorem deformationAdjointAt_smul (A : Fin 4 → M → ℍ[ℝ]) {θ : M → ℝ}
    (hθ : MDifferentiableAt I 𝓘(ℝ) θ x) (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) :
    deformationAdjointAt he A (fun y => θ y • w y) x = θ x • deformationAdjointAt he A w x -
      ∑ k, frameDeriv e k θ x • ContinuousLinearMap.adjoint (deformationSymbol k) (w x) := by
  simp only [deformationAdjointAt, frameDeriv_fun_smul e _ hθ hw, map_add, map_smul, smul_add,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, smul_neg, Finset.smul_sum]
  abel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- If the codifferential of a self-dual two-form is the derivative of a function, then it is
zero. -/
theorem frameDeriv_eq_zero_of_adjoint {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hw0 : ∀ x, w x 0 = 0)
    (h : ∀ x, deformationAdjointAt he 0 w x = WithLp.toLp 2 fun m => frameDeriv e m f x)
    (hw2 : MemLp w 2 (frameVolume e)) (hf2 : ∀ m, MemLp (frameDeriv e m f) 2 (frameVolume e))
    {τ : M → ℝ} (hτ : IsExhaustion e τ) (m : Fin 4) (x : M) : frameDeriv e m f x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  set u : M → FormSpace := fun x => WithLp.toLp 2 fun m => frameDeriv e m f x
  have hd : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e k f) := fun k =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hf
  have hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u := (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp (contMDiff_pi_space.2 hd)
  -- the gradient has no curl
  have hD : ∀ x, ∀ i : Fin 3, deformationAt he 0 u x i.succ = 0 := fun x i => by
    rw [deformationAt_eq ((hu x).mdifferentiableAt (by simp))]
    have h1 : ∀ i j, extDeriv he (components u) i j x = 0 := fun i j => by
      have h2 := frameDeriv_frameDeriv_sub he i j hf x
      exact sub_eq_zero.2 h2
    have h0 : ∀ v : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), v⁆ = 0 := fun v => by simp [Ring.lie_def]
    simp [deformation, selfDual, covExtDeriv, h1, h0]
  -- the formula of Green
  have hG : ∀ {θ : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ → ∫ x, θ x * ‖u x‖ ^ 2
      ∂frameVolume e = ∫ x, ∑ k, frameDeriv e k θ x * ⟪deformationSymbol k (u x), w x⟫
        ∂frameVolume e := fun {θ} hθ hc => by
    have hX : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪deformationSymbol l (u x), θ x • w x⟫ := fun l =>
      (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
        (((deformationSymbol l).contMDiff.comp hu).prodMk_space (hθ.smul hw))
    have hXc : ∀ l, HasCompactSupport fun x => ⟪deformationSymbol l (u x), θ x • w x⟫ := fun l =>
      hc.mono fun x hx h0 => hx (by simp only [h0, zero_smul, inner_zero_right])
    have h1 : ∀ x, θ x * ‖u x‖ ^ 2 - ∑ k, frameDeriv e k θ x * ⟪deformationSymbol k (u x), w x⟫ =
        -∑ l, (frameDeriv e l (fun x => ⟪deformationSymbol l (u x), θ x • w x⟫) x +
          frameDivergence he l x • ⟪deformationSymbol l (u x), θ x • w x⟫) := fun x => by
      have h2 := inner_deformationAdjointAt (he := he) (A := 0) (w := fun x => θ x • w x)
        ((hu x).mdifferentiableAt (by simp)) (((hθ.smul hw) x).mdifferentiableAt (by simp))
      have h3 : ⟪deformationAt he 0 u x, θ x • w x⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_succ]
        simp [hw0, hD]
      rw [h3, zero_sub, deformationAdjointAt_smul he 0 ((hθ x).mdifferentiableAt (by simp))
        ((hw x).mdifferentiableAt (by simp)), h, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inner_sum] at h2
      simpa only [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, smul_eq_mul]
        using h2
    have h2 : ∫ x, (θ x * ‖u x‖ ^ 2 - ∑ k, frameDeriv e k θ x * ⟪deformationSymbol k (u x), w x⟫)
        ∂frameVolume e = 0 := by
      simp only [h1]
      rw [integral_neg, integral_finsetSum, Finset.sum_eq_zero, neg_zero]
      · exact fun l _ => integral_frameDeriv_add_frameDivergence_smul he l
          ((hX l).of_le (by simp)) (hXc l)
      · exact fun l _ => integrable_frameDeriv_add_frameDivergence_smul he l
          ((hX l).of_le (by simp)) (hXc l)
    rw [integral_sub, sub_eq_zero] at h2
    · exact h2
    · exact (hθ.continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        hc.mul_right
    · refine integrable_finsetSum _ fun k _ => Continuous.integrable_of_hasCompactSupport
        ((contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hθ).continuous.mul
          (((deformationSymbol k).continuous.comp hu.continuous).inner hw.continuous)) ?_
      exact (hasCompactSupport_frameDeriv e k hc).mul_right
  -- the cut-offs
  obtain ⟨ψ, C, hC, hψ, -, hb, hb', h0, h1⟩ := hτ.exists_cutoffs
  have hu2 : Integrable (fun x => ‖u x‖ ^ 2) (frameVolume e) := by
    simp only [PiLp.norm_sq_eq_of_L2]
    exact integrable_finsetSum _ fun m _ => (hf2 m).integrable_norm_pow two_ne_zero
  have hK : Integrable (fun x => ∑ k, |⟪deformationSymbol k (u x), w x⟫|) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => by
      have h2 : MemLp (fun x => deformationSymbol k (u x)) 2 (frameVolume e) :=
        (deformationSymbol k).comp_memLp'
          ((memLp_two_iff_integrable_sq_norm hu.continuous.aestronglyMeasurable).2 hu2)
      exact (h2.norm.integrable_mul hw2.norm).mono'
        ((((deformationSymbol k).continuous.comp hu.continuous).inner hw.continuous).abs
          |>.aestronglyMeasurable) (ae_of_all _ fun x =>
            (abs_abs _).trans_le (abs_real_inner_le_norm _ _))
  have h2 : Tendsto (fun n => ∫ x, ψ n (τ x) * ‖u x‖ ^ 2 ∂frameVolume e) atTop
      (𝓝 (∫ x, ‖u x‖ ^ 2 ∂frameVolume e)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ 2)
      (fun n => ((hb n).contMDiff.continuous.mul (hu.continuous.norm.pow 2)).aestronglyMeasurable)
      hu2 (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul, norm_pow, norm_norm]
      exact mul_le_of_le_one_left (by positivity) (hb' n x).1
    · obtain ⟨m, hm⟩ := exists_nat_gt (τ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [h1 n _ (hm.le.trans (by exact_mod_cast hn.trans n.le_succ)), one_mul]
  have h3 : Tendsto (fun n => ∫ x, ψ n (τ x) * ‖u x‖ ^ 2 ∂frameVolume e) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => C / (n + 1) * ∫ x, ∑ k,
      |⟪deformationSymbol k (u x), w x⟫| ∂frameVolume e) (fun n => ?_) ?_
    · have h3 := hG (θ := fun x => ψ n (τ x)) (hb n).contMDiff (hτ.hasCompactSupport_comp (h0 n))
      rw [h3, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hK.const_mul _) (ae_of_all _ fun x => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hb' n x).2 k) (abs_nonneg _)
    · rw [← zero_mul (∫ x, ∑ k, |⟪deformationSymbol k (u x), w x⟫| ∂frameVolume e)]
      refine Tendsto.mul_const _ ?_
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have h4 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖u x‖) hu2).1
    (tendsto_nhds_unique h2 h3)
  have := isOpenPosMeasure_frameVolume he
  have h5 := congrFun ((hu.continuous.norm.pow 2).ae_eq_iff_eq _ continuous_const |>.1 h4) x
  have h6 : u x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  exact congrArg (fun v : FormSpace => v m) h6

/-- **The kernel of the formal adjoint vanishes** if there are no square integrable functions which
are locally constant and no self-dual closed forms. -/
theorem eq_zero_of_deformationAdjointAt (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (h : ∀ x, deformationAdjointAt he 0 w x = 0) (hw2 : MemLp w 2 (frameVolume e))
    (hw1 : ∀ k, MemLp (frameDeriv e k w) 2 (frameVolume e)) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (h0 : ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → MemLp f 2 (frameVolume e) →
      (∀ k x, frameDeriv e k f x = 0) → f = 0)
    (h7 : ∀ F : Fin 4 → Fin 4 → M → ℍ[ℝ], IsClosedTwoForm he F → (∀ i l x, ‖F i l x‖ ≤ ‖w x‖) →
      ∫ x, ∑ i : Fin 3, ⟪F 0 i.succ x, F (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0) :
    w = 0 := by
  have hproj : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w x k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hw
  have hle : ∀ k x, ‖w x k‖ ≤ ‖w x‖ := fun k x => PiLp.norm_apply_le (w x) k
  have hk2 : ∀ k, MemLp (fun x => w x k) 2 (frameVolume e) := fun k =>
    hw2.mono (hproj k).continuous.aestronglyMeasurable (ae_of_all _ (hle k))
  set f : M → ℍ[ℝ] := fun x => w x 0
  -- the self-dual part
  set p : M → FormSpace := fun x => WithLp.toLp 2 (Fin.cons 0 fun i => w x i.succ)
  have hp : ContMDiff I 𝓘(ℝ, FormSpace) ∞ p := (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp (contMDiff_pi_space.2
      (Fin.cases contMDiff_const fun i => hproj i.succ))
  have hpf : ∀ x, deformationAdjointAt he 0 p x = WithLp.toLp 2 fun m => frameDeriv e m f x :=
    fun x => by
      ext m : 1
      have h1 := congrArg (fun v : FormSpace => v m) (h x)
      dsimp only at h1
      rw [deformationAdjointAt_zero_apply he ((hw x).mdifferentiableAt (by simp))] at h1
      rw [deformationAdjointAt_zero_apply he ((hp x).mdifferentiableAt (by simp))]
      have h2 : frameDeriv e m (fun y => p y 0) x = 0 := frameDeriv_fun_const e m 0 x
      rw [h2, neg_zero, zero_sub]
      exact neg_eq_iff_eq_neg.2 (sub_eq_zero.1 h1).symm
  have hfd : ∀ m x, frameDeriv e m f x = 0 := frameDeriv_eq_zero_of_adjoint he (hproj 0) hp
    (fun x => rfl) hpf (hw2.mono hp.continuous.aestronglyMeasurable (ae_of_all _ fun x =>
      norm_toLp_cons_zero_le (w x))) (fun m => (hw1 m).mono (contMDiff_frameDeriv
        (contMDiffOn_univ.1 (he.contMDiffOn m)) (hproj 0)).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by
      have h1 : frameDeriv e m f x = frameDeriv e m w x 0 := frameDeriv_clm_apply e m
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) ((hw x).mdifferentiableAt (by simp))
      rw [h1]
      exact PiLp.norm_apply_le (frameDeriv e m w x) 0)) hτ
  have hf : f = 0 := h0 f (hproj 0) (hk2 0) hfd
  have h1 := h7 _ (isClosedTwoForm_selfDualTwoForm he hw h hfd) fun i l x =>
    norm_selfDualTwoForm_le (w x) i l
  simp only [sum_inner_selfDualTwoForm] at h1
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (integrable_finsetSum _ fun i _ => (hk2 _).integrable_norm_pow two_ne_zero)).1 h1
  have := isOpenPosMeasure_frameVolume he
  have hc : Continuous fun x => ∑ i : Fin 3, ‖w x i.succ‖ ^ 2 := continuous_finsetSum _ fun i _ =>
    (hproj i.succ).continuous.norm.pow 2
  have h4 := (hc.ae_eq_iff_eq _ continuous_const).1 h3
  funext x
  ext k : 1
  refine Fin.cases (congrFun hf x) (fun i => ?_) k
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖w x (Fin.succ i)‖).1
    (congrFun h4 x) i (Finset.mem_univ i)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

end FurtherProofs.PropertyP
