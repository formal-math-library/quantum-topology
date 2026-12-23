/-
The derivatives of all orders of one gradient in the orders of the scale of a connection.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.LineDerivatives
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily
import Canon.Lemmas.SpectralFlow.RegularScale.Completion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The derivatives of one gradient in the orders of the scale

Around a connection `A₀` one gradient is, point by point, a smooth function on finite families of
fields.  Its derivatives of all orders are combinations of derivatives along lines, so they are
smooth imaginary forms, bounded in every order `n ≥ 2` of the scale by multiples of the weight on
bounded sets of fields.  They are differentiable along lines in every order: tested against a
smooth field they are differentiable by differentiation under the integral sign, and the bound on
the second derivative makes the remainder of the first order quadratic, uniformly in the sequence.

## Main results

* `FarTopology.InstantonClosed.exists_derivatives_grad`: the derivatives.
* `FarTopology.InstantonClosed.exists_norm_embed_derivAlong_grad_le`: the bound.
* `FarTopology.InstantonClosed.norm_sub_sub_smul_le_of_weak`: a quadratic remainder from a weak
  second derivative.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A curve with two weak derivatives, the second one bounded, has a quadratic remainder of the
first order. -/
theorem norm_sub_sub_smul_le_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Dense D) {v v₁ v₂ : ℝ → H} {C : ℝ}
    (h₁ : ∀ z ∈ D, ∀ t, HasDerivAt (fun s => ⟪v s, z⟫) ⟪v₁ t, z⟫ t)
    (h₂ : ∀ z ∈ D, ∀ t, HasDerivAt (fun s => ⟪v₁ s, z⟫) ⟪v₂ t, z⟫ t)
    (hC : ∀ t, |t| ≤ 1 → ‖v₂ t‖ ≤ C) {s : ℝ} (hs : |s| ≤ 1) :
    ‖v s - v 0 - s • v₁ 0‖ ≤ C * s ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hseg : ∀ t ∈ uIcc (0 : ℝ) s, |t| ≤ |s| := fun t ht => by
    simpa using abs_sub_left_of_mem_uIcc ht
  have key : ∀ z ∈ D, |⟪v s - v 0 - s • v₁ 0, z⟫| ≤ C * s ^ 2 * ‖z‖ := by
    intro z hz
    have hlip : ∀ t ∈ uIcc (0 : ℝ) s, ‖⟪v₁ t, z⟫ - ⟪v₁ 0, z⟫‖ ≤ C * |s| * ‖z‖ := by
      intro t ht
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => ⟪v₁ r, z⟫)
        (f' := fun r => ⟪v₂ r, z⟫) (C := C * ‖z‖) (fun r _ => (h₂ z hz r).hasDerivWithinAt)
        (fun r hr => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC r ((hseg r hr).trans hs)) (norm_nonneg z)))
        (convex_uIcc 0 s) left_mem_uIcc ht
      refine h.trans ?_
      rw [sub_zero, Real.norm_eq_abs, mul_right_comm C |s|]
      exact mul_le_mul_of_nonneg_left (hseg t ht) (by positivity)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => ⟪v t, z⟫ - t * ⟪v₁ 0, z⟫) (f' := fun t => ⟪v₁ t, z⟫ - ⟪v₁ 0, z⟫)
      (fun t _ => by
        simpa using ((h₁ z hz t).fun_sub
          ((hasDerivAt_id' t).mul_const ⟪v₁ 0, z⟫)).hasDerivWithinAt)
      hlip (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
    simp only [zero_mul, sub_zero, Real.norm_eq_abs] at h
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    refine le_trans (le_of_eq (congrArg _ (by ring))) (h.trans_eq ?_)
    rw [mul_right_comm (C * |s|), mul_assoc C, abs_mul_abs_self, sq]
  set r := v s - v 0 - s • v₁ 0
  have hall : ∀ z, |⟪r, z⟫| ≤ C * s ^ 2 * ‖z‖ := fun z =>
    (closure_minimal (t := {z | |⟪r, z⟫| ≤ C * s ^ 2 * ‖z‖}) key (isClosed_le
      ((continuous_const.inner continuous_id).abs) (continuous_const.mul continuous_norm))
        (hD z) :)
  have h := (le_abs_self _).trans (hall r)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg r, mul_nonneg hC0 (sq_nonneg s)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  {A₀ : Form M} (hA₀ : IsConnection A₀)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The form of a field is a connection. -/
theorem isConnection_snd_toPair (u : PairFields e) : IsConnection (toPair u).2 :=
  (isSmoothPair_toPair u).2.2

include hA₀ in
omit [MeasurableSpace M] [BorelSpace M] in
/-- The connection of a field around `A₀`. -/
theorem isConnection_add_snd_toPair (u : PairFields e) : IsConnection (A₀ + (toPair u).2) :=
  hA₀.add (isConnection_snd_toPair u)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A sum of connections is a connection. -/
theorem isConnection_sum {κ : Type*} (s : Finset κ) {A : κ → Form M}
    (hA : ∀ k ∈ s, IsConnection (A k)) : IsConnection (∑ k ∈ s, A k) := by
  classical
  induction s using Finset.induction with
  | empty => exact fun a => ⟨contMDiff_const (c := (0 : ℍ[ℝ])), fun _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hA k (Finset.mem_insert_self k s)).add
      (ih fun l hl => hA l (Finset.mem_insert_of_mem hl))

/-- A derivative along a line of one gradient is a smooth imaginary form. -/
theorem isConnection_derivAlong_grad_pow (i j : ℕ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : IsConnection (derivAlong (P.grad i) j A b) := by
  have := P.compactSpace
  refine fun a => ⟨contMDiff_slice
    (contMDiff_iteratedDeriv_time (isSmoothFamily_grad_line P i hA hb a) j) 0, fun x => ?_⟩
  let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hs := ((P.smooth_along i A b hA hb).2 a x).of_le (m := (j : WithTop ℕ∞))
    (by exact_mod_cast le_top)
  have h := congrArg (fun L => L fun _ : Fin j => (1 : ℝ))
    (re.iteratedFDeriv_comp_left hs.contDiffAt (x := (0 : ℝ)) le_rfl)
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at h
  show re (_root_.iteratedDeriv j (fun s : ℝ => P.grad i (A + s • b) a x) 0) = 0
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h,
    show (re ∘ fun s : ℝ => P.grad i (A + s • b) a x) = fun _ => (0 : ℝ) from
      funext fun s => ((P.isGradient i _ (hA.add (hb.smul s))).1 a).2 x]
  rcases j with _ | j <;> simp

include hA₀ in
/-- **The derivatives of one gradient** around a connection: symmetric multilinear maps of
fields into forms, each the derivative along lines of the one before, with the derivatives along
lines on the diagonal. -/
theorem exists_derivatives_grad (i : ℕ) :
    ∃ D : ∀ j, PairFields e → MultilinearMap ℝ (fun _ : Fin j => PairFields e) (Form M),
      (∀ u m, D 0 u m = P.grad i (A₀ + (toPair u).2)) ∧
      (∀ j (u h : PairFields e) m a x, HasDerivAt (fun s : ℝ => D j (u + s • h) m a x)
        (D (j + 1) u (Fin.cons h m) a x) 0) ∧
      (∀ j (u : PairFields e) (σ : Equiv.Perm (Fin j)) m, D j u (fun k => m (σ k)) = D j u m) ∧
      (∀ j (u b : PairFields e), D j u (fun _ => b) =
        derivAlong (P.grad i) j (A₀ + (toPair u).2) (toPair b).2) ∧
      ∀ j (u : PairFields e) m, IsConnection (D j u m) := by
  have hfam : ∀ (a : Fin 3) (x : M) (N : ℕ) (u : PairFields e) (b : Fin N → PairFields e),
      ContDiff ℝ ∞ fun s : Fin N → ℝ =>
        P.grad i (A₀ + (toPair (u + ∑ k, s k • b k)).2) a x := by
    intro a x N u b
    have h := ((P.smooth i N _ (fun k => (toPair (b k)).2) (isConnection_add_snd_toPair hA₀ u)
      fun k => isConnection_snd_toPair (b k)).2 a).comp
      ((contMDiff_id (I := 𝓘(ℝ, Fin N → ℝ)) (M := Fin N → ℝ)).prodMk
        (contMDiff_const (c := x)))
    simpa [Function.comp_def, Prod.snd_add, Prod.snd_sum, add_assoc] using h.contDiff
  choose d h0 hd hsymm hdiag using fun (a : Fin 3) (x : M) =>
    exists_derivatives_of_smooth_families
      (f := fun u : PairFields e => P.grad i (A₀ + (toPair u).2) a x) (hfam a x)
  let D : ∀ j, PairFields e → MultilinearMap ℝ (fun _ : Fin j => PairFields e) (Form M) :=
    fun j u => MultilinearMap.pi fun a => MultilinearMap.pi fun x => d a x j u
  have hdiag' : ∀ j (u b : PairFields e), D j u (fun _ => b) =
      derivAlong (P.grad i) j (A₀ + (toPair u).2) (toPair b).2 := fun j u b => by
    funext a x
    refine (hdiag a x j u b).trans ?_
    simp only [derivAlong, map_add, map_smul, Prod.snd_add, Prod.smul_snd, add_assoc]
  refine ⟨D, fun u m => funext fun a => funext fun x => h0 a x u m,
    fun j u h m a x => hd a x j u h m,
    fun j u σ m => funext fun a => funext fun x => hsymm a x j u σ m, hdiag', fun j u m => ?_⟩
  have hsum : IsConnection ((j.factorial : ℝ) • D j u m) := by
    rw [factorial_smul_eq_sum_diagonal (D j u)
      (fun σ m => funext fun a => funext fun x => hsymm a x j u σ m) m]
    exact isConnection_sum _ fun S _ => ((hdiag' j u _).symm ▸
      isConnection_derivAlong_grad_pow P i j (isConnection_add_snd_toPair hA₀ u)
        (isConnection_snd_toPair _)).smul _
  have h0' : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  simpa only [smul_smul, inv_mul_cancel₀ h0', one_smul] using hsum.smul (j.factorial : ℝ)⁻¹

/-- A derivative along a line is homogeneous in the direction, of the degree of its order. -/
theorem derivAlong_grad_pow_smul (i j : ℕ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (c : ℝ) :
    derivAlong (P.grad i) j A (c • b) = c ^ j • derivAlong (P.grad i) j A b := by
  funext a x
  have h := congrFun (iteratedDeriv_comp_const_smul (n := j)
    (((P.smooth_along i A b hA hb).2 a x).of_le (by exact_mod_cast le_top)) c) 0
  simpa [derivAlong, smul_smul, mul_comm] using h

/-- The derivatives along lines of the gradients are bounded in sup norm by the weights, for
fixed directions uniformly in the connection. -/
theorem exists_norm_derivAlong_grad_le (i j : ℕ) {b : Form M} (hb : IsConnection b) :
    ∃ C, 0 ≤ C ∧ ∀ A, IsConnection A → ∀ a x, ‖derivAlong (P.grad i) j A b a x‖ ≤ C := by
  have := P.compactSpace
  obtain ⟨K, hK⟩ := P.bound_grad j
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  have hc : (0 : ℝ) < R + 1 := by linarith
  refine ⟨(R + 1) ^ j * |K * P.weight i|, by positivity, fun A hA a x => ?_⟩
  have h1 : HasCBound e 0 1 ((R + 1)⁻¹ • b) := fun w hw a y => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    show ‖(R + 1)⁻¹ • b a y‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]
    linarith [hbR a y]
  have h : ‖derivAlong (P.grad i) j A ((R + 1)⁻¹ • b) a x‖ ≤ K * P.weight i :=
    hK i A _ hA (hb.smul _) h1 [] le_rfl a x
  rw [derivAlong_grad_pow_smul P i j hA hb, Pi.smul_apply, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.2 hc), inv_pow, inv_mul_le_iff₀ (by positivity)]
    at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

variable [CompactSpace M] [T2Space M]

include hA₀ in
/-- **The derivatives of the gradients are bounded in every order of at least two** by multiples
of the weights, on bounded sets of fields. -/
theorem exists_norm_embed_derivAlong_grad_le {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (i : ℕ) (u b : PairFields e),
      ‖(solvableOperator_extendedHessianEnd (e := e) hA₀).embed n u‖ ≤ R →
      ‖(solvableOperator_extendedHessianEnd (e := e) hA₀).embed n b‖ ≤ 1 →
      ‖(solvableOperator_extendedHessianEnd (e := e) hA₀).embed n
        (formField e (derivAlong (P.grad i) j (A₀ + (toPair u).2) (toPair b).2)
          (isConnection_derivAlong_grad_pow P i j (isConnection_add_snd_toPair hA₀ u)
            (isConnection_snd_toPair b)))‖ ≤ C * P.weight i := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA₀
  obtain ⟨α, hα, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT n
  obtain ⟨β, hβ, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT n
  obtain ⟨C₁, hC₁, hform⟩ := exists_jetNorm_formField_le (e := e) n
  obtain ⟨C₂, hC₂, hsob⟩ := exists_sobolevNorm_le_jetNorm (e := e) n
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev j n 2 le_rfl (by omega)
  set c := C₂ * α + 1
  have hc : 0 < c := by positivity
  set S := C₂ * (jetNorm e.toFun n ⇑(formField e A₀ hA₀) +
    C₁ * (C₂ * (α * |R|)))
  have hS : 0 ≤ S := mul_nonneg hC₂ (add_nonneg (jetNorm_nonneg _ _) (by positivity))
  refine ⟨β * C₁ * (c ^ j * (|K| * (1 + S) ^ n)), by positivity, fun i u b hu hb => ?_⟩
  rw [SpectralFlow.SolvableOperator.norm_embed] at hu hb ⊢
  have hwb : sobolevNorm e n 2 (toPair b).2 ≤ c := ((hsob b).trans
    (mul_le_mul_of_nonneg_left ((hle b).trans (mul_le_of_le_one_right hα hb)) hC₂)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hwu : sobolevNorm e n 2 (A₀ + (toPair u).2) ≤ S := by
    have hA := isConnection_add_snd_toPair hA₀ u
    rw [show A₀ + (toPair u).2 = (toPair (formField e _ hA)).2 from
      (congrArg Prod.snd (toPair_ofPair (e := e) ((0 : M → ℍ[ℝ]), A₀ + (toPair u).2)
        ⟨contMDiff_const, fun _ => by simp, hA⟩)).symm]
    refine (hsob _).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    have hsplit : formField e _ hA =
        formField e A₀ hA₀ + formField e (toPair u).2 (isConnection_snd_toPair u) :=
      toPair_injective (by
        rw [map_add]
        refine (toPair_ofPair _ _).trans (Eq.symm ?_)
        exact (congrArg₂ (· + ·) (toPair_ofPair _ _) (toPair_ofPair _ _)).trans
          (Prod.ext (by simp) rfl))
    rw [hsplit, FrameFields.coe_add]
    refine (jetNorm_add_le e.isFrame n (FrameFields.contMDiff _)
      (FrameFields.contMDiff _)).trans (add_le_add le_rfl ((hform _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left ((hsob u).trans (mul_le_mul_of_nonneg_left
      ((hle u).trans (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self R)) hα)) hC₂)) hC₁
  have hA := isConnection_add_snd_toPair hA₀ u
  have hw := isConnection_snd_toPair b
  have hunit : sobolevNorm e n ((2 : ℕ) : ℝ) (c⁻¹ • (toPair b).2) ≤ 1 := by
    rw [Nat.cast_ofNat, sobolevNorm_const_smul n two_pos _ hw, abs_of_pos (inv_pos.2 hc),
      inv_mul_le_iff₀ hc, mul_one]
    exact hwb
  have h := hK i _ _ hA (hw.smul c⁻¹) hunit
  rw [Nat.cast_ofNat, derivAlong_grad_pow_smul P i j hA hw,
    sobolevNorm_const_smul n two_pos _ (isConnection_derivAlong_grad_pow P i j hA hw),
    abs_pow, abs_of_pos (inv_pos.2 hc), inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  have hT0 := sobolevNorm_two_nonneg (e := e) n (A₀ + (toPair u).2)
  have hKS : K * P.weight i * (1 + sobolevNorm e n 2 (A₀ + (toPair u).2)) ^ n ≤
      |K| * P.weight i * (1 + S) ^ n :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le)
      (pow_le_pow_left₀ (by linarith) (by linarith) n) (by positivity)
      (mul_nonneg (abs_nonneg _) (P.weight_pos i).le)
  refine ((hge _).trans (mul_le_mul_of_nonneg_left ((hform _ _).trans
    (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hKS (by positivity))) hC₁))
      hβ)).trans_eq (by ring)

end FarTopology.InstantonClosed
