/-
Bounded paths of pairs are bounded paths of fields in every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FieldPath
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From paths of pairs to paths of fields

A path of pairs that is smooth on the cylinder and bounded with all derivatives is, for the frame,
a path of smooth fields that is bounded smooth in every order of the scale of the extended
Hessian, and its derivative in every order is the derivative in time.  The derivative exists
weakly by differentiation under the integral sign, which makes every order Lipschitz in time,
so continuous, and so differentiable.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBddPairPath.fieldPath`: the path of fields.
* `FarTopology.InstantonClosed.Cylinder.IsBddPairPath.isBddFieldPath_fieldPath`: it is bounded
  smooth in every order.
* `FarTopology.InstantonClosed.Cylinder.IsBddPairPath.hasDerivAt_fieldPath`: its derivative.
-/

open Set Module MeasureTheory InstantonFloer.Closed SpectralFlow UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

namespace IsBddPairPath

variable {u : PairPath M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The slices are smooth pairs. -/
theorem isSmoothPair (hu : IsBddPairPath e u) (t : ℝ) : IsSmoothPair (u t) :=
  ⟨contMDiff_slice (F := fun t => (u t).1) hu.smooth_fst t, fun x => (hu.re_eq_zero t x).1,
    fun a => ⟨contMDiff_slice (F := fun t => (u t).2 a) (hu.smooth_snd a) t,
      fun x => (hu.re_eq_zero t x).2 a⟩⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The derivative in time is bounded smooth. -/
theorem timeDeriv (hu : IsBddPairPath e u) : IsBddPairPath e (timeDeriv u) where
  smooth_fst := contMDiff_timeDeriv (F := fun t => (u t).1) hu.smooth_fst
  smooth_snd a := contMDiff_timeDeriv (F := fun t => (u t).2 a) (hu.smooth_snd a)
  re_eq_zero t x := by
    have key : ∀ F : ℝ → M → ℍ[ℝ], IsSmoothFamily F → (∀ s, (F s x).re = 0) →
        (deriv (fun s => F s x) t).re = 0 := fun F hF h0 => by
      let L : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ])
      have hL : ∀ q, L q = q.re := fun q => by simp [L, Quaternion.inner_def]
      have hd := L.hasFDerivAt.comp_hasDerivAt t
        (((contDiff_time hF x).differentiable (by simp)).differentiableAt.hasDerivAt)
      have h1 : (L ∘ fun s => F s x) = fun _ => (0 : ℝ) := funext fun s => by simp [hL, h0 s]
      rw [h1, hL] at hd
      exact hd.unique (hasDerivAt_const t 0)
    exact ⟨key (fun s => (u s).1) hu.smooth_fst fun s => (hu.re_eq_zero s x).1,
      fun a => key (fun s => (u s).2 a) (hu.smooth_snd a) fun s => (hu.re_eq_zero s x).2 a⟩
  exists_bound j w := by
    simpa [Function.iterate_succ] using hu.exists_bound (j + 1) w

/-- The path of fields of a path of pairs. -/
def fieldPath (hu : IsBddPairPath e u) (t : ℝ) : PairFields e :=
  ofPair e (u t) (hu.isSmoothPair t)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pairs of the fields are the path. -/
theorem toPair_fieldPath (hu : IsBddPairPath e u) (t : ℝ) : toPair (hu.fieldPath t) = u t :=
  toPair_ofPair _ _

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The derivatives of the field along a word are those of the components. -/
theorem coe_foldr_fieldPath (hu : IsBddPairPath e u) (w : List (Fin 3)) (t : ℝ) (x : M) :
    ((w.foldr (Manifold.frameDeriv e.toFun) ⇑(hu.fieldPath t) x : imaginaryValues) : PairValue) =
      WithLp.toLp 2 ![e.iteratedDeriv w (u t).1 x, e.iteratedDeriv w ((u t).2 0) x,
        e.iteratedDeriv w ((u t).2 1) x, e.iteratedDeriv w ((u t).2 2) x] := by
  suffices h : ∀ (k : Fin 4) (f : M → ℍ[ℝ]),
      (fun x => ((hu.fieldPath t x : imaginaryValues) : PairValue) k) = f →
        ((w.foldr (Manifold.frameDeriv e.toFun) ⇑(hu.fieldPath t) x : imaginaryValues) :
          PairValue) k = e.iteratedDeriv w f x by
    ext k : 1
    fin_cases k
    · exact h 0 _ rfl
    · exact h 1 _ rfl
    · exact h 2 _ rfl
    · exact h 3 _ rfl
  intro k f hf
  induction w generalizing x with
  | nil => exact congrFun hf x
  | cons a v ih =>
    have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞
        (v.foldr (Manifold.frameDeriv e.toFun) ⇑(hu.fieldPath t)) := by
      clear ih
      induction v with
      | nil => exact (hu.fieldPath t).contMDiff
      | cons b v' ih' => exact contMDiff_frameDeriv' e.isFrame b ih'
    have h := Manifold.frameDeriv_clm_apply e.toFun a
      ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL)
      (hsm.mdifferentiableAt (x := x) (by simp))
    refine h.symm.trans ?_
    show Manifold.frameDeriv e.toFun a _ x =
      Manifold.frameDeriv e.toFun a (e.iteratedDeriv v f) x
    congr 1
    exact funext fun y => ih y

omit [T2Space M] in
/-- The jet norms of the fields are bounded uniformly in the time. -/
theorem exists_jetNorm_fieldPath_le (hu : IsBddPairPath e u) (m : ℕ) :
    ∃ C : ℝ, ∀ t, jetNorm e.toFun m ⇑(hu.fieldPath t) ≤ C := by
  suffices h : ∀ (m : ℕ) (w : List (Fin 3)), ∃ C : ℝ, ∀ t,
      jetNorm e.toFun m (w.foldr (Manifold.frameDeriv e.toFun) ⇑(hu.fieldPath t)) ≤ C from
    h m []
  intro m
  have hmean : ∀ w : List (Fin 3), ∃ C : ℝ, ∀ t,
      meanNorm e.toFun (w.foldr (Manifold.frameDeriv e.toFun) ⇑(hu.fieldPath t)) ≤ C := fun w => by
    obtain ⟨C, hC⟩ := hu.exists_bound 0 w
    refine ⟨2 * max C 0 * meanNorm e.toFun fun _ : M => (1 : ℝ), fun t => ?_⟩
    refine meanNorm_le_mul e.isFrame continuous_const (by positivity) fun x => ?_
    rw [norm_one, mul_one, Submodule.coe_norm, coe_foldr_fieldPath]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_four]
    obtain ⟨h1, h2⟩ := hC t x
    have hm := le_max_left C 0
    have e0 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans hm) 2
    have e1 := pow_le_pow_left₀ (norm_nonneg _) ((h2 0).trans hm) 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) ((h2 1).trans hm) 2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) ((h2 2).trans hm) 2
    simp only [Function.iterate_zero, id_eq] at e0 e1 e2 e3 ⊢
    refine le_trans (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) ?_
    exact le_of_eq (by ring)
  induction m with
  | zero => exact hmean
  | succ m ih =>
    intro w
    obtain ⟨C, hC⟩ := hmean w
    choose D hD using fun i : Fin 3 => ih (i :: w)
    exact ⟨C + ∑ i, D i, fun t => add_le_add (hC t) (Finset.sum_le_sum fun i _ => hD i t)⟩

variable {A : Form M} (hA : IsConnection A)

/-- Every order of the path is bounded. -/
theorem exists_norm_embed_le (hu : IsBddPairPath e u) (n : ℕ) :
    ∃ C : ℝ, ∀ t,
      ‖(solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath t)‖ ≤ C := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨B, hB, hle⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD
    (solvableOperator_extendedHessianEnd hA) n
  obtain ⟨C, hC⟩ := hu.exists_jetNorm_fieldPath_le n
  refine ⟨B * C, fun t => ?_⟩
  rw [SolvableOperator.norm_embed]
  exact (hle _).trans (mul_le_mul_of_nonneg_left (hC t) hB)

/-- Tested against a smooth field the path is differentiable in the time. -/
theorem hasDerivAt_inner_fieldPath (hu : IsBddPairPath e u) (φ : PairFields e) (t : ℝ) :
    HasDerivAt (fun s => ⟪hu.fieldPath s, φ⟫) ⟪hu.timeDeriv.fieldPath t, φ⟫ t := by
  simp only [inner_eq_integral_pairInner, toPair_fieldPath]
  obtain ⟨hφ1, -, hφ2⟩ := isSmoothPair_toPair φ
  refine hasDerivAt_integral_family (e := e)
    (f := fun s x => pairInner (u s) (toPair φ) x)
    (f' := fun s x => pairInner (InstantonFloer.Closed.timeDeriv u s) (toPair φ) x)
    (fun s => ?_) ?_ (fun s x => ?_) t
  · exact ((hu.isSmoothPair s).1.continuous.inner hφ1.continuous).add
      (continuous_finsetSum _ fun a _ =>
        ((hu.isSmoothPair s).2.2 a).1.continuous.inner (hφ2 a).1.continuous)
  · exact (hu.timeDeriv.smooth_fst.continuous.inner (hφ1.continuous.comp continuous_snd)).add
      (continuous_finsetSum _ fun a _ =>
        (hu.timeDeriv.smooth_snd a).continuous.inner ((hφ2 a).1.continuous.comp continuous_snd))
  · have hd : ∀ F : ℝ → M → ℍ[ℝ], IsSmoothFamily F → ∀ q : ℍ[ℝ],
        HasDerivAt (fun r => ⟪F r x, q⟫) ⟪deriv (fun r => F r x) s, q⟫ s := fun F hF q => by
      simpa using (((contDiff_time hF x).differentiable (by simp)).differentiableAt.hasDerivAt
        (x := s)).inner ℝ (hasDerivAt_const s q)
    exact (hd (fun r => (u r).1) hu.smooth_fst _).add
      (HasDerivAt.fun_sum fun a _ => hd (fun r => (u r).2 a) (hu.smooth_snd a) _)

/-- In every order the path is tested differentiably by smooth fields. -/
theorem hasDerivAt_inner_embed (hu : IsBddPairPath e u) (n : ℕ) (ψ : PairFields e) (t : ℝ) :
    HasDerivAt
      (fun s => ⟪(solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath s),
        (ψ : Completion (PairFields e))⟫)
      ⟪(solvableOperator_extendedHessianEnd hA).embed n (hu.timeDeriv.fieldPath t),
        (ψ : Completion (PairFields e))⟫ t := by
  simp only [SolvableOperator.embed_apply, Completion.inner_coe,
    SolvableOperator.inner_shiftEquiv_pow]
  exact hu.hasDerivAt_inner_fieldPath _ t

/-- Every order of the path is continuous. -/
theorem continuous_embed_fieldPath (hu : IsBddPairPath e u) (n : ℕ) :
    Continuous fun t => (solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath t) := by
  obtain ⟨C, hC⟩ := hu.timeDeriv.exists_norm_embed_le hA n
  set v := fun t => (solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath t) with hv
  refine (LipschitzWith.of_dist_le_mul (K := ⟨max C 0, le_max_right _ _⟩) fun s t => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  show ‖v s - v t‖ ≤ max C 0 * |s - t|
  have key : ∀ y : Completion (PairFields e),
      |⟪v s - v t, y⟫| ≤ max C 0 * |s - t| * ‖y‖ := fun y => by
    induction y using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih ψ =>
      rw [inner_sub_left, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
        (f := fun r => ⟪v r, (ψ : Completion (PairFields e))⟫)
        (fun r _ => (hu.hasDerivAt_inner_embed hA n ψ r).hasDerivWithinAt)
        (C := max C 0 * ‖(ψ : Completion (PairFields e))‖) (fun r _ => ?_) convex_univ
        (mem_univ t) (mem_univ s)).trans_eq (by rw [Real.norm_eq_abs]; ring)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hC r).trans (le_max_left _ _)) (norm_nonneg _))
  have h := key (v s - v t)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h
  rcases (norm_nonneg (v s - v t)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h h0

/-- **The derivative of every order is the derivative in time.** -/
theorem hasDerivAt_fieldPath (hu : IsBddPairPath e u) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath s))
      ((solvableOperator_extendedHessianEnd hA).embed n (hu.timeDeriv.fieldPath t)) t := by
  set v := fun s => (solvableOperator_extendedHessianEnd hA).embed n (hu.fieldPath s)
  set g := fun s => (solvableOperator_extendedHessianEnd hA).embed n (hu.timeDeriv.fieldPath s)
  have hg : Continuous g := hu.timeDeriv.continuous_embed_fieldPath hA n
  set V := fun s => v 0 + ∫ r in (0 : ℝ)..s, g r
  have hVd : ∀ s, HasDerivAt V (g s) s := fun s =>
    ((hg.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  suffices heq : v = V by
    rw [heq]; exact hVd t
  refine funext fun s => sub_eq_zero.1 ?_
  refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun ψ => ?_
  have hd : ∀ r, HasDerivAt (fun r => ⟪v r - V r, (ψ : Completion (PairFields e))⟫) 0 r :=
    fun r => by
    simp only [inner_sub_left]
    exact ((hu.hasDerivAt_inner_embed hA n ψ r).sub ((hVd r).inner ℝ (hasDerivAt_const r _)))
      |>.congr_deriv (by simp [g])
  have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
  simpa [V] using this

/-- **The bridge.**  The path of fields is bounded smooth in every order. -/
theorem isBddFieldPath_fieldPath (hu : IsBddPairPath e u) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA) hu.fieldPath := fun n j => by
  induction j generalizing u with
  | zero => exact ⟨hu.continuous_embed_fieldPath hA n, hu.exists_norm_embed_le hA n⟩
  | succ j ih =>
    exact ⟨hu.exists_norm_embed_le hA n, _, hu.hasDerivAt_fieldPath hA n, ih hu.timeDeriv⟩

end IsBddPairPath

end FarTopology.InstantonClosed.Cylinder

end
