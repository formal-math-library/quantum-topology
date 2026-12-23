/-
One step of Newton's method for critical points of a perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable

/-!
# Newton's method for critical connections

Let the extended Hessian at a connection `A` be bounded below and let the gradient at `A` be at most
`m`.  The Hessian carries some pair of a section and a one-form to the gradient, with the sign
changed.  The one-form moves `A` to a connection at which the gradient is at most a constant times
`m²`, because the gradient has no covariant divergence.

## Main definition

* `FurtherProofs.Orbifold.formPair`: a one-form as a pair.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isConnectionPath_gradient`: gradients along a path.
* `FurtherProofs.Orbifold.SliceTerm.divergence_hessian_formPair`: the divergence of the
  derivative of the gradient.
* `FurtherProofs.Orbifold.SliceTerm.exists_norm_gradient_add_le`: the gradient is linear up
  to the second order.
* `FurtherProofs.Orbifold.SliceTerm.exists_gradient_add_le`: the step.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (pathForm)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- A one-form as a pair. -/
def formPair {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) :
    SmoothSection F.imaginaryPairs :=
  .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2 (0, a x), zero_mem _, ha.2 x⟩)
    (QuaternionBundle.isSmooth_imaginaryPairs.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩)

namespace SliceTerm

variable (S : SliceTerm F)

/-- The gradients along a path of connections are a path of one-forms. -/
theorem isConnectionPath_gradient {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) : F.IsConnectionPath fun t => S.gradient (A t) where
  isSmooth := by
    have hB := hA.isConnection_pathForm
    have h1 := F.cylinder.isSmooth_selfDualCurvature hB.1
    have h2 : F.cylinder.forms.IsSmooth _ := (F.toMetricBundle.cylinder_values) ▸ h1
    have h3 := ((MetricBundle.isSmooth_forms_cylinder_iff.1 h2).2.sub
      hB.isSmooth_curvature_cylinder_zero).add (S.isConnectionPath hA).isSmooth
    convert h3 using 2 with p
    refine PiLp.ext fun i => congrArg (· + S.toFun (A p.1) p.2 i) ?_
    have h4 : F.cylinder.curvature (pathForm A) (i + 1).succ (i + 2).succ p =
        F.curvature (A p.1) (i + 1) (i + 2) p.2 :=
      QuaternionBundle.curvature_cylinder_succ (hB.1.isDiffAt p) _ _
    exact h4.symm.trans (add_sub_cancel_left _ _).symm
  re_eq_zero t := (S.isConnection_gradient (hA.isConnection t)).2

variable [T2Space N] [CompactSpace N] {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [T2Space N] in
/-- The first part of the extended Hessian on a one-form. -/
theorem hessian_formPair_fst (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    (S.hessian hA (formPair ha) x).1.fst = F.divergence a x + ∑ i, ⁅A x i, a x i⁆ :=
  (add_zero _).trans (QuaternionBundle.hessian_fst hA.1 (formPair ha) x)

omit [T2Space N] in
/-- The second part of the extended Hessian on a one-form. -/
theorem hessian_formPair_snd (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) (i : Fin 3) :
    (S.hessian hA (formPair ha) x).1.snd i =
      F.covExtDeriv A a (i + 1) (i + 2) x + S.deriv A a x i := by
  refine congrArg (· + S.deriv A a x i)
    ((QuaternionBundle.hessian_snd hA.1 (formPair ha) x i).trans (sub_eq_self.2 ?_))
  have h : F.deriv i (fun _ => 0) x = 0 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
    (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
  show F.deriv i (fun _ => 0) x + ⁅A x i, (0 : ℍ[ℝ])⁆ = 0
  rw [h, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero]

omit [T2Space N] in
/-- The gradient along a line. -/
theorem hasDerivAt_gradient_line (hA : F.IsConnection A) (ha : F.IsConnection a) (t : ℝ) (x : N) :
    HasDerivAt (fun s : ℝ => S.gradient (A + s • a) x)
      (S.hessian ((hA.line ha).isConnection t) (formPair ha) x).1.snd t := by
  have h1 := S.hasDerivAt_gradient (hA.line ha) t x
  have h2 : (fun y => _root_.deriv (fun s : ℝ => (A + s • a) y) t) = a := funext fun y => by
    have h2 : HasDerivAt (fun s : ℝ => (A + s • a) y) (a y) t := by
      simpa using ((hasDerivAt_id t).smul_const (a y)).const_add (A y)
    exact h2.deriv
  rw [h2] at h1
  exact h1.congr_deriv (PiLp.ext fun i => (S.hessian_formPair_snd _ ha x i).symm)

/-- **The derivative of the gradient** has the covariant divergence that the gauge group imposes. -/
theorem divergence_hessian_formPair (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    F.divergence (fun y => (S.hessian hA (formPair ha) y).1.snd) x +
      ∑ i, ⁅A x i, (S.hessian hA (formPair ha) x).1.snd i⁆ = -∑ i, ⁅a x i, S.gradient A x i⁆ := by
  set L := fun y => (S.hessian hA (formPair ha) y).1.snd
  have h1 (y : N) : HasDerivAt (fun s : ℝ => S.gradient (A + s • a) y) (L y) 0 := by
    simpa only [zero_smul, add_zero] using S.hasDerivAt_gradient_line hA ha 0 y
  have h2 (i : Fin 3) : HasDerivAt (fun s : ℝ => F.forms.deriv i (S.gradient (A + s • a)) x i)
      (F.forms.deriv i L x i) 0 := by
    have h := (S.isConnectionPath_gradient (hA.line ha)).isSmooth.hasDerivAt_deriv i 0 x
    simp only [(h1 _).deriv] at h
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt 0 h
  have h3 (i : Fin 3) : HasDerivAt (fun s : ℝ => ⁅(A + s • a) x i, S.gradient (A + s • a) x i⁆)
      (⁅a x i, S.gradient A x i⁆ + ⁅A x i, L x i⁆) 0 := by
    have h4 : HasDerivAt (fun s : ℝ => (A + s • a) x i) (a x i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a x i)).const_add (A x i)
    have h5 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt 0 (h1 x)
    refine ((h4.mul h5).sub (h5.mul h4)).congr_deriv ?_
    simp only [Function.comp_apply, zero_smul, add_zero, PiLp.proj_apply, Ring.lie_def]
    abel
  have h4 := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h2 i).add
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h3 i)
  have h5 := h4.unique ((hasDerivAt_const 0 (0 : ℍ[ℝ])).congr_of_eventuallyEq
    (.of_forall fun s => S.divergence_gradient ((hA.line ha).isConnection s) x))
  rw [Finset.sum_add_distrib, add_left_comm] at h5
  exact eq_neg_of_add_eq_zero_right h5

omit [T2Space N] in
/-- **The gradient is linear up to the second order.** -/
theorem exists_norm_gradient_add_le : ∃ C : ℝ, 0 < C ∧ ∀ (A a) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (m : ℝ), (∀ x, ‖a x‖ ≤ m) → ∀ x,
      ‖S.gradient (A + a) x - S.gradient A x - (S.hessian hA (formPair ha) x).1.snd‖ ≤
        C * m ^ 2 := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_hessian_sub_apply_le
  refine ⟨C, hC, fun A a hA ha m hm x => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x)
  have h1 (t : ℝ) : HasDerivAt
      (fun s : ℝ => S.gradient (A + s • a) x - s • (S.hessian hA (formPair ha) x).1.snd)
      ((S.hessian ((hA.line ha).isConnection t) (formPair ha) - S.hessian hA (formPair ha)) x).1.snd
      t := by
    refine ((S.hasDerivAt_gradient_line hA ha t x).fun_sub
      ((hasDerivAt_id t).smul_const (S.hessian hA (formPair ha) x).1.snd)).congr_deriv ?_
    rw [one_smul]
    rfl
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C * m ^ 2)
    (fun t _ => (h1 t).hasDerivWithinAt) fun t ht => ?_
  · simpa [sub_right_comm] using h2
  · refine (WithLp.norm_snd_le _ _).trans ((h _ _ _ hA m m (fun y => ?_) _ (fun y => ?_) x).trans_eq
      (by ring))
    · rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (hm y)
    · exact (WithLp.norm_toLp_snd 2 _ _ _).trans_le (hm y)

/-- **A step of Newton's method** where the extended Hessian is bounded below. -/
theorem exists_gradient_add_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ A (hA : F.IsConnection A) (m : ℝ), m ≤ δ → (∀ x, ‖S.gradient A x‖ ≤ m) →
      (∀ u, c * ‖u‖ ≤ ‖S.hessian hA u‖) → ∃ a, F.IsConnection a ∧ (∀ x, ‖a x‖ ≤ C * m) ∧
        ∀ x, ‖S.gradient (A + a) x‖ ≤ C * m ^ 2 := by
  obtain ⟨C, hC, hsup⟩ := S.exists_norm_le_of_hessian hδ.le hc
  obtain ⟨D, hD, hquad⟩ := S.exists_norm_gradient_add_le
  refine ⟨C + (8 + D) * C ^ 2, by positivity, fun A hA m hmδ hm hgap => ?_⟩
  have hlie (p q : ℍ[ℝ]) : ‖⁅p, q⁆‖ ≤ 2 * (‖p‖ * ‖q‖) := by
    rw [Ring.lie_def, two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, mul_comm ‖q‖])
  set v := S.gradient A
  have hv : F.IsConnection v := S.isConnection_gradient hA
  obtain ⟨u, hu⟩ := ((solvableOperator_hessian (S := S) hA).exists_gap fun u hu => by
    have h := hgap u
    rw [hu, norm_zero] at h
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hc)).1 (-formPair hv)
  set ξ : N → ℍ[ℝ] := fun y => (u y).1.fst
  set a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun y => (u y).1.snd
  have ha : F.IsConnection a := isConnection_snd u
  have hξ : F.IsSmooth ξ := (QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1
  have hd : F.IsConnection (F.covForm A ξ) := hA.covForm hξ fun x => (u x).2.1
  have h1 := hsup A hA (fun x => (hm x).trans hmδ) hgap u m fun x => by
    rw [hu]
    exact (norm_neg _).trans_le ((WithLp.norm_toLp_snd 2 _ _ _).trans_le (hm x))
  have hsmall (x : N) : ‖a x‖ ≤ C * m := (WithLp.norm_snd_le _ (u x).1).trans (h1 x)
  have h2 (x : N) : F.covForm A ξ x = (S.hessian hA (formPair ha) x).1.snd + v x := by
    refine PiLp.ext fun i => ?_
    have e : (F.hessian hA.1 u x).1.snd i + S.deriv A a x i = -v x i :=
      congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.snd i) hu
    rw [QuaternionBundle.hessian_snd] at e
    rw [PiLp.add_apply, hessian_formPair_snd]
    linear_combination (norm := module) -e
  have h3 (x : N) : ‖S.hessian hA (formPair hd) x‖ ≤ 8 * C * m ^ 2 := by
    have h4 : (S.hessian hA (formPair hd) x).1.fst = -∑ i, ⁅a x i, v x i⁆ := by
      have h5 := congrArg₂ (· + ·) (S.divergence_hessian_formPair hA ha x)
        (S.divergence_gradient hA x)
      have h6 (i : Fin 3) := MetricBundle.deriv_add (F := F.forms) (i := i)
        ((isConnection_snd (S.hessian hA (formPair ha))).1.isDiffAt x) (hv.1.isDiffAt x)
      rw [hessian_formPair_fst, ← add_zero (-∑ i, ⁅a x i, v x i⁆), ← h5, h2,
        show F.covForm A ξ = fun y => _ from funext h2]
      simp only [MetricBundle.divergence, h6, PiLp.add_apply, Finset.sum_add_distrib, Ring.lie_def,
        mul_add, add_mul, add_sub_add_comm]
      abel
    have h5 (i : Fin 3) : (S.hessian hA (formPair hd) x).1.snd i = ⁅v x i, ξ x⁆ := by
      rw [hessian_formPair_snd, QuaternionBundle.covExtDeriv_covForm (hA.1.isDiffAt x)
        (hξ.isSmoothAt x), S.deriv_covForm hA hξ (fun x => (u x).2.1), Ring.lie_def, Ring.lie_def,
        Ring.lie_def, ← add_sub_add_comm, ← add_mul, ← mul_add]
      rfl
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x)
    have h6 : ‖(S.hessian hA (formPair hd) x).1.fst‖ ≤ 6 * (C * m * m) := by
      rw [h4, norm_neg]
      refine (norm_sum_le_of_le _ fun i _ => (hlie _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul ((PiLp.norm_apply_le _ i).trans (hsmall x))
          ((PiLp.norm_apply_le _ i).trans (hm x)) (norm_nonneg _) (by positivity))
            zero_le_two)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h7 : ‖(S.hessian hA (formPair hd) x).1.snd‖ ≤ 2 * (m * (C * m)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h8 : ‖v x‖ ^ 2 * ‖ξ x‖ ^ 2 ≤ m ^ 2 * (C * m) ^ 2 := by
        gcongr
        exacts [hm x, (WithLp.norm_fst_le _ (u x).1).trans (h1 x)]
      rw [PiLp.norm_sq_eq_of_L2] at h8 ⊢
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
        (by ring))
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h5]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hlie _ _) 2).trans_eq (by ring)
    have h8 : (S.hessian hA (formPair hd) x).1 =
        WithLp.toLp 2 ((S.hessian hA (formPair hd) x).1.fst, 0) +
          WithLp.toLp 2 (0, (S.hessian hA (formPair hd) x).1.snd) :=
      WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
    refine (congrArg norm h8).trans_le ((norm_add_le _ _).trans ?_)
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
    exact (add_le_add h6 h7).trans_eq (by ring)
  have h4 := hsup A hA (fun x => (hm x).trans hmδ) hgap _ _ h3
  refine ⟨a, ha, fun x => ?_, fun x => ?_⟩
  · have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x)
    refine (hsmall x).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h5 : S.gradient (A + a) x = S.gradient (A + a) x - v x -
        (S.hessian hA (formPair ha) x).1.snd + F.covForm A ξ x := by
      rw [h2]
      abel
    have h6 : ‖F.covForm A ξ x‖ ≤ C * (8 * C * m ^ 2) :=
      (WithLp.norm_toLp_snd 2 _ _ _).symm.trans_le (h4 x)
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add (hquad A a hA ha _ hsmall x) h6).trans ?_)
    have h7 : 0 ≤ C * m ^ 2 := by positivity
    linarith

end SliceTerm

end FurtherProofs.Orbifold
