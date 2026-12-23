/-
Self-dual forms between two connections on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.OneForms

/-!
# Self-dual forms between two connections

The curvature of the projective plane is positive on self-dual forms.  So self-dual forms with
values in the bundle of homomorphisms between two connections are bounded in `L²_1` by their images
under the adjoint of the operator `(d*, d⁺)`, if the self-dual parts of the curvatures are small in
`L²`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_inner_values_between_le`: the curvature term
  in the formula of Weitzenböck.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_integral_selfDual_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature of the projective plane on self-dual forms. -/
private theorem sum_inner_riemann {p : PiLp 2 fun _ : Fin 4 => V} (hp : p 0 = 0)
    {r : Fin 4 → Fin 4 → PiLp 2 fun _ : Fin 4 => V} (hr : ∀ j i m, r j i m =
      ∑ l, (symmetricCurvature kaehlerMatrix j i m l : ℝ) • p l +
        ∑ l, (symmetricCurvature kaehlerMatrix j i l 0 : ℝ) • valueSymbol V l p m) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) p,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (r j i)⟫ = -16 * ‖p‖ ^ 2 := by
  rw [sum_inner_adjoint_eq]
  · simp [Fin.sum_univ_succ, PropertyP.selfDual, symmetricCurvature, kaehlerMatrix, hp, hr,
      Matrix.one_apply, valueSymbol_apply, symbolMatrix, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
      inner_add_right, real_inner_smul_right]
    ring
  · intro i j
    have h : ∀ i j, symmetricCurvature kaehlerMatrix i j =
        -symmetricCurvature kaehlerMatrix j i := by decide +kernel
    ext m
    rw [PiLp.neg_apply, hr, hr, h i j]
    simp [add_comm]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}

namespace QuaternionBundle

/-- **The curvature term in the formula of Weitzenböck** for self-dual forms between two
connections. -/
theorem sum_inner_values_between_le {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hT : T.IsFubiniStudy) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (x : M) {w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hw : w 0 = 0) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        ((F.between hA hB).values.curvatureMap j i x w)⟫ ≤
      2 * (∑ m, (‖F.selfDualCurvature A m x‖ + ‖F.selfDualCurvature B m x‖) - 8) * ‖w‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk := T.mem_source_index x
  set k := T.index x
  set V := F.between hA hB with hV
  set p := V.values.turn k x w
  have hp0 : p 0 = 0 := by
    have h1 := V.isParallel_values_proj.turn hk w
    simp only [PiLp.projₗ_apply, hw, map_zero] at h1
    exact h1.symm
  have hr (j i m : Fin 4) : (MetricBundle.trivial T ℍ[ℝ]).values.gaugeCurvature k j i x p m =
      ∑ l, (symmetricCurvature kaehlerMatrix j i m l : ℝ) • p l +
        ∑ l, (symmetricCurvature kaehlerMatrix j i l 0 : ℝ) • valueSymbol ℍ[ℝ] l p m := by
    rw [MetricBundle.values_gaugeCurvature_apply _ hk, PiLp.add_apply,
      MetricBundle.forms_gaugeCurvature_apply _ hk, MetricBundle.gaugeCurvature_trivial hk,
      zero_add, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hT k x hk, PiLp.smul_apply]
  rw [V.sum_inner_values_eq hk, sum_inner_riemann hp0 hr,
    show ‖p‖ = ‖w‖ from (V.values.turn k x).norm_map w]
  -- the self-dual parts of the curvatures
  let L (m : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := PropertyP.selfDual (V.curvatureMap · · x) m
  have hm (m : Fin 3) : -⟪w, valueSymbol ℍ[ℝ] m.succ (mapForm 4 (L m).toLinearMap w)⟫ ≤
      (‖F.selfDualCurvature A m x‖ + ‖F.selfDualCurvature B m x‖) * ‖w‖ ^ 2 := by
    have h1 : ‖L m‖ ≤ ‖F.selfDualCurvature A m x‖ + ‖F.selfDualCurvature B m x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
      have h2 : L m q = F.selfDualCurvature A m x * q - q * F.selfDualCurvature B m x := by
        simp only [L, PropertyP.selfDual, selfDualCurvature, add_apply, hV,
          curvatureMap_between hA hB]
        noncomm_ring
      rw [h2, add_mul, mul_comm ‖F.selfDualCurvature B m x‖]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [isDiracSymbol_valueSymbol.norm_map, pow_two, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((norm_mapForm_le (L m) w).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))) (norm_nonneg w)
  have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hm m
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h1
  change -2 * ∑ m, ⟪w, valueSymbol ℍ[ℝ] m.succ (mapForm 4 (L m).toLinearMap w)⟫ + _ ≤ _
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M]

/-- **Self-dual forms between two connections** are bounded in `L²_1` by their images under the
adjoint operator, if the self-dual parts of the curvatures are small. -/
theorem exists_integral_selfDual_le (hT : T.IsFubiniStudy) : ∃ η > 0, ∃ C : ℝ,
    ∀ (F : QuaternionBundle T) {A B} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ∫ x, ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2) ∂T.volume ≤ η →
      ∀ w, (F.between hA hB).values.IsSmooth w → (∀ x, w x 0 = 0) →
        ∫ x, (‖w x‖ ^ 2 + ‖(F.between hA hB).values.gradient w x‖ ^ 2) ∂T.volume ≤
          C * ∫ x, ‖∑ i, (valueSymbol ℍ[ℝ] i).adjoint
            ((F.between hA hB).values.deriv i w x)‖ ^ 2 ∂T.volume := by
  obtain ⟨S, hS⟩ := T.exists_integral_mul_norm_sq_le
  refine ⟨(1 / (6 * (S + 1))) ^ 2, by positivity, 2, fun F A B hA hB hη w hw hw0 => ?_⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set V := F.between hA hB
  let q (x : M) : ℝ := ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2)
  have hq0 (x : M) : 0 ≤ q x := Finset.sum_nonneg fun _ _ => by positivity
  have hq2 (x : M) : √(q x) ^ 2 = q x := Real.sq_sqrt (hq0 x)
  have hq : Continuous fun x => √(q x) := by
    have h (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 =
        F.energyDensity A x - 2 * F.chargeDensity A x := by linarith [F.energyDensity_eq A x]
    simp only [q, Finset.sum_add_distrib, h]
    exact (((continuous_energyDensity hA).sub ((continuous_chargeDensity hA).const_mul 2)).add
      ((continuous_energyDensity hB).sub ((continuous_chargeDensity hB).const_mul 2))).sqrt
  have h0 (x : M) : ∑ m, (‖F.selfDualCurvature A m x‖ + ‖F.selfDualCurvature B m x‖) ≤
      3 * √(q x) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hq2]
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun m => ‖F.selfDualCurvature A m x‖ + ‖F.selfDualCurvature B m x‖)
    have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) =>
      add_sq_le (a := ‖F.selfDualCurvature A m x‖) (b := ‖F.selfDualCurvature B m x‖)
    rw [← Finset.mul_sum] at h2
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h1
    linarith [hq0 x]
  have h1 := V.isParallelSymbol_valueSymbol.adjoint.integral_norm_gradient_sq_le
    isDiracSymbol_valueSymbol.adjoint hw (HasCompactSupport.of_compactSpace _)
      (c := fun x => 3 * √(q x) - 8) ((hq.const_mul 3).sub continuous_const) fun x => ?_
  · have hi {f : M → ℝ} (hf : Continuous f) : Integrable f T.volume :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have i1 : Integrable (fun x => ‖w x‖ ^ 2) T.volume := hi hw.contMDiff_norm_sq.continuous
    have i2 : Integrable (fun x => ‖V.values.gradient w x‖ ^ 2) T.volume :=
      hi (MetricBundle.isSmooth_gradient hw).contMDiff_norm_sq.continuous
    have i3 : Integrable (fun x => √(q x) * ‖w x‖ ^ 2) T.volume :=
      hi (hq.mul hw.contMDiff_norm_sq.continuous)
    have h2 := hS V.values hw hq
    simp only [hq2] at h2
    rw [integral_add i1 i2] at h2 ⊢
    have h3 : ∫ x, (3 * √(q x) - 8) * ‖w x‖ ^ 2 ∂T.volume =
        3 * ∫ x, √(q x) * ‖w x‖ ^ 2 ∂T.volume - 8 * ∫ x, ‖w x‖ ^ 2 ∂T.volume := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i3.const_mul _) (i1.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h4 : S * √(∫ x, q x ∂T.volume) ≤ 1 / 6 := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, hη⟩)
        S.coe_nonneg).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h5 (x : M) : ‖∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        (V.values.deriv i w x)‖ = ‖∑ i, (valueSymbol ℍ[ℝ] i).adjoint (V.values.deriv i w x)‖ := by
      rw [← norm_neg, ← Finset.sum_neg_distrib]
      simp
    simp only [h3, h5] at h1
    have hN : 0 ≤ ∫ x, ‖w x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
    have hG : 0 ≤ ∫ x, ‖V.values.gradient w x‖ ^ 2 ∂T.volume :=
      integral_nonneg fun x => by positivity
    linarith [h2.trans (mul_le_mul_of_nonneg_right h4 (add_nonneg hN hG))]
  · have h1 := sum_inner_values_between_le hT hA hB x (hw0 x)
    refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_right (by linarith [h0 x])
      (sq_nonneg _)))
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot
