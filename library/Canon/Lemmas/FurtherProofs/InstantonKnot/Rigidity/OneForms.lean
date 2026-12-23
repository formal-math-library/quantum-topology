/-
Gårding's inequality for connections whose curvature does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CentreBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FourthPower

/-!
# One-forms between two connections

On a closed four-manifold the derivatives of a one-form with values in the bundle of homomorphisms
between two connections are bounded in `L²` by its image under the operator `(d*, d⁺)` and the form.
The constant only depends on the manifold, if the energy of the connections does not concentrate.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_integral_gradient_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature in a gauge is bounded by that on the vectors of the frame. -/
theorem norm_gaugeCurvature_apply_le {n : ℕ} {T : MetricFrame I M n} (F : MetricBundle T V) {x : M}
    {k : T.Index} (hk : x ∈ T.source k) (i j : Fin n) (p : V) :
    ‖F.gaugeCurvature k i j x p‖ ≤ (∑ a, ∑ b, ‖F.curvatureMap a b x‖) * ‖p‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h2 := F.sum_turn_curvatureMap hk i j ((F.turn k x).symm p)
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  simp only [← h2, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k x i a)
    (abs_nonneg _) (T.abs_turn_le_one k x j b))).trans
      (((F.curvatureMap a b x).le_opNorm _).trans_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

/-- The term of Weitzenböck for one-forms is bounded by the curvature of the bundle. -/
theorem exists_abs_sum_inner_forms_le [CompactSpace M] (T : MetricFrame I M 4) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∃ R : ℝ,
    ∀ (F : MetricBundle T V) (x : M) (a : PiLp 2 fun _ : Fin 4 => V),
      |∑ j, ∑ i, ⟪valueSymbol V j a, valueSymbol V i (F.forms.curvatureMap j i x a)⟫| ≤
        16 * ((∑ i, ∑ j, ‖F.curvatureMap i j x‖) + R) * ‖a‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, hR⟩ := (trivial T V).forms.exists_norm_curvatureMap_le isCompact_univ
  refine ⟨16 * R, fun F x a => ?_⟩
  have hk := T.mem_source_index x
  set k := T.index x
  set q := F.forms.turn k x a
  have hq : ‖q‖ = ‖a‖ := (F.forms.turn k x).norm_map a
  set S := ∑ i, ∑ j, ‖F.curvatureMap i j x‖
  have h1 (i j : Fin 4) : ‖F.forms.gaugeCurvature k i j x q‖ ≤ (S + 16 * R) * ‖a‖ := by
    have h2 : F.forms.gaugeCurvature k i j x q =
        mapForm 4 (F.gaugeCurvature k i j x : V →ₗ[ℝ] V) q +
          (trivial T V).forms.gaugeCurvature k i j x q := by
      ext m : 1
      have h3 := (trivial T V).norm_gaugeCurvature_apply_le hk i j (q m)
      simp only [curvatureMap_trivial, norm_zero, Finset.sum_const_zero, zero_mul,
        norm_le_zero_iff] at h3
      rw [PiLp.add_apply, F.forms_gaugeCurvature_apply hk,
        (trivial T V).forms_gaugeCurvature_apply hk, h3, zero_add]
      rfl
    have h3 : ‖F.gaugeCurvature k i j x‖ ≤ S :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (F.norm_gaugeCurvature_apply_le hk i j)
    have h4 : ∑ i, ∑ j, ‖(trivial T V).forms.curvatureMap i j x‖ ≤ 16 * R :=
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hR x (mem_univ x) i j).trans_eq
        (by simp; ring)
    rw [h2, add_mul, ← hq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mapForm_le _ q).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg q)))
        (((trivial T V).forms.norm_gaugeCurvature_apply_le hk i j q).trans
          (mul_le_mul_of_nonneg_right h4 (norm_nonneg q))))
  rw [F.isParallelSymbol_valueSymbol.sum_inner_curvatureMap hk]
  have hγ (i : Fin 4) (p : PiLp 2 fun _ : Fin 4 => V) : ‖valueSymbol V i p‖ = ‖p‖ :=
    isDiracSymbol_valueSymbol.norm_map i p
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (abs_real_inner_le_norm _ _).trans ?_)).trans_eq
        (b := ∑ _j : Fin 4, ∑ _i : Fin 4, ‖a‖ * ((S + 16 * R) * ‖a‖)) ?_)
  · rw [hγ, hγ, hq]
    exact mul_le_mul_of_nonneg_left (h1 j i) (norm_nonneg a)
  · simp
    ring

end MetricBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M]

namespace QuaternionBundle

/-- **Gårding's inequality** for one-forms between two connections whose energy does not
concentrate, with one constant. -/
theorem exists_integral_gradient_le (T : MetricFrame I M 4) (K : ℝ) : ∃ δ > 0, ∃ C : ℝ,
    ∀ (F : QuaternionBundle T) {A B} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ∫ x, max (F.energyDensity A x + F.energyDensity B x - K) 0 ∂T.volume ≤ δ →
      ∀ a, (F.between hA hB).forms.IsSmooth a →
        ∫ x, ‖(F.between hA hB).forms.gradient a x‖ ^ 2 ∂T.volume ≤
          C * ∫ x, (‖∑ i, valueSymbol ℍ[ℝ] i ((F.between hA hB).forms.deriv i a x)‖ ^ 2 +
            ‖a x‖ ^ 2) ∂T.volume := by
  obtain ⟨R, hR⟩ := MetricBundle.exists_abs_sum_inner_forms_le T ℍ[ℝ]
  obtain ⟨S, hS⟩ := T.exists_integral_mul_norm_sq_le
  refine ⟨(1 / (128 * (S + 1))) ^ 2, by positivity, 3 + 128 * √|K| + 16 * |R|,
    fun F {A B} hA hB hδ a ha => ?_⟩
  set V := F.between hA hB
  set ψ : M → ℝ := fun x => √(max (F.energyDensity A x + F.energyDensity B x - K) 0)
  have hψ : Continuous ψ := (((continuous_energyDensity hA).add
    (continuous_energyDensity hB)).sub continuous_const).max continuous_const |>.sqrt
  have hψ2 (x : M) : ψ x ^ 2 = max (F.energyDensity A x + F.energyDensity B x - K) 0 :=
    Real.sq_sqrt (le_max_right _ _)
  have h1 (x : M) : ∑ i, ∑ j, ‖V.curvatureMap i j x‖ ≤ 8 * (√|K| + ψ x) := by
    have h2 (i j : Fin 4) : ‖V.curvatureMap i j x‖ ≤
        ‖F.curvature A i j x‖ + ‖F.curvature B i j x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
        rw [curvatureMap_between hA hB]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul]
        ring
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have h3 : ∑ i, ∑ j, ‖V.curvatureMap i j x‖ ^ 2 ≤
        4 * (F.energyDensity A x + F.energyDensity B x) := by
      have h4 := F.two_mul_energyDensity A x
      have h5 := F.two_mul_energyDensity B x
      calc _ ≤ ∑ i, ∑ j, (2 * ‖F.curvature A i j x‖ ^ 2 + 2 * ‖F.curvature B i j x‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              (pow_le_pow_left₀ (norm_nonneg _) (h2 i j) 2).trans
                ((add_sq_le).trans_eq (mul_add _ _ _))
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← h4, ← h5]
            ring
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => ∑ j, ‖V.curvatureMap i j x‖)
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖V.curvatureMap i j x‖)
    rw [← Finset.mul_sum] at h5
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h4 h5
    have h6 : F.energyDensity A x + F.energyDensity B x ≤ √|K| ^ 2 + ψ x ^ 2 := by
      rw [hψ2, Real.sq_sqrt (abs_nonneg K)]
      linarith [le_max_left (F.energyDensity A x + F.energyDensity B x - K) 0, le_abs_self K]
    nlinarith [mul_nonneg (Real.sqrt_nonneg |K|)
      (Real.sqrt_nonneg (max (F.energyDensity A x + F.energyDensity B x - K) 0))]
  have h2 := V.isParallelSymbol_valueSymbol.integral_norm_gradient_sq_le isDiracSymbol_valueSymbol
    ha (HasCompactSupport.of_compactSpace _) (c := fun x => 64 * ψ x + (64 * √|K| + 8 * |R|))
    (by fun_prop) fun x => ?_
  · have hi {f : M → ℝ} (hf : Continuous f) : Integrable f T.volume :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have i1 : Integrable (fun x => ‖a x‖ ^ 2) T.volume := hi ha.contMDiff_norm_sq.continuous
    have i2 : Integrable (fun x => ‖V.forms.gradient a x‖ ^ 2) T.volume :=
      hi (MetricBundle.isSmooth_gradient ha).contMDiff_norm_sq.continuous
    have i3 : Integrable (fun x => ψ x * ‖a x‖ ^ 2) T.volume :=
      hi (hψ.mul ha.contMDiff_norm_sq.continuous)
    have i4 : Integrable (fun x => ‖∑ i, valueSymbol ℍ[ℝ] i (V.forms.deriv i a x)‖ ^ 2)
        T.volume := by
      have h := (isParallelSymbol_iff.1 V.isParallelSymbol_valueSymbol).isSmooth
        (MetricBundle.isSmooth_gradient ha)
      refine hi ((congrArg Continuous (funext fun x => ?_)).mp h.contMDiff_norm_sq.continuous)
      simp
    have h3 := hS V.forms ha hψ
    have h4 : √(∫ x, ψ x ^ 2 ∂T.volume) ≤ 1 / (128 * (S + 1)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by simpa only [hψ2] using hδ⟩
    rw [integral_add i1 i2] at h3
    rw [integral_add i4 i1]
    have h5 : ∫ x, (64 * ψ x + (64 * √|K| + 8 * |R|)) * ‖a x‖ ^ 2 ∂T.volume =
        64 * ∫ x, ψ x * ‖a x‖ ^ 2 ∂T.volume +
          (64 * √|K| + 8 * |R|) * ∫ x, ‖a x‖ ^ 2 ∂T.volume := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i3.const_mul _)
        (i1.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    set N := ∫ x, ‖a x‖ ^ 2 ∂T.volume
    set G := ∫ x, ‖V.forms.gradient a x‖ ^ 2 ∂T.volume
    set D := ∫ x, ‖∑ i, valueSymbol ℍ[ℝ] i (V.forms.deriv i a x)‖ ^ 2 ∂T.volume
    have hN : 0 ≤ N := integral_nonneg fun x => by positivity
    have hG : 0 ≤ G := integral_nonneg fun x => by positivity
    have hD : 0 ≤ D := integral_nonneg fun x => by positivity
    have h6 : S * √(∫ x, ψ x ^ 2 ∂T.volume) ≤ 1 / 128 := by
      refine (mul_le_mul_of_nonneg_left h4 S.coe_nonneg).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h7 := h3.trans (mul_le_mul_of_nonneg_right h6 (add_nonneg hN hG))
    have h8 : 0 ≤ (64 * √|K| + 8 * |R|) * D := by positivity
    linarith
  · refine ((le_abs_self _).trans (hR V x (a x))).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith [h1 x, le_abs_self R]

end QuaternionBundle

end FurtherProofs.InstantonKnot
