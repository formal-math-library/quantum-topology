/-
Solutions of the perturbed equation of anti-self-duality which need not be smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.RoughSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Nearby

/-!
# Rough solutions near a connection

Let `A` be a connection which nearly solves the perturbed equation of anti-self-duality.  A limit of
approximate solutions which is the sum of `A` and of a small form of class `L²_1` has a smooth
transform.  The size of the form depends only on the constants of the estimates.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsLimitSolution.exists_isSolution`: the transform, which is
  a smooth solution in the slice.
* `FurtherProofs.Orbifold.Perturbation.IsLimitSolution.exists_isWeakTransform`: the transform.
-/

open scoped Quaternion NNReal
open MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace formBracket norm_le_sum_norm norm_lie_le)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ellipticBound one_le_ellipticBound re_toForm toForm zeroRadius)

/-- The arithmetic of the size. -/
private theorem zeroRadius_bounds (C : ℝ≥0) :
    C * ellipticBound C * (zeroRadius C + (C + 6 * C * C + 1) * zeroRadius C +
      2 * (ellipticBound C ^ 2)⁻¹ ^ 2 + 2 * 0 * (ellipticBound C ^ 2)⁻¹) < (ellipticBound C ^ 2)⁻¹ ∧
      C * zeroRadius C ≤ (ellipticBound C ^ 2)⁻¹ := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ellipticBound C := ⟨_, rfl⟩
  have hsC : s = 1 + 48 * C := by
    rw [hs, ellipticBound]
    push_cast
    rfl
  have hC := C.coe_nonneg
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, zeroRadius]
  push_cast
  rw [← hs]
  constructor
  · calc C * s * ((s ^ 7)⁻¹ + (C + 6 * C * C + 1) * (s ^ 7)⁻¹ + 2 * (s ^ 2)⁻¹ ^ 2 +
          2 * 0 * (s ^ 2)⁻¹)
        = C * s * ((C + 6 * C * C + 2) * (s ^ 7)⁻¹ + 2 * (s ^ 4)⁻¹) := by
          rw [inv_pow, ← pow_mul]
          ring
      _ ≤ s / 48 * s * (9 * s ^ 2 * (s ^ 7)⁻¹ + 2 * (s ^ 4)⁻¹) := by
          gcongr
          · linarith
          · nlinarith
      _ = (9 * s⁻¹ + 2) / 48 * (s ^ 2)⁻¹ := by
          field_simp
      _ < (s ^ 2)⁻¹ := by
          have h4 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
          refine mul_lt_of_lt_one_left (by positivity) ?_
          linarith
  · calc C * (s ^ 7)⁻¹ ≤ s ^ 5 * (s ^ 7)⁻¹ := by
          have h5 : (C : ℝ) ≤ s ^ 5 := (by linarith : (C : ℝ) ≤ s).trans
            (le_self_pow₀ hs1 (by simp))
          gcongr
      _ = (s ^ 2)⁻¹ := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A : M → FormSpace} {C : ℝ≥0}

/-- The bracket with a bounded curvature. -/
private theorem QuaternionBundle.eLpNorm_curvatureBracket_le
    (hA : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ C) (η : M → ℍ[ℝ]) :
    eLpNorm (F.curvatureBracket A η) 2 T.volume ≤ (6 * C : ℝ≥0) * eLpNorm η 2 T.volume := by
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2
  have h (i : Fin 3) : ‖⁅F.selfDualCurvature A i x, η x⁆‖ ≤ 2 * C * ‖η x‖ :=
    (norm_lie_le _ _).trans (by gcongr; exact hA i x)
  refine (norm_le_sum_norm _).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    coe_nnnorm]
  push_cast
  ring

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

variable {J : F.imaginaryForms.jets}
  (hJ : P.IsLimitSolution fun x => A x + toForm (F.imaginaryForms.jetValue J x))
  (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ}
  (hτ : T.IsExhaustion τ) (hA : F.IsConnection A) (h : F.IsSliceBound A C)
  (hP : P.IntertwinesUpTo C) (hPA : eLpNorm (P.equation A) 2 T.volume ≤ zeroRadius C)
  (hJn : ‖J‖ₑ ≤ zeroRadius C)
include hJ hE hχ hτ hA h hP hPA hJn

/-- **Rough solutions near a connection have smooth transforms** in the slice, which are
solutions. -/
theorem Perturbation.IsLimitSolution.exists_isSolution : ∃ w u, F.IsConnection w ∧
    F.IsWeakTransform (fun x => A x + toForm (F.imaginaryForms.jetValue J x)) A w u ∧
      F.IsCoclosed A w ∧ F.IsSolution P.toFun (A + w) ∧ MemLp w 4 T.volume := by
  obtain ⟨h1, h2⟩ := zeroRadius_bounds C
  have hJ2 : eLpNorm (F.imaginaryForms.jetValue J) 2 T.volume ≤ ‖J‖ₑ := by
    rw [← Lp.enorm_def]
    exact enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)
  obtain ⟨w, u, hw, hu, hc, hs, -, h4⟩ := hJ.exists_isSolution_add_of_intertwinesUpTo hE hχ hτ
    h.isCurvatureBound hA h.norm_le h.hasPrimitives h.curvature_le hP (K := C * ellipticBound C)
    (N := 6 * C * C) (ν := 0) (δ := (ellipticBound C ^ 2)⁻¹) (ε := zeroRadius C)
    (fun b g hb hb0 hg hbg => by
      obtain ⟨J, hJ, -, hJn⟩ := QuaternionBundle.exists_jet_of_isWeakSolution hτ h.isCurvatureBound
        hA h.norm_le hb hb0 hg hbg
      rw [← eLpNorm_congr_ae hJ, ENNReal.coe_mul, mul_assoc]
      refine (eLpNorm_mono fun x => (toForm.norm_map _).le).trans
        ((h.isEmbedded J).trans (mul_le_mul' le_rfl (hJn.trans ?_)))
      rw [mul_add]
      refine add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (one_le_ellipticBound C)))
        (le_of_eq ?_)
      rw [← eLpNorm_congr_ae hJ]
      congr 2
      rw [ellipticBound]
      ring)
    (fun η ζ _ hηζ => by
      rw [ENNReal.coe_zero, zero_mul, add_zero, ENNReal.coe_mul, mul_assoc]
      exact (QuaternionBundle.eLpNorm_curvatureBracket_le h.curvature_le η).trans
        (mul_le_mul' le_rfl hηζ)) hPA h1
    (b₀ := fun x => toForm (F.imaginaryForms.jetValue J x)) (u₀ := 1)
    (QuaternionBundle.isWeakTransform_one
      (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp _)) fun x i => re_toForm _ i)
    ((eLpNorm_mono fun x => (toForm.norm_map _).le).trans (hJ2.trans hJn))
    ((eLpNorm_mono fun x => (toForm.norm_map _).le).trans ((h.isEmbedded J).trans
      ((mul_le_mul' le_rfl hJn).trans (ENNReal.coe_le_coe.2 h2))))
  exact ⟨w, u, hw, hu, hc, hs, hu.memLp.1, h4.trans_lt ENNReal.coe_lt_top⟩

/-- **Rough solutions near a connection have smooth transforms.** -/
theorem Perturbation.IsLimitSolution.exists_isWeakTransform : ∃ w u, F.IsConnection w ∧
    F.IsWeakTransform (fun x => A x + toForm (F.imaginaryForms.jetValue J x)) A w u :=
  let ⟨w, u, hw, hu, _⟩ := hJ.exists_isSolution hE hχ hτ hA h hP hPA hJn
  ⟨w, u, hw, hu⟩

end FurtherProofs.Orbifold
