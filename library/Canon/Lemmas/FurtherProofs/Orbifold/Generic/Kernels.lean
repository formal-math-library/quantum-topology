/-
Kernels of extended Hessians along convergent sequences of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Kernels
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed

/-!
# Kernels of extended Hessians over orbifolds

Slice terms detect the kernel of the extended Hessian of a perturbed Chern-Simons function if no
non-zero element of it is orthogonal to all their gradients.  Then they also do so for near
connections and perturbations.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsDetected S Q hA`: the slice terms in `Q` detect the
  kernel of the extended Hessian of `S` at `A`.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsDetected.eventually`: detection is an open condition.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

omit [T2Space N] in
/-- The derivative of the gradient of a slice term is bounded in `L²`. -/
theorem norm_hessianTerm_le (S : SliceTerm F) (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) :
    ‖S.hessianTerm hA u‖ ≤ S.majorant.bound * ‖u‖ := by
  set a := fun y => (u y).1.snd
  have ha := isConnection_snd u
  have hm : Measurable fun y => ‖a y‖ₑ := ha.1.stronglyMeasurable.enorm
  have h1 : eLpNorm (S.hessianTerm hA u) 2 T.volume ≤
      eLpNorm (S.majorant.toFun fun y => ‖a y‖ₑ) 2 T.volume := eLpNorm_mono_enorm fun x =>
    ((enorm_le_iff_norm_le.2 (WithLp.norm_toLp_snd 2 _ _ _).le).trans
      (S.enorm_deriv_le x hA ha)).trans_eq (enorm_eq_self _).symm
  have h2 : eLpNorm (fun y => ‖a y‖ₑ) 2 T.volume ≤ ‖u‖ₑ := (eLpNorm_mono_enorm fun x =>
    (enorm_eq_self _).trans_le (WithLp.enorm_snd_le _ (u x).1)).trans_eq u.eLpNorm_eq
  have h3 := (SmoothSection.eLpNorm_eq _).symm.trans_le (h1.trans
    ((S.majorant.eLpNorm_le hm one_le_two).trans (mul_le_mul_right h2 _)))
  simp only [enorm_eq_nnnorm] at h3
  exact_mod_cast h3

/-- The gradient of a slice term as a pair. -/
def gradientPair (S : SliceTerm F) (hA : F.IsConnection A) : SmoothSection F.imaginaryPairs :=
  formPair (isConnection (S := S) hA)

omit [T2Space N] in
/-- The gradient varies continuously in `L²`. -/
theorem norm_gradientPair_sub_le (S : SliceTerm F) (hA : F.IsConnection A) (hB : F.IsConnection B)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, ‖A x - B x‖ ≤ ε) :
    ‖S.gradientPair hA - S.gradientPair hB‖ ≤ √(T.volume.real univ) * (S.bound * ε) := by
  refine SmoothSection.norm_le _ (by positivity) fun x => ?_
  lift ε to ℝ≥0 using hε
  have h1 := (enorm_toFun_add_sub_le (S := S) hB (hA.sub hB) x).trans
    (S.majorant_le (c := ε) (fun y => enorm_le_coe.2 (h y)) x)
  rw [add_sub_cancel, ← ENNReal.coe_mul, enorm_le_coe, mul_comm] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 : ((S.gradientPair hA - S.gradientPair hB) x).1 =
      WithLp.toLp 2 (0, S.toFun A x - S.toFun B x) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0) rfl)
  exact (congrArg norm h2).trans (WithLp.norm_toLp_snd 2 _ _ _)

/-- The terms in `Q` detect the kernel of the extended Hessian: no non-zero element is orthogonal to
their gradients. -/
def IsDetected (S : SliceTerm F) (Q : Set (SliceTerm F)) (hA : F.IsConnection A) : Prop :=
  ∀ v, S.hessian hA v = 0 → (∀ R ∈ Q, ⟪R.gradientPair hA, v⟫ = 0) → v = 0

/-- **Detection is an open condition.** -/
theorem IsDetected.eventually {S : SliceTerm F} {Q : Set (SliceTerm F)} {hB : F.IsConnection B}
    (h : S.IsDetected Q hB) {A : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : ∀ n, F.IsConnection (A n)) {ε η : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hAB : ∀ n x, ‖A n x - B x‖ ≤ ε n) {S' : ℕ → SliceTerm F} (hη : Tendsto η atTop (𝓝 0))
    (hS : ∀ n u, ‖(S' n).hessian (hA n) u - S.hessian (hA n) u‖ ≤ η n * ‖u‖) :
    ∀ᶠ n in atTop, (S' n).IsDetected Q (hA n) := by
  by_contra hcon
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [IsDetected, not_forall] at hφ'
  choose v hv hvQ hv0 using hφ'
  set w := fun n => ‖v n‖⁻¹ • v n
  have hw : ∀ n, ‖w n‖ = 1 := fun n => norm_smul_inv_norm (𝕜 := ℝ) (hv0 n)
  obtain ⟨C, hC, hCb⟩ := S.exists_norm_hessian_sub_le
  have h0 : Tendsto (fun n => S.hessian hB (w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => η (φ n) + C * ε (φ n)) (fun n => ?_) ?_
    · have h1 : (S' (φ n)).hessian (hA (φ n)) (w n) = 0 := by
        rw [map_smul, hv, smul_zero]
      have h2 := hS (φ n) (w n)
      have h3 := hCb _ _ (hA (φ n)) hB _ (hAB (φ n)) (w n)
      rw [hw, mul_one] at h2 h3
      rw [h1, zero_sub, norm_neg] at h2
      calc ‖S.hessian hB (w n)‖ = ‖S.hessian (hA (φ n)) (w n) -
            (S.hessian (hA (φ n)) (w n) - S.hessian hB (w n))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h3)
    · simpa using (hη.comp hφ.tendsto_atTop).add ((hε.comp hφ.tendsto_atTop).const_mul C)
  obtain ⟨ψ, a, hψ, ha, ha1, hlim⟩ :=
    (solvableOperator_hessian hB).toRegularOperator.exists_tendsto_ker hw h0
  refine one_ne_zero (ha1.symm.trans (norm_eq_zero.2 (h a ha fun R hR => ?_)))
  have hR0 : Tendsto (fun n => R.gradientPair (hA (φ (ψ n)))) atTop (𝓝 (R.gradientPair hB)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      R.norm_gradientPair_sub_le _ _ (abs_nonneg _) fun x => (hAB _ x).trans (le_abs_self _)) ?_)
    simpa using (((hε.comp (hφ.comp hψ).tendsto_atTop).abs).const_mul (R.bound : ℝ)).const_mul
      √(T.volume.real univ)
  refine tendsto_nhds_unique (hR0.inner (𝕜 := ℝ) hlim) (tendsto_const_nhds.congr fun n => ?_)
  show 0 = ⟪_, ‖v (ψ n)‖⁻¹ • v (ψ n)⟫
  rw [real_inner_smul_right, hvQ _ R hR, mul_zero]

end SliceTerm

end FurtherProofs.Orbifold
