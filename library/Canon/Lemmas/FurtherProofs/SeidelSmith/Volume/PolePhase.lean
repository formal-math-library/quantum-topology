import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.BundleAt
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.CubicPhase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Parameters

/-!
# Squared phases at the poles of sphere bundles

Near a double locus where a third root comes close, the squared phases of the bundles of spheres at
the poles are nearly those of the base, multiplied by a constant.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open FurtherProofs.SeidelSmith
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

noncomputable section

namespace SeidelSmith

/-- The vectors of a mixed block and a multiple of its adjoint are a real plane. -/
theorem exists_pole_frame {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0)
    {r : ℝ} (hr : r ≠ 0) : ∃ m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, ∃ b, P * b * (1 - P) = b ∧ m i = b + r • blockAdjoint P b) ∧
        ∃ s : ℝ, s ≠ 0 ∧ matrixBasis.det (Sum.elim m ![P, 1 - P]) = s := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hh := posDef_splitMetric one_pos P
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have hP' : (splitMetric 1 P * P).IsHermitian := by
    have h4 := hh.isHermitian.sub (isHermitian_splitMetric_mul_one_sub hP)
    rwa [mul_sub, mul_one, sub_sub_cancel] at h4
  obtain ⟨m, hm, s, hs, hms⟩ := exists_selfAdjoint_frame hh.isHermitian hh.det_pos.ne'.isUnit hP' hP
    htr
  have h4 : ∀ i, (P + r • (1 - P)) * m i =
      P * m i * (1 - P) + r • blockAdjoint P (P * m i * (1 - P)) := fun i => by
    have h5 := eq_blocks htr hdet (m i)
    obtain ⟨h6, h7, h8⟩ := hm i
    have h9 : ((1 - P) * m i).trace = 0 := by
      rw [sub_mul, one_mul, Matrix.trace_sub, h7, h8, sub_zero]
    rw [h8, h9, zero_smul, zero_smul, zero_add, zero_add] at h5
    rw [blockAdjoint_mixed hP h6]
    nth_rewrite 1 [h5]
    simp only [add_mul, mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, hP, h1, h2, h3,
      Matrix.zero_mul, smul_zero, add_zero, zero_add]
  refine ⟨fun i => (P + r • (1 - P)) * m i, fun i => ⟨P * m i * (1 - P), ?_, h4 i⟩, r * s,
    mul_ne_zero hr hs, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.mul_assoc _ _ (1 - P), h3]
  have h5 : (P + r • (1 - P)).det = r := by
    have h5 := det_smul_add_smul_add htr hdet (r : ℂ) 1 0
    rw [Complex.coe_smul, one_smul, add_zero, add_comm] at h5
    simpa using h5
  have h6 := matrixBasis.det_comp (LinearMap.mulLeft ℂ (P + r • (1 - P))) (Sum.elim m ![P, 1 - P])
  have h7 := det_sumElim matrixBasis (fun i => (P + r • (1 - P)) * m i) ![P, 1 - P]
    !![1, 0; 0, (r : ℂ)]
  rw [det_mulLeft, h5, hms] at h6
  rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero] at h7
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) (h7.symm.trans (Eq.trans ?_ (h6.trans ?_)))
  · refine congrArg _ (funext fun i => ?_)
    rcases i with i | i
    · rfl
    · fin_cases i
      · simp [Fin.sum_univ_two, add_mul, hP, h2]
      · simp [Fin.sum_univ_two, add_mul, h1, h3]
  · push_cast
    ring

/-- **The squared phases of bundles of spheres at the poles.** -/
theorem eventually_phase_cubicChart {n : ℕ} (hn : 1 ≤ n) {c₀ : Fin (2 * n) → ℂ}
    (hc₀ : Function.Injective c₀) {k₀ : Fin (2 * n)} (h0 : ∀ k ≠ k₀, c₀ k ≠ 0) {Q₀ : Slice n}
    (hQ₀ : Q₀ ∈ fibre n c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : (Fin (2 * n) → ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) in 𝓝 (c₀, Q₀, 0),
      ∀ {A S P u} {d a b r : ℝ}, Function.Injective x.1 → A ⊆ fibre n x.1 → x.2.1 ∈ A →
        x.1 k₀ = d → P = rootProjection (place x.1) (x.1 k₀) (rootWeight x.1 k₀) x.2.1 →
        x.2.2 = a • (1 - P) + b • P → r ≠ 0 →
        IsBundleAt (cubicChart (place x.1) (x.1 k₀) (rootWeight x.1 k₀)) A S
          {m | ∃ b, P * b * (1 - P) = b ∧ m = b + r • blockAdjoint P b} x.2 →
        HasSquaredPhase (fibreVolume n x.2.1) (tangent A x.2.1) u →
        ∀ {y}, y = cubicChart (place x.1) (x.1 k₀) (rootWeight x.1 k₀) x.2 →
          ∃ τ : ℝ, |τ| ≤ ε ∧ HasSquaredPhase (fibreVolume (n + 1) y) (tangent S y)
            (productPhase n * u * Circle.exp (2 * Real.pi * τ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let Ψ : (Fin (2 * (k + 1)) → ℂ) → Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice (k + 2) :=
    fun c => cubicChart (place c) (c k₀) (rootWeight c k₀)
  let g : (Fin (2 * (k + 1)) → ℂ) → Fin (2 * (k + 1) - 1 + 2) → ℂ := fun c =>
    toFn _ (∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c)))
  have hw : ContinuousAt (fun c : Fin (2 * (k + 1)) → ℂ => (place c, c k₀, rootWeight c k₀)) c₀ :=
    continuous_place.continuousAt.prodMk
      ((continuous_apply k₀).continuousAt.prodMk (continuousAt_rootWeight hc₀ k₀))
  have hB : ContinuousAt (fun x : (Fin (2 * (k + 1)) → ℂ) ×
      (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) =>
        rootProjection (place x.1) (x.1 k₀) (rootWeight x.1 k₀) x.2.1) (c₀, Q₀, 0) := by
    have h1 : ContinuousAt (fun x : (Fin (2 * (k + 1)) → ℂ) ×
        (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) =>
          ((place x.1, x.1 k₀, rootWeight x.1 k₀), x.2.1)) (c₀, Q₀, 0) :=
      ContinuousAt.prodMk (ContinuousAt.comp (g := fun c : Fin (2 * (k + 1)) → ℂ =>
        (place c, c k₀, rootWeight c k₀)) (f := Prod.fst) hw continuousAt_fst) (by fun_prop)
    exact ContinuousAt.comp (g := fun x : (ℂ × ℂ × ℂ) × Slice (k + 1) =>
      rootProjection x.1.1 x.1.2.1 x.1.2.2 x.2) contDiff_rootProjection.continuous.continuousAt h1
  have hr := cubicChart_core hc₀ hQ₀ (k₀ := k₀)
    (P := rootProjection (place c₀) (c₀ k₀) (rootWeight c₀ k₀) Q₀) rfl h0
  have h1 := eventually_exists_phase (Ψ := Ψ) (p₀ := c₀) (e := place c₀) (g := g)
    (B := fun x => rootProjection (place x.1) (x.1 k₀) (rootWeight x.1 k₀) x.2.1)
    (continuousAt_fderiv_right contDiff_cubicChart hw _)
    (continuousAt_right contDiff_cubicChart hw _)
    ((contDiff_cubicChart_apply _ _ _).differentiable (by simp) _)
    (fun Q => by simp only [Ψ, cubicChart_zero (t := 0), linearChart, linearModel_zero]) hc₀ hQ₀
    (continuous_toFn_prod _).continuousAt hB hr one_ne_zero hε
  filter_upwards [h1] with ⟨c, Q, m⟩ hx A S P u d a b r hc hA hQ hd hP hm hr hS hu y hy
  obtain ⟨htr, hdet⟩ := rootProjection_spec hn hc (hA hQ) k₀
  rw [← show P = _ from hP] at htr hdet
  obtain ⟨v, hv, s, hs, hvs⟩ := exists_pole_frame htr hdet hr
  refine hy ▸ hx hc hA hQ hS hu (m := v) (M := 1 - P + (2 * a : ℂ) • P) (s := -s)
    (t := 2 * a * d + b + 2 * a ^ 2) hv (neg_ne_zero.2 hs) ?_ ?_
  · have h2 := det_sumElim matrixBasis v ![P, 1 - P] !![2 * a, 1; 1, 0]
    rw [hvs, Matrix.det_fin_two_of] at h2
    refine Eq.trans (congrArg _ (congrArg _ ?_)) (h2.trans ?_)
    · funext j
      fin_cases j
      · simp [Fin.sum_univ_two, add_comm]
      · simp [Fin.sum_univ_two, hP]
    · push_cast
      ring
  · have h2 := fderiv_adjointQuotient_cubicChart_pole hc (hA hQ) (k₀ := k₀) (P := P) hP a b
    rw [Complex.coe_smul, Complex.coe_smul, ← show m = _ from hm] at h2
    refine h2.trans (congrArg (· • g c) ?_)
    rw [hd]
    push_cast
    rfl

end SeidelSmith
