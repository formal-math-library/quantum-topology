/-
The squared phases of sphere bundles over arcs at the ends of the arcs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterMatrices
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.PolePhase

/-!
# Squared phases over the ends of arcs

At the ends of an arc the vertical tangent vectors of a bundle of spheres are sums of a mixed block
and a complex multiple of its adjoint.  The squared phase is nearly that of the base, multiplied by
a constant, if this multiple has the phase that belongs to a horizontal arc.

## Main results

* `SymplecticKhovanov.eventually_phase_pole`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SeidelSmith
open FurtherProofs.SeidelSmith
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

/-- The vectors of a mixed block and a complex multiple of its adjoint are a real plane. -/
theorem exists_complex_pole_frame {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) {r : ℂ} (hr : r ≠ 0) : ∃ m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, ∃ b, P * b * (1 - P) = b ∧ m i = b + r • blockAdjoint P b) ∧
        ∃ s : ℝ, s ≠ 0 ∧ matrixBasis.det (Sum.elim m ![P, 1 - P]) = r * s := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  obtain ⟨m, hm, s, hs, hms⟩ := exists_pole_frame htr hdet one_ne_zero
  refine ⟨fun i => (P + r • (1 - P)) * m i, fun i => ?_, s, hs, ?_⟩
  · obtain ⟨b, hb, hmb⟩ := hm i
    refine ⟨b, hb, ?_⟩
    have hc := blockAdjoint_upper hP hb
    beta_reduce
    rw [hmb, one_smul]
    generalize blockAdjoint P b = c at hc ⊢
    rw [← hb, ← hc]
    simp only [add_mul, mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, hP, h1, h2, h3,
      Matrix.zero_mul, smul_zero, add_zero, zero_add]
  have h5 : (P + r • (1 - P)).det = r := by
    have h5 := det_smul_add_smul_add htr hdet r 1 0
    rw [one_smul, add_zero, add_comm] at h5
    simpa using h5
  have h6 := matrixBasis.det_comp (LinearMap.mulLeft ℂ (P + r • (1 - P))) (Sum.elim m ![P, 1 - P])
  have h7 := det_sumElim matrixBasis (fun i => (P + r • (1 - P)) * m i) ![P, 1 - P] !![1, 0; 0, r]
  rw [det_mulLeft, h5, hms] at h6
  rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero] at h7
  refine mul_left_cancel₀ hr (h7.symm.trans (Eq.trans ?_ (h6.trans ?_)))
  · refine congrArg _ (funext fun i => ?_)
    rcases i with i | i
    · rfl
    · fin_cases i
      · simp [Fin.sum_univ_two, add_mul, hP, h2]
      · simp [Fin.sum_univ_two, add_mul, h1, h3]
  · ring

/-- **The squared phases of bundles of spheres at the ends of arcs.** -/
theorem eventually_phase_pole {n : ℕ} (hn : 1 ≤ n) {c₀ : Fin (2 * n) → ℂ}
    (hc₀ : Function.Injective c₀) {k₀ : Fin (2 * n)} (h0 : ∀ k ≠ k₀, c₀ k ≠ 0) {Q₀ : Slice n}
    (hQ₀ : Q₀ ∈ fibre n c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : (Fin (2 * n) → ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) in 𝓝 (c₀, Q₀, 0),
      ∀ {A S P u} {a b r : ℂ} {t : ℝ}, Function.Injective x.1 → A ⊆ fibre n x.1 → x.2.1 ∈ A →
        P = rootProjection (place x.1) (x.1 k₀) (rootWeight x.1 k₀) x.2.1 →
        x.2.2 = a • (1 - P) + b • P → r ≠ 0 → 2 * a * x.1 k₀ + b + 2 * a ^ 2 = t * r →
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
  filter_upwards [h1] with ⟨c, Q, m⟩ hx A S P u a b r t hc hA hQ hP hm hr ht hS hu y hy
  obtain ⟨htr, hdet⟩ := rootProjection_spec hn hc (hA hQ) k₀
  rw [← show P = _ from hP] at htr hdet
  obtain ⟨v, hv, s, hs, hvs⟩ := exists_complex_pole_frame htr hdet hr
  refine hy ▸ hx hc hA hQ hS hu (m := v) (M := r⁻¹ • (1 - P + (2 * a : ℂ) • P)) (s := -s) (t := t)
    hv (neg_ne_zero.2 hs) ?_ ?_
  · have h2 := det_sumElim matrixBasis v ![P, 1 - P] !![r⁻¹ * (2 * a), 1; r⁻¹, 0]
    rw [hvs, Matrix.det_fin_two_of] at h2
    refine Eq.trans (congrArg _ (congrArg _ ?_)) (h2.trans ?_)
    · funext j
      fin_cases j
      · simp [Fin.sum_univ_two, add_comm, smul_smul]
      · simp [Fin.sum_univ_two, hP]
    · push_cast
      field_simp
      ring
  · have h2 := fderiv_adjointQuotient_cubicChart_pole hc (hA hQ) (k₀ := k₀) (P := P) hP a b
    rw [← show m = _ from hm] at h2
    have h3 : ((0 : Slice (k + 1)), r⁻¹ • (1 - P + (2 * a) • P)) =
        r⁻¹ • ((0 : Slice (k + 1)), 1 - P + (2 * a) • P) := by rw [Prod.smul_mk, smul_zero]
    refine (congrArg (fun z => fderiv ℂ (adjointQuotient (k + 2)) (Ψ c (Q, m))
      (fderiv ℂ (Ψ c) (Q, m) z)) h3).trans ?_
    rw [map_smul, map_smul]
    refine (congrArg (r⁻¹ • ·) h2).trans ?_
    rw [smul_smul, ht, mul_comm (t : ℂ), inv_mul_cancel_left₀ hr]

end SymplecticKhovanov
