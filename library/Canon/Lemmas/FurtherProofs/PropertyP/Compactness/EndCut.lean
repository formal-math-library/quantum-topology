/-
Energy cut off at the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCut
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw

/-!
# Cutting energy off at the ends

A connection whose curvature is small on a part of the torus ends is made flat behind this part.
If the perturbation does not see this part of the manifold, the error of the equation grows only
little.

## Main results

* `FurtherProofs.PropertyP.Perturbation.toFun_congr`: a perturbation with compact domain.
* `FurtherProofs.PropertyP.norm_selfDualForm_selfDualCurvature_le`: the self-dual part of the
  curvature.
* `FurtherProofs.PropertyP.IsTorusTime.exists_isCut`: the cut.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A A' : Fin 4 → M → ℍ[ℝ]}

/-- A perturbation does not see changes of the connection outside of its domain. -/
theorem Perturbation.toFun_congr {L : Set M} (hL : P.HasDomain L) (hA : IsConnection I q A)
    (hA' : IsConnection I q A') (h : ∀ x ∈ L, ∀ i, A' i x = A i x) : P.toFun A' = P.toFun A := by
  have h1 := hA'.sub hA
  have h2 : P.majorant.toFun (formSize (A' - A)) = 0 := by
    rw [hL _ (fun _ => 0) fun x hx => by simp [formSize, h x hx]]
    simpa [Pi.zero_def] using P.majorant.smul 0 (f := fun _ => 0) measurable_const
  have h3 : ∀ {f : Fin 3 → M → ℍ[ℝ]} {x : M}, formSize f x ≤ 0 → ∀ i, f i x = 0 :=
    fun hf => by simpa [formSize] using hf
  funext i x
  have h4 := h3 ((P.formSize_deriv_le x hA h1).trans_eq (congrFun h2 x)) i
  have h5 := h3 ((P.formSize_sub_le x hA h1).trans_eq (by
    rw [congrFun h2 x, Pi.zero_apply, zero_pow two_ne_zero])) i
  rw [add_sub_cancel, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h4, sub_zero] at h5
  exact sub_eq_zero.1 h5

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The self-dual part of the curvature is bounded by the energy. -/
theorem norm_selfDualForm_selfDualCurvature_le (he : IsLocalFrameOn I E ∞ e univ)
    (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖selfDualForm (selfDualCurvature he A) x‖ ≤ 2 * √(energyDensity he A x) := by
  have h1 : ‖selfDualForm (selfDualCurvature he A) x‖ ^ 2 =
      ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [selfDualForm]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1, mul_pow, Real.sq_sqrt (energyDensity_nonneg he A x)]
  linarith [energyDensity_eq he A x, neg_le_of_abs_le (abs_chargeDensity_le he A x),
    energyDensity_nonneg he A x]

variable [BoundarylessManifold I M] [T2Space M] {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **Cutting energy off at the ends.**  A connection whose curvature is small on a part of the
ends, which the perturbation does not see, is made flat behind this part. -/
theorem IsTorusTime.exists_isCut [Finite κ] (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {R : ℝ} (hP : P.HasDomain {x | τ x ≤ R})
    (hR : P.support ⊆ {x | τ x ≤ R}) : ∃ m C, 0 < m ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (c ρ : ℝ),
      IsConnection I q A → 1 ≤ c → R < c → ρ ≤ m →
      (∀ x, τ x ∈ Ioo (c - 1) (c + 2) → √(energyDensity he A x) ≤ ρ) →
      ∃ A' : Fin 4 → M → ℍ[ℝ], IsCut he P A A' {x | c ≤ τ x} (ENNReal.ofReal (C * ρ)) ∧
        (∀ x, c ≤ τ x → √(energyDensity he A' x) ≤ C * ρ) ∧
        ∀ x, c + 1 ≤ τ x → energyDensity he A' x = 0 := by
  cases nonempty_fintype κ
  obtain ⟨m, hm, C₀, hcut⟩ := h.exists_cut he ht hq
  obtain ⟨V, hV⟩ := h.exists_map_restrict_le he
  have hτ := h.contMDiff.continuous
  set W : ℝ := V + 1
  refine ⟨m, (2 * |C₀| + C₀ ^ 2 * m) * W, hm, fun A c ρ hA hc1 hcR hρm hρ => ?_⟩
  obtain ⟨A', hA', h1, h2, h3⟩ := hcut A c ρ hA hc1 hρm hρ
  rcases {x | c ≤ τ x}.eq_empty_or_nonempty with hZ | ⟨x₀, hx₀⟩
  · have h4 : ∀ x, ¬ c ≤ τ x := fun x hx => notMem_empty x (hZ ▸ hx)
    refine ⟨A, ?_, fun x hx => (h4 x hx).elim, fun x hx => (h4 x (by linarith)).elim⟩
    rw [hZ]
    exact (IsCut.refl hA ht.ne_zero).mono zero_le
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨k, v, -⟩ := h.exists_eq x₀ (lt_of_lt_of_le (by linarith) hx₀)
    refine (Real.sqrt_nonneg _).trans (hρ ((Φ k).toFun (c, v)) ?_)
    rw [h.height k c v (by linarith)]
    constructor <;> linarith
  have hW : 1 ≤ W := le_add_of_nonneg_left V.coe_nonneg
  set δ : ℝ := |C₀| * ρ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : ∀ x, c ≤ τ x → √(energyDensity he A' x) ≤ δ := fun x hx =>
    (h2 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hρ0)
  have hC1 : (δ ^ 2 + 2 * δ) * W ≤ (2 * |C₀| + C₀ ^ 2 * m) * W * ρ := by
    have h4 : δ ^ 2 ≤ C₀ ^ 2 * m * ρ := by
      rw [mul_pow, sq_abs, mul_assoc, sq ρ]
      gcongr
    refine (mul_le_mul_of_nonneg_right (add_le_add_left h4 _) (by linarith)).trans_eq ?_
    ring
  -- the part of the ends where the new curvature does not vanish
  set S : Set M := {x | τ x ∈ Ico c (c + 1)}
  have hS : MeasurableSet S := hτ.measurable measurableSet_Ico
  have hSW : frameVolume e S ≤ ENNReal.ofReal W := by
    have h4 : τ ⁻¹' Ico c (c + 1) ∩ {x | 0 < τ x} = S :=
      inter_eq_left.2 fun x (hx : τ x ∈ Ico c (c + 1)) => one_pos.trans_le (hc1.trans hx.1)
    rw [← h4, ← Measure.restrict_apply (hτ.measurable measurableSet_Ico),
      ← Measure.map_apply hτ.measurable measurableSet_Ico]
    refine (hV _).trans ?_
    rw [Measure.smul_apply, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one,
      ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hoff : ∀ x, ¬ c ≤ τ x → ∀ i, A' i =ᶠ[𝓝 x] A i := fun x hx i => by
    filter_upwards [hτ.continuousAt.eventually_lt_const (not_le.1 hx)] with y hy
    exact h1 y hy.le i
  have hPA : P.toFun A' = P.toFun A := Perturbation.toFun_congr hP hA hA' fun x hx =>
    h1 x (le_trans hx hcR.le)
  have hE : ∀ x, c ≤ τ x → energyDensity he A' x ≤ S.indicator (fun _ => δ ^ 2) x := fun x hx => by
    rcases lt_or_ge (τ x) (c + 1) with h4 | h4
    · rw [indicator_of_mem (show x ∈ S from ⟨hx, h4⟩)]
      exact Real.sqrt_le_left hδ0 |>.1 (hδ x hx)
    · rw [h3 x h4]
      exact indicator_nonneg (fun _ _ => sq_nonneg δ) x
  refine ⟨A', (IsCut.of_norm_le hτ ht.ne_zero hA hA' (fun x hx => h1 x hx.le) (fun x hx => ?_) hS hW
    hSW (sq_nonneg δ) (by positivity : 0 ≤ 2 * δ) hE fun x hx => ?_).mono
    (ENNReal.ofReal_le_ofReal hC1), fun x hx => (hδ x hx).trans ?_, h3⟩
  · simp only [selfDualForm, Pi.add_apply, selfDualCurvature, selfDual, hPA,
      curvature_congr he (hoff x hx.not_ge)]
  · have h6 : selfDualForm (selfDualCurvature he A' + P.toFun A') x =
        selfDualForm (selfDualCurvature he A') x := by
      have h7 : x ∉ P.support := fun h7 => (hcR.trans_le hx).not_ge (hR h7)
      simp only [selfDualForm, Pi.add_apply, P.eq_zero _ h7, add_zero]
    rw [h6]
    refine (norm_selfDualForm_selfDualCurvature_le he A' x).trans ?_
    rcases lt_or_ge (τ x) (c + 1) with h7 | h7
    · rw [indicator_of_mem (show x ∈ S from ⟨hx, h7⟩)]
      linarith [hδ x hx]
    · rw [h3 x h7, Real.sqrt_zero, mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) x
  · have : 0 ≤ C₀ ^ 2 * m * W * ρ := by positivity
    nlinarith

end FurtherProofs.PropertyP
