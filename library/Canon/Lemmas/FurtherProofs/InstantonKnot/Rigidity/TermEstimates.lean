/-
Estimates of the term of the parallel circles of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.AxisField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleTerm

/-!
# Estimates of the term of the parallel circles

The term of the parallel circles of a flat tube is a function with bounded derivatives of the values
of the connection along the circles.  So its covariant derivatives are bounded by integrals over the
circles, and a section which nearly carries a connection to another one nearly carries the terms to
each other.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.spread_term`: the term as a function of paths.
* `FurtherProofs.InstantonKnot.FlatTube.exists_orderSize_one_term_le`,
  `FurtherProofs.InstantonKnot.FlatTube.exists_orderSize_one_termDeriv_le`: the first derivatives.
* `FurtherProofs.InstantonKnot.FlatTube.exists_enorm_mul_circleTerm_sub_le`: sections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Laplacian
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem le_mul_one_add {X α : ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ K : ℝ≥0, 1 ≤ K → α ≤ K → X ≤ C * K) : X ≤ (1 + C : ℝ≥0) * (1 + α) := by
  rcases eq_or_ne α ⊤ with rfl | hα
  · rw [add_top, ENNReal.mul_top (by simp)]
    exact le_top
  · have h1 : ((1 + α.toNNReal : ℝ≥0) : ℝ≥0∞) = 1 + α := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hα, ENNReal.coe_one]
    exact (h1 ▸ h (1 + α.toNNReal) le_self_add (h1 ▸ le_add_self)).trans
      (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl)

/-- **The axes of two rotations** which a quaternion nearly carries to each other. -/
theorem exists_enorm_mul_rotationAxis_sub_le {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ h h' q : ℍ[ℝ],
    ‖h‖ = 1 → ‖h'‖ = 1 →
      ‖q * rotationAxis r h' - rotationAxis r h * q‖ₑ ≤ C * ‖q * h' - h * q‖ₑ := by
  obtain ⟨C, hC⟩ := ((contDiff_rotationAxis hr).of_le (m := 1)
    (mod_cast le_top)).locallyLipschitz.locallyLipschitzOn (s := Metric.sphere 0 1)
      |>.exists_lipschitzOnWith_of_compact (isCompact_sphere 0 1)
  refine ⟨C, fun h h' q hh hh' => ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  obtain ⟨p, hp, t, rfl⟩ : ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∃ t : ℝ, t • p = q :=
    ⟨‖q‖⁻¹ • q, by simp [norm_smul, hq], ‖q‖, by simp [smul_smul, hq]⟩
  have h1 : p * star p = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp, mul_one,
      Quaternion.coe_one]
  have h2 (a b : ℍ[ℝ]) : ‖(t • p) * b - a * (t • p)‖ₑ = ‖t‖ₑ * ‖b - star p * a * p‖ₑ := by
    have h3 : (t • p) * b - a * (t • p) = t • (p * (b - star p * a * p)) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [h3, enorm_smul, enorm_mul, ← ofReal_norm p, hp, ENNReal.ofReal_one, one_mul]
  have h3 := rotationAxis_conj (h := h) r (q := star p) (by rw [Quaternion.norm_star, hp])
  rw [star_star] at h3
  rw [h2, h2, ← h3, mul_left_comm, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
  exact mul_le_mul' le_rfl (hC (by simpa) (by simp [hp, hh]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R r : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The norm of a commutator with values of the deformation operator which have one component in a
gauge. -/
theorem QuaternionBundle.enorm_mul_sub_eq (F : QuaternionBundle T) (k : T.Index) (x : M)
    {a b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {p p' : ℍ[ℝ]} {j : Fin 4} (q : ℍ[ℝ])
    (ha : F.values.turn k x a = WithLp.toLp 2 (Pi.single j p))
    (hb : F.values.turn k x b = WithLp.toLp 2 (Pi.single j p')) :
    ‖WithLp.toLp 2 fun i => q * b i - a i * q‖ₑ = ‖F.turn k x q * p' - p * F.turn k x q‖ₑ := by
  have h := F.sum_norm_sq_values k x a b q
  rw [ha, hb, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, Pi.single_eq_same, Pi.single_eq_same] at h
  rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev (_ * _ : ℍ[ℝ])]
  refine congrArg ENNReal.ofReal ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
  rw [h, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

namespace FlatTube

variable (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- **The term of the parallel circles** is given by the function of paths. -/
theorem spread_term (hχ : IsShellWeight σ ρ R χ) (hσ : σ < R / 2) (hR : R < ρ)
    (hA : F.IsConnection A) : U.spread F R (U.term F R r χ A) = U.circleTerm F R r A := by
  refine indicator_congr fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨-, -, h3, -⟩ := U.coord_map (v := v) ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
  have h := U.turn_state (v := U.coord (U.map v)) hχ hA hσ hR (h3 ▸ hv.1) (h3 ▸ hv.2)
  exact congrArg (fun q => (F.values.turn U.gauge _).symm (WithLp.toLp 2 (Pi.single 1
    (-(Δ (tubePotential R) (U.coord (U.map v)).2) • rotationAxis r q)))) h

/-- The first derivatives of the values of a connection. -/
private theorem exists_enorm_fderiv_state_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hσ : σ < R / 2) (hR : R < ρ) : ∃ C : ℝ≥0, ∀ A, F.forms.IsSmooth A →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R →
        ‖fderiv ℝ (U.state F χ A) v‖ₑ ≤ C * (1 + U.average (F.forms.orderSize 1 A) v.2) := by
  obtain ⟨C, hC⟩ := U.exists_enorm_iteratedFDeriv_state_le (F := F) hχ hℓ hσ hR 1
  refine ⟨1 + C, fun A hA v hv hv' => le_mul_one_add fun K hK hAK => ?_⟩
  have h1 := hC A hA v hv hv' K hK (fun i hi hi' => by
    rwa [le_antisymm hi' hi, pow_one]) 1 le_rfl le_rfl
  rwa [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm, pow_one, ENNReal.coe_mul] at h1

/-- The first covariant derivatives of the term. -/
theorem exists_orderSize_one_term_le [T2Space M] (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) : ∃ C : ℝ≥0, ∀ A,
      F.forms.IsSmooth A → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R →
        F.values.orderSize 1 (U.spread F R (U.term F R r χ A)) (U.map v) ≤
          C * (1 + U.average (F.forms.orderSize 1 A) v.2) := by
  obtain ⟨C, hC⟩ := U.exists_orderSize_term_le (F := F) hχ hℓ hR0 hσ hR hr 1
  refine ⟨1 + C, fun A hA v hv hv' => le_mul_one_add fun K hK hAK => ?_⟩
  have h1 := hC A hA v hv hv' K hK fun i hi hi' => by rwa [le_antisymm hi' hi, pow_one]
  rwa [pow_one] at h1

/-- The first covariant derivatives of the derivative of the term. -/
theorem exists_orderSize_one_termDeriv_le [T2Space M] (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) : ∃ C : ℝ≥0, ∀ A a,
      F.forms.IsSmooth A → F.forms.IsSmooth a → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
        R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R →
          F.values.orderSize 1 (U.spread F R (U.termDeriv F R r χ A a)) (U.map v) ≤
            C * (U.average (F.forms.orderSize 1 a) v.2 +
              U.average (F.forms.orderSize 1 A) v.2 * U.average (fun x => ‖a x‖ₑ) v.2) := by
  have hG := hasBoundedDerivs_axisField hR0 hr
  obtain ⟨C, hC⟩ := U.exists_orderSize_spread_le F hℓ hσ hR 1
  obtain ⟨B, hB⟩ := (hG 1).fderiv.exists_enorm_le
  obtain ⟨D, hD⟩ := exists_enorm_fderiv_fderiv_le (Z := ℝ × EuclideanSpace ℝ (Fin 3)) (hG 2)
  obtain ⟨P, hP⟩ := U.exists_enorm_path_le (F := F) hχ hℓ hσ hR
  obtain ⟨P', hP'⟩ := U.exists_enorm_iteratedFDeriv_path_le (F := F) hχ hℓ hσ hR 1
  obtain ⟨S, hS⟩ := U.exists_enorm_fderiv_state_le (F := F) hχ hℓ hσ hR
  refine ⟨C * (B * P + D * (P' + S * P)), fun A a hA ha v hv hv' => ?_⟩
  set α := U.average (F.forms.orderSize 1 A) v.2
  set β := U.average (F.forms.orderSize 1 a) v.2
  set γ := U.average (fun x => ‖a x‖ₑ) v.2
  have hγ : γ ≤ β := lintegral_mono fun s => F.forms.enorm_le_orderSize 1 a _
  have h0 := hP a ha v hv hv'
  have hp : DifferentiableAt ℝ (U.path F χ a) v :=
    (U.contDiff_path hχ ha).differentiable (by simp) v
  have h1 : ‖fderiv ℝ (fun v => ((0 : EuclideanSpace ℝ (Fin 3)), U.path F χ a v)) v‖ₑ ≤ P' * β := by
    refine le_trans (le_of_eq ?_) (hP' a ha v hv hv')
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one,
      ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) v).prodMk hp.hasFDerivAt).fderiv,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [ENNReal.coe_mul, mul_assoc]
  refine hC _ (U.isShellFunction_termDeriv hχ hR0 hr hA ha) v hv hv' _ fun i hi => ?_
  rw [ENNReal.coe_add, add_mul]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · refine le_add_right ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm, ENNReal.coe_mul, mul_assoc]
    refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' (hB _) (h0.trans ?_))
    exact mul_le_mul' le_rfl (hγ.trans le_self_add)
  · refine le_add_left ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm, ENNReal.coe_mul, mul_assoc]
    refine (hD (U.state F χ A) (fun v => (0, U.path F χ a v)) v
      ((U.contDiff_state hχ hA).differentiable (by simp) v)
      ((differentiableAt_const _).prodMk hp)).trans (mul_le_mul' le_rfl ?_)
    refine (add_le_add h1 (mul_le_mul' (hS A hA v hv hv') h0)).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul]
    refine add_le_add (mul_le_mul' le_rfl le_self_add) ?_
    calc S * (1 + α) * (P * γ) = S * P * (γ + α * γ) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add hγ le_rfl)

/-- **A section nearly intertwines the terms** of two connections. -/
theorem exists_enorm_mul_circleTerm_sub_le (hℓ : 0 < ℓ) (hc : 0 < c) (hR0 : 0 < R) (hσ : σ < R / 2)
    (hR : R < ρ) (hr : 0 < r) : ∃ C : ℝ≥0, ∀ A B f, F.IsConnection A → F.IsConnection B →
      F.IsSmooth f → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R →
        ‖WithLp.toLp 2 fun i => f (U.map v) * U.circleTerm F R r B (U.map v) i -
          U.circleTerm F R r A (U.map v) i * f (U.map v)‖ₑ ≤
            C * U.average (fun x => ‖F.defect A B f x‖ₑ) v.2 := by
  obtain ⟨B₀, hB₀⟩ := exists_tubePotential_le
  obtain ⟨C, hC⟩ := exists_enorm_mul_rotationAxis_sub_le hr
  refine ⟨B₀.toNNReal * (C * c.toNNReal), fun A B f hA hB hf v hv hv' => ?_⟩
  have hvd : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv, hv'.trans_lt hR⟩
  have h1 := U.enorm_read_mul_holonomy_sub_le hc.le hℓ.le hvd hA hB hf
  rw [U.lintegral_map_add hℓ hvd fun x => ‖F.defect A B f x‖ₑ] at h1
  have h2 := hC _ _ (F.read U.gauge f (U.map v)) (U.norm_holonomy hvd hA) (U.norm_holonomy hvd hB)
  rw [F.enorm_mul_sub_eq U.gauge (U.map v) _ (U.values_read_circleTerm hR0 hσ hR hr hvd hA)
    (U.values_read_circleTerm hR0 hσ hR hr hvd hB), ← U.holonomy_map hvd, ← U.holonomy_map hvd,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, enorm_smul, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' ?_ (h2.trans ?_)
  · rw [← ofReal_norm, norm_neg]
    exact ENNReal.ofReal_le_ofReal (hB₀ R hR0 v.2).2
  · rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl h1

end FlatTube

end FurtherProofs.InstantonKnot
