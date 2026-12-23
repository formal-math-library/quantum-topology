/-
Stability of the standard connection on the projective plane, in terms of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Perturbed

/-!
# Stability for another metric

On the projective plane with a metric close to that of Fubini and Study, and with the same volume, a
connection which almost solves the equation of anti-self-duality with a small term is close to a
solution.  Here everything is measured with the other metric.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.defect_components`: the failure of a section to
  carry one connection to another, for another metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gaugeTransform_near_of_stretch`: the
  stability.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {G : T.Stretch} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M}

namespace QuaternionBundle

omit [FiniteDimensional ℝ E] in
/-- The failure of a section to carry one connection to another, for another metric. -/
theorem defect_components (f : M → ℍ[ℝ]) :
    (F.stretch G).defect (G.components A) (G.components B) f = G.components (F.defect A B f) := by
  funext x
  ext i : 1
  have h : (F.stretch G).deriv i f x = ∑ j, G.toFun x i j • F.deriv j f x :=
    F.toMetricBundle.deriv_stretch G i f x
  simp only [defect_apply, h, G.components_apply, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- The length of a one-form for a metric close to the given one. -/
private theorem norm_components_le (hG : ∀ i j, |G.toFun x i j| ≤ 2)
    (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : ‖G.components a x‖ ≤ 16 * ‖a x‖ := by
  have h := G.norm_componentMap_le (V := ℍ[ℝ]) zero_le_two hG
  rw [← G.componentMap_apply a x]
  refine ((G.componentMap ℍ[ℝ] x).le_opNorm (a x)).trans
    (mul_le_mul_of_nonneg_right (h.trans ?_) (norm_nonneg _))
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4]
  norm_num

/-- The distance of the curvatures for a metric close to the given one. -/
private theorem sum_norm_curvature_sub_sq_le (hG : ∀ i j, |G.toFun x i j| ≤ 2)
    (hA : F.forms.IsSmoothAt A x) (hB : F.forms.IsSmoothAt B x) :
    ∑ i, ∑ j, ‖(F.stretch G).curvature (G.components A) i j x -
        (F.stretch G).curvature (G.components B) i j x‖ ^ 2 ≤
      4096 * ∑ i, ∑ j, ‖F.curvature A i j x - F.curvature B i j x‖ ^ 2 := by
  set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => F.curvature A i j x - F.curvature B i j x with hΦ
  have h1 (i j : Fin 4) : ‖(F.stretch G).curvature (G.components A) i j x -
      (F.stretch G).curvature (G.components B) i j x‖ ^ 2 ≤ 256 * ∑ k, ∑ l, ‖Φ k l‖ ^ 2 := by
    have h2 : ‖(F.stretch G).curvature (G.components A) i j x -
        (F.stretch G).curvature (G.components B) i j x‖ ≤ ∑ k, ∑ l, 4 * ‖Φ k l‖ := by
      rw [F.curvature_stretch G hA, F.curvature_stretch G hB]
      simp only [PropertyP.rotated, ← Finset.sum_sub_distrib, ← smul_sub]
      refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (hG i k) (hG j l) (abs_nonneg _)
        zero_le_two).trans_eq (by norm_num)) (norm_nonneg _)
    have h3 (a : Fin 4 → ℝ) : (∑ k, a k) ^ 2 ≤ 4 * ∑ k, a k ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ((h3 _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h3 _) zero_le_four).trans_eq ?_
    simp only [← Finset.mul_sum, mul_pow]
    ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- **Stability of the standard connection on the projective plane** for metrics of the same volume
which are close to that of Fubini and Study. -/
theorem exists_gaugeTransform_near_of_stretch (hT : T.IsFubiniStudy)
    (hr : ∀ p, ∃ r, T.IsCosineSq p r) (hF : F.IsKaehler) : ∃ η > 0, ∃ C : ℝ, ∀ G : T.Stretch,
    (∀ x i j, |G.toFun x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η) →
    (∀ x, (G.toFun x).det = 1) → ∀ {A B τ τ' : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]},
      (F.stretch G).IsConnection A → (F.stretch G).IsConnection B →
      (F.stretch G).values.IsSmooth τ → (F.stretch G).values.IsSmooth τ' →
      ∫ x, (‖τ x‖ ^ 2 + ‖τ' x‖ ^ 2) ∂(T.stretch G).volume ≤ η →
      (∀ f, (F.stretch G).IsSmooth f →
        ∫ x, ∑ i, ‖τ x i * f x - f x * τ' x i‖ ^ 2 ∂(T.stretch G).volume ≤
          η * √(∫ x, ‖(F.stretch G).defect A B f x‖ ^ 4 ∂(T.stretch G).volume)) →
      (∀ i x, (F.stretch G).selfDualCurvature B i x + τ' x i.succ = 0) →
      ∀ ε ≤ η, ∫ x, ∑ i, ‖(F.stretch G).selfDualCurvature A i x + τ x (Fin.succ i)‖ ^ 2
        ∂(T.stretch G).volume ≤ ε →
      ∃ u ∈ (F.stretch G).gaugeGroup,
        ∫ x, ∑ i, ∑ j, ‖(F.stretch G).curvature ((F.stretch G).gaugeTransform u A) i j x -
          (F.stretch G).curvature B i j x‖ ^ 2 ∂(T.stretch G).volume ≤ C * ε ∧
        ∫ x, ‖(F.stretch G).gaugeTransform u A x - B x‖ ^ 2 ∂(T.stretch G).volume ≤ C * ε ∧
        ∫ x, ‖(F.stretch G).gaugeTransform u A x - B x‖ ^ 4 ∂(T.stretch G).volume ≤ C * ε ^ 2 := by
  obtain ⟨κ, hκ, C, h⟩ := exists_gaugeTransform_near_of_term hT hr hF
  obtain ⟨K, hK⟩ := T.exists_integral_norm_pow_four_le
  have hη : 0 < min 1 (min κ (κ / (256 * √K + 1))) := by positivity
  refine ⟨_, hη, 65536 * |C|, fun G hG hdet A B τ τ' hA hB hτ hτ' hττ' hvar hB' ε hε hAε => ?_⟩
  set η := min 1 (min κ (κ / (256 * √K + 1)))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η * (256 * √K + 1) ≤ κ := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _))
  have hG2 (x : M) (i j : Fin 4) : |G.toFun x i j| ≤ 2 := by
    have h1 := PropertyP.IsNearOne.abs_apply_le (hG x) i j
    linarith
  have hvol : (T.stretch G).volume = T.volume := by
    rw [G.volume_stretch]
    simp [hdet]
  rw [hvol] at hττ' hAε ⊢
  simp only [hvol] at hvar
  obtain ⟨A, rfl⟩ : ∃ A₀, G.components A₀ = A := ⟨_, G.components_components_inv A⟩
  obtain ⟨B, rfl⟩ : ∃ B₀, G.components B₀ = B := ⟨_, G.components_components_inv B⟩
  rw [F.isConnection_components] at hA hB
  have hK0 {V : Type} [Zero V] {p : M → V} : HasCompactSupport p :=
    HasCompactSupport.of_compactSpace p
  have hmem {τ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hτ : (F.stretch G).values.IsSmooth τ)
      (i : Fin 4) : MemLp (fun x => τ x i) 2 T.volume := by
    have h1 := hτ.memLp 2 (HasCompactSupport.of_compactSpace τ)
    rw [hvol] at h1
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' h1
  have hsq {g : Fin 4 → M → ℍ[ℝ]} (hg : ∀ i, MemLp (g i) 2 T.volume) :
      Integrable (fun x => ∑ i, ‖g i x‖ ^ 2) T.volume :=
    integrable_finsetSum _ fun i _ => (hg i).integrable_norm_pow two_ne_zero
  have hfour {Q : MetricBundle T (PiLp 2 fun _ : Fin 4 => ℍ[ℝ])}
      {w : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hw : Q.IsSmooth w) :
      Integrable (fun x => ‖w x‖ ^ 4) T.volume :=
    ((hw.contMDiff_norm_sq.continuous.pow 2).integrable_of_hasCompactSupport hK0).congr
      (.of_forall fun x => (pow_mul _ 2 2).symm)
  have hle (g : Fin 4 → ℍ[ℝ]) : ∑ i : Fin 3, ‖g i.succ‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsmall : ∫ x, ∑ i : Fin 3, (‖τ x i.succ‖ ^ 2 + ‖τ' x i.succ‖ ^ 2) ∂T.volume ≤ κ := by
    have h1 {τ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hτ : (F.stretch G).values.IsSmooth τ) :
        Integrable (fun x => ‖τ x‖ ^ 2) T.volume :=
      hτ.contMDiff_norm_sq.continuous.integrable_of_hasCompactSupport hK0
    refine le_trans (integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ =>
      by positivity) ((h1 hτ).add (h1 hτ')) (.of_forall fun x => ?_)) (hττ'.trans hη2)
    show ∑ i : Fin 3, (‖τ x i.succ‖ ^ 2 + ‖τ' x i.succ‖ ^ 2) ≤ ‖τ x‖ ^ 2 + ‖τ' x‖ ^ 2
    rw [Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact add_le_add (hle _) (hle _)
  have hmul (f : M → ℍ[ℝ]) (hf : F.IsSmooth f) :
      ∫ x, ∑ i : Fin 3, ‖τ x i.succ * f x - f x * τ' x i.succ‖ ^ 2 ∂T.volume ≤
        κ * ∫ x, (‖F.defect A B f x‖ ^ 2 +
          ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume := by
    set w := F.defect A B f
    have hw : (F.between hA hB).forms.IsSmooth w := by
      have hf' : (F.between hA hB).IsSmooth f := hf
      have h1 := MetricBundle.isSmooth_gradient hf'
      rwa [gradient_between] at h1
    have h1 (i : Fin 4) : MemLp (fun x => τ x i * f x - f x * τ' x i) 2 T.volume :=
      ((hf.memLp ∞ hK0).mul (hmem hτ i)).sub ((hmem hτ' i).mul (hf.memLp ∞ hK0))
    have h2 : ∫ x, ∑ i : Fin 3, ‖τ x i.succ * f x - f x * τ' x i.succ‖ ^ 2 ∂T.volume ≤
        ∫ x, ∑ i, ‖τ x i * f x - f x * τ' x i‖ ^ 2 ∂T.volume :=
      integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (hsq h1) (.of_forall fun x => hle fun i => τ x i * f x - f x * τ' x i)
    have h3 : ∫ x, ‖(F.stretch G).defect (G.components A) (G.components B) f x‖ ^ 4 ∂T.volume ≤
        256 ^ 2 * ∫ x, ‖w x‖ ^ 4 ∂T.volume := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x => by positivity) ((hfour hw).const_mul _)
        (.of_forall fun x => ?_)
      rw [defect_components]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_components_le (hG2 x) w) 4).trans_eq ?_
      ring
    have h4 := (Real.sqrt_le_sqrt h3).trans_eq
      ((Real.sqrt_mul (by positivity) _).trans (congrArg (· * _) (Real.sqrt_sq (by norm_num))))
    have h5 := Real.sqrt_le_sqrt (hK _ hw)
    set J := ∫ x, (‖w x‖ ^ 2 + ‖(F.between hA hB).forms.gradient w x‖ ^ 2) ∂T.volume
    have hJ : 0 ≤ J := integral_nonneg fun x => by positivity
    rw [Real.sqrt_mul K.coe_nonneg, Real.sqrt_sq hJ] at h5
    refine h2.trans ((hvar f hf).trans ((mul_le_mul_of_nonneg_left
      (h4.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))) hη.le).trans ?_))
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hJ
    linarith
  obtain ⟨u, hu, h1, h2, h3⟩ := h G (fun x i j => (hG x i j).trans hη2) hA hB
    (τ := fun i x => τ x i.succ) (τ' := fun i x => τ' x i.succ)
    (fun i => ⟨hmem hτ _, hmem hτ' _⟩) hsmall hmul hB' ε (hε.trans hη2) hAε
  have hε0 : 0 ≤ ε := (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _).trans hAε
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) hε0
  have h5 := mul_nonneg (abs_nonneg C) hε0
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
  have hA' := hA.gaugeTransform hu
  set A' := F.gaugeTransform u A
  have h7 (x : M) : ‖G.components A' x - G.components B x‖ ≤ 16 * ‖A' x - B x‖ := by
    refine le_of_eq_of_le ?_ (norm_components_le (hG2 x) fun x => A' x - B x)
    rw [← G.componentMap_apply, ← G.componentMap_apply, ← G.componentMap_apply, map_sub]
  have h8 : Continuous fun x => ‖A' x - B x‖ ^ 2 := (hA'.1.sub hB.1).contMDiff_norm_sq.continuous
  have h9 : Integrable (fun x => ∑ i, ∑ j, ‖F.curvature A' i j x - F.curvature B i j x‖ ^ 2)
      T.volume := by
    refine (((isSmooth_curvatureForm hA'.1).sub
      (isSmooth_curvatureForm hB.1)).contMDiff_norm_sq.continuous.integrable_of_hasCompactSupport
        hK0).congr (.of_forall fun x => ?_)
    simp only [PiLp.norm_sq_eq_of_L2]
    rfl
  refine ⟨u, hu, ?_⟩
  rw [F.gaugeTransform_components G u A]
  refine ⟨?_, ?_, ?_⟩
  · refine (integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _) (h9.const_mul 4096) (.of_forall fun x =>
        sum_norm_curvature_sub_sq_le (hG2 x) (hA'.1.isSmoothAt x) (hB.1.isSmoothAt x))).trans ?_
    rw [integral_const_mul]
    linarith
  · refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
      ((h8.integrable_of_hasCompactSupport hK0).const_mul (16 ^ 2)) (.of_forall fun x =>
        (pow_le_pow_left₀ (norm_nonneg _) (h7 x) 2).trans_eq (mul_pow _ _ _))).trans ?_
    rw [integral_const_mul]
    linarith
  · refine (integral_mono_of_nonneg (.of_forall fun x => by positivity)
      ((hfour (hA'.1.sub hB.1)).const_mul (16 ^ 4)) (.of_forall fun x =>
        (pow_le_pow_left₀ (norm_nonneg _) (h7 x) 4).trans_eq (mul_pow _ _ _))).trans ?_
    rw [integral_const_mul]
    linarith

end QuaternionBundle

end FurtherProofs.InstantonKnot
