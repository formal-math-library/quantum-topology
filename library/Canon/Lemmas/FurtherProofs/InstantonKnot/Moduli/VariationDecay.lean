/-
Exponential decay of solutions of the linearised equation over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryChart

/-!
# Solutions of the linearised equation decay

Let a connection over the cylinder of a closed three-manifold tend to non-degenerate connections at
both ends.  The solutions of the linearised equation with gauge fixing in `L²` decay exponentially
there.  By elliptic regularity on strips of the cylinder all their derivatives decay at the same
rate.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.HasNondegenerateEnds.isVariation`: the decay.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A b : ℝ × N → FormSpace}

/-- Exponential decay at one end of the line, in terms of integrals over intervals. -/
private theorem exists_setIntegral_le_exp {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (hi : Integrable g)
    {σ : ℝ} (hσ : |σ| = 1) {c C R : ℝ} (hc : 0 ≤ c) (h : ∀ t ≥ R + 1, ∫ s in Ioi t, g (σ * s) ≤
      C * Real.exp (-c * (t - R)) * ∫ s in Ioi R, g (σ * s)) : ∃ C' : ℝ, ∀ t, 0 ≤ σ * t →
        ∫ s in Ioo (t - 1) (t + 1), g s ≤ C' * Real.exp (-c * |t|) := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ2
  have hmp : MeasurePreserving (fun s : ℝ => σ * s) volume volume :=
    ⟨measurable_const_mul σ, by
      rw [Real.map_volume_mul_left hσ0, abs_inv, hσ, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hme : MeasurableEmbedding fun s : ℝ => σ * s := measurableEmbedding_mulLeft₀ hσ0
  have hi' : Integrable fun s => g (σ * s) := (hmp.integrable_comp_emb hme).2 hi
  have hQ : 0 ≤ ∫ s, g s := integral_nonneg hg
  refine ⟨(|C| * Real.exp (c * (1 + R)) + Real.exp (c * (R + 2))) * ∫ s, g s, fun t ht => ?_⟩
  have ht' : |t| = σ * t := by rw [← abs_of_nonneg ht, abs_mul, hσ, one_mul]
  rw [add_mul, add_mul]
  rcases lt_or_ge (σ * t) (R + 2) with h6 | h6
  · refine (setIntegral_le_integral hi (.of_forall hg)).trans
      (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_right_comm, ← Real.exp_add]
    refine le_mul_of_one_le_left hQ (Real.one_le_exp ?_)
    rw [ht']
    nlinarith
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← hmp.setIntegral_preimage_emb hme]
    refine (setIntegral_mono_set hi'.integrableOn (.of_forall fun s => hg _)
      (LE.le.eventuallyLE fun s hs => ?_)).trans ((h (σ * t - 1) (by linarith)).trans ?_)
    · have h7 : |σ * (σ * s - t)| < 1 := by
        rw [abs_mul, hσ, one_mul, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      rw [mul_sub, ← mul_assoc, hσ2, one_mul] at h7
      exact show σ * t - 1 < s by linarith [(abs_lt.1 h7).1]
    · have h7 : Real.exp (-c * (σ * t - 1 - R)) =
          Real.exp (c * (1 + R)) * Real.exp (-c * |t|) := by
        rw [← Real.exp_add, ht']
        ring_nf
      rw [h7, ← mul_assoc, mul_right_comm _ (∫ s, g s)]
      gcongr
      · exact integral_nonneg fun s => hg _
      · exact le_abs_self C
      · exact (setIntegral_le_integral hi' (.of_forall fun s => hg _)).trans_eq
          (hmp.integral_comp hme g)

section Slices

variable (hb : F.cylinder.IsConnection b)
  (h : ∀ p, F.cylinder.deformation A b p + S.line.deriv A b p = 0)

omit [T2Space N] in
include h in
/-- The linearised equation in terms of the symbol. -/
private theorem sum_deriv_eq (p : ℝ × N) :
    ∑ k, valueSymbol ℍ[ℝ] k (F.cylinder.forms.deriv k b p) = -(formBracket (A p) (b p) +
      headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice b p.1) p.2)) := by
  have h1 := h p
  rw [QuaternionBundle.deformation_eq, line_deriv, add_assoc] at h1
  exact eq_neg_of_add_eq_zero_left h1

include h in
/-- The linearised equation on the slices, near the connection `X`. -/
private theorem consForm_deriv_add_hessian (hX : F.IsConnection X) (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian hX (hb.isSmooth_pair.path p.1) p.2).1 =
        -(formBracket (A p - headForm 3 ℍ[ℝ] (X p.2)) (b p) +
          headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice b p.1) p.2 -
            S.deriv X (timeSlice b p.1) p.2)) := by
  have h1 := hb.consForm_deriv_add_hessian hX.1 p
  have h3 : consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian hX (hb.isSmooth_pair.path p.1) p.2).1 =
        F.cylinder.deformation (pathForm fun _ => X) b p +
          headForm 3 ℍ[ℝ] (S.deriv X (timeSlice b p.1) p.2) := by
    rw [← h1]
    exact (congrArg (fun v => consForm 3 ℍ[ℝ] v) (add_assoc _ _ _).symm).trans
      (map_add (consForm 3 ℍ[ℝ]) _ _)
  have h4 : formBracket (pathForm (fun _ => X) p) (b p) =
    formBracket (headForm 3 ℍ[ℝ] (X p.2)) (b p) := rfl
  rw [h3, QuaternionBundle.deformation_eq, sum_deriv_eq h, map_sub formBracket, sub_apply,
    map_sub (headForm 3 ℍ[ℝ]), h4]
  abel

include h in
/-- The error of the equation on a slice where `A` is close to `X`. -/
private theorem enorm_deriv_add_hessian_le (hA : F.cylinder.IsConnection A) (hX : F.IsConnection X)
    {t : ℝ} {ε : ℝ≥0} (hε : ∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ ε) (y : N) :
    ‖F.imaginaryPairs.cylinder.deriv 0 hb.pair (t, y) +
      S.hessian hX (hb.isSmooth_pair.path t) y‖ₑ ≤ (32 + S.bound : ℝ≥0) * ε *
        (‖b (t, y)‖ₑ + S.majorant.toFun (fun z => ‖b (t, z)‖ₑ) y) := by
  set M := S.majorant.toFun (fun z => ‖b (t, z)‖ₑ) y
  have hB : F.IsConnection (timeSlice A t) := hA.isConnectionPath_timeSlice.isConnection t
  have hb' : F.IsConnection (timeSlice b t) := hb.isConnectionPath_timeSlice.isConnection t
  have h1 : ‖S.deriv (timeSlice A t) (timeSlice b t) y - S.deriv X (timeSlice b t) y‖ₑ ≤
      ε * S.bound * M := by
    have h2 := S.enorm_deriv_sub_le y hX hb' (hB.sub hX)
    rw [add_sub_cancel] at h2
    refine h2.trans (mul_le_mul' (S.majorant_le (fun z => enorm_le_coe.2 ?_) y)
      (S.majorant.mono (fun z => enorm_le_iff_norm_le.2 (norm_tailForm_le (b (t, z)))) y))
    exact (norm_tailForm_le (A (t, z) - headForm 3 ℍ[ℝ] (X z))).trans (hε z)
  have h2 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (b (t, y))‖ₑ ≤
      (32 * ε : ℝ≥0) * ‖b (t, y)‖ₑ := by
    have h3 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (b (t, y))‖ ≤
        32 * ε * ‖b (t, y)‖ := by
      refine (norm_formBracket_le _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε y) (norm_nonneg _))
        (by norm_num)
    have h4 : ‖formBracket (A (t, y) - headForm 3 ℍ[ℝ] (X y)) (b (t, y))‖₊ ≤
        32 * ε * ‖b (t, y)‖₊ := h3
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h4
  have h3 := (consForm 3 ℍ[ℝ]).norm_map (F.imaginaryPairs.cylinder.deriv 0 hb.pair (t, y) +
    S.hessian hX (hb.isSmooth_pair.path t) y).1
  rw [consForm_deriv_add_hessian hb h hX (t, y), norm_neg] at h3
  refine (enorm_eq_iff_norm_eq.2 h3.symm).trans_le ((enorm_add_le _ _).trans
    ((add_le_add h2 ((enorm_eq_iff_norm_eq.2 (norm_headForm _)).trans_le h1)).trans ?_))
  push_cast
  calc _ = 32 * ε * ‖b (t, y)‖ₑ + S.bound * ε * M := by ring
    _ ≤ (32 + S.bound) * ε * ‖b (t, y)‖ₑ + (32 + S.bound) * ε * M := by
      gcongr
      exacts [le_self_add, le_add_self]
    _ = _ := by ring

include h in
/-- The error in `L²`. -/
private theorem norm_path_le (hA : F.cylinder.IsConnection A) (hX : F.IsConnection X) {t : ℝ}
    {ε : ℝ≥0} (hε : ∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ ε) :
    ‖hb.isSmooth_pair.cylinder_deriv_zero.path t + S.hessian hX (hb.isSmooth_pair.path t)‖ ≤
      (32 + S.bound) * ε * (1 + S.majorant.bound) * ‖hb.isSmooth_pair.path t‖ := by
  have h1 := S.norm_le_of_enorm_le (K := (32 + S.bound) * ε)
    (v := hb.isSmooth_pair.cylinder_deriv_zero.path t + S.hessian hX (hb.isSmooth_pair.path t))
    (u := hb.isSmooth_pair.path t) fun y => by
      have h2 (z : N) : ‖hb.isSmooth_pair.path t z‖ₑ = ‖b (t, z)‖ₑ :=
        enorm_eq_iff_norm_eq.2 (hb.norm_pair (t, z))
      simp only [h2]
      rw [ENNReal.coe_mul]
      exact enorm_deriv_add_hessian_le hb h hA hX hε y
  exact_mod_cast h1

include h in
/-- The decay in the mean at one end. -/
private theorem exists_integral_le_end (hA : S.HasNondegenerateEnds A)
    (h2 : MemLp b 2 T.cylinder.volume) {σ : ℝ} (hσ : |σ| = 1) : ∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ σ * t →
      ∫ s in Ioo (t - 1) (t + 1), ‖hb.isSmooth_pair.path s‖ ^ 2 ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨X, hX, hker, hR⟩ := hA.exists_end σ hσ
  obtain ⟨-, c, hc, hgap⟩ := (S.solvableOperator_hessian hX).exists_gap hker
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ≥0, 0 < ε ∧
      (32 + S.bound) * ε * (1 + S.majorant.bound) ≤ c / 4 := by
    set K : ℝ≥0 := (32 + S.bound) * (1 + S.majorant.bound)
    have hK : 0 < K := by positivity
    refine ⟨(c / 4).toNNReal / K, div_pos (Real.toNNReal_pos.2 (by positivity)) hK, ?_⟩
    have h3 : (32 + S.bound) * ((c / 4).toNNReal / K) * (1 + S.majorant.bound) =
        (c / 4).toNNReal := by
      rw [mul_right_comm, mul_div_cancel₀ _ hK.ne']
    have h4 := congrArg NNReal.toReal h3
    rw [Real.coe_toNNReal _ (by positivity)] at h4
    exact_mod_cast h4.le
  obtain ⟨R, hR⟩ := hR ε hε0
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hn : IsNormalPair (σ • S.hessian hX) (σ • S.hessian hX) c := by
    refine isNormalPair_of_isSymmetric ?_ fun v => ?_
    · intro v w
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        S.isSymmetric_hessian hX]
    · rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      exact hgap v
  obtain ⟨C₁, h1⟩ := hn.exists_integral_le_exp hc
  have hu := hb.isSmooth_pair
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ2
  have hmp : MeasurePreserving (fun s : ℝ => σ * s) volume volume :=
    ⟨measurable_const_mul σ, by
      rw [Real.map_volume_mul_left hσ0, abs_inv, hσ, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hme : MeasurableEmbedding fun s : ℝ => σ * s := measurableEmbedding_mulLeft₀ hσ0
  obtain ⟨hi, -⟩ := hb.setIntegral_norm_sq h2
  have hi' : Integrable fun s => ‖hu.path (σ * s)‖ ^ 2 := (hmp.integrable_comp_emb hme).2 hi
  have hH : F.imaginaryPairs.cylinder.IsSmooth fun p => S.hessian hX (hu.path p.1) p.2 :=
    (QuaternionBundle.isSmooth_hessian_path hX.1 hu).add (S.isSmooth_hessianTerm_path hX hu)
  have hHc : Continuous fun s => (σ • S.hessian hX) (hu.path (σ * s)) :=
    (hH.continuous_path.comp (continuous_const_mul σ)).const_smul σ
  have h5 := h1 (fun s => hu.path (σ * s)) (fun s => σ • hu.cylinder_deriv_zero.path (σ * s)) R
    (fun s => (hu.hasDerivAt_path (σ * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul σ))
    ((hu.cylinder_deriv_zero.continuous_path.comp (continuous_const_mul σ)).const_smul σ) hHc hHc
    (fun s hs => ?_) hi'.integrableOn
  swap
  · rw [LinearMap.smul_apply, ← smul_add, norm_smul, Real.norm_eq_abs, hσ, one_mul]
    refine (norm_path_le hb h hA.isConnection hX fun y => hR (σ * s, y) ?_).trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
    rwa [← mul_assoc, hσ2, one_mul]
  exact ⟨c / 2, by positivity,
    exists_setIntegral_le_exp (fun s => sq_nonneg _) hi hσ (by positivity) h5⟩

include hb h in
/-- **The decay in the mean** over strips. -/
private theorem exists_integral_strip_le (hA : S.HasNondegenerateEnds A)
    (h2 : MemLp b 2 T.cylinder.volume) : ∃ δ > 0, ∃ C : ℝ≥0, ∀ t,
      ∫ p in Ioo (t - 1) (t + 1) ×ˢ univ, ‖b p‖ ^ 2 ∂T.cylinder.volume ≤
        (C * Real.exp (-δ * |t|)) ^ 2 := by
  obtain ⟨δ₁, hδ₁, C₁, h₁⟩ := exists_integral_le_end hb h hA h2 (σ := 1) (by simp)
  obtain ⟨δ₂, hδ₂, C₂, h₂⟩ := exists_integral_le_end hb h hA h2 (σ := -1) (by simp)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂ / 2, by positivity, (√(|C₁| + |C₂|)).toNNReal, fun t => ?_⟩
  rw [(hb.setIntegral_norm_sq h2).2, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h3 : ((2 : ℕ) : ℝ) * (-(min δ₁ δ₂ / 2) * |t|) = -min δ₁ δ₂ * |t| := by
    push_cast
    ring
  rw [h3]
  rcases le_total 0 t with ht | ht
  · refine (h₁ t (by simpa using ht)).trans (mul_le_mul ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _)
  · refine (h₂ t (by simpa using ht)).trans (mul_le_mul ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg _)

omit [T2Space N] in
include hb h in
/-- **One order of the equation** is bounded by the derivatives of the solution. -/
private theorem exists_orderSize_sum_deriv_le (hA : F.cylinder.IsConnection A)
    (hAK : ∀ m, ∃ K : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m A p ≤ K) (m : ℕ) : ∃ K : ℝ≥0,
      ∀ (t : ℝ) (B : ℝ≥0), (∀ i ≤ m, ∀ y, F.cylinder.forms.orderSize i b (t, y) ≤ B) → ∀ y,
        F.cylinder.values.orderSize m
          (fun p => ∑ j, valueSymbol ℍ[ℝ] j (F.cylinder.forms.deriv j b p)) (t, y) ≤ K * B := by
  choose K hK using hAK
  set L := ∑ i ∈ Finset.range (m + 1), K i
  have hL (i : ℕ) (hi : i ≤ m) (p : ℝ × N) : F.cylinder.forms.orderSize i A p ≤ L :=
    (hK i p).trans (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := K) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  obtain ⟨C, hC⟩ := F.cylinder.isParallelPairing_formBracket.exists_orderSize_le m
  obtain ⟨D, hD⟩ := S.orderSize_deriv_le m
  set R := max 1 (L * S.bound)
  have hA' := hA.isConnectionPath_timeSlice
  have hb' := hb.isConnectionPath_timeSlice
  have hP : IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
    F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm
  refine ⟨C * L + D * S.bound * R ^ m, fun t B hB y => ?_⟩
  have h1 : (fun p => ∑ j, valueSymbol ℍ[ℝ] j (F.cylinder.forms.deriv j b p)) = fun p =>
      (-1 : ℝ) • (formBracket (A p) (b p) +
        headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice b p.1) p.2)) := funext fun p => by
    rw [sum_deriv_eq h, neg_one_smul]
  have h2 : F.cylinder.values.IsSmooth fun p => formBracket (A p) (b p) :=
    F.cylinder.isParallelPairing_formBracket.isSmooth hA.1 hb.1
  have h3 := (S.isConnectionPath_deriv hA' hb').isSmooth
  rw [h1, MetricBundle.orderSize_const_smul m (h2.add (hP.isSmooth h3)), enorm_neg, enorm_one,
    one_mul]
  refine (MetricBundle.orderSize_add_le m h2 (hP.isSmooth h3) _).trans ?_
  have h4 := hC A b hA.1 hb.1 (t, y) 1 L B le_rfl (fun i hi => by simpa using hL i hi (t, y))
    (fun i hi => by simpa using hB i hi y)
  have h5 := hD (timeSlice A) (timeSlice b) t y R (B * S.bound) hA' hb' (le_max_left _ _)
    (fun i h1 hi => ?_) fun i hi => ?_
  · refine (add_le_add h4 ((hP.orderSize_le (fun v => (norm_headForm v).le) m h3 (t, y)).trans
      h5)).trans_eq ?_
    push_cast
    ring
  · refine (S.majorant_le (c := L) (fun z => (F.toMetricBundle.isParallel_tailForm.orderSize_le
      norm_tailForm_le i hA.1 (t, z)).trans (hL i hi (t, z))) y).trans ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_pow, ENNReal.coe_le_coe]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) (by omega))
  · refine (S.majorant_le (c := B) (fun z => (F.toMetricBundle.isParallel_tailForm.orderSize_le
      norm_tailForm_le i hb.1 (t, z)).trans (hB i hi z)) y).trans ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact le_mul_of_one_le_right' (one_le_pow₀ (le_max_left _ _))

end Slices

/-- **Square integrable solutions of the linearised equation decay** with all their derivatives. -/
theorem HasNondegenerateEnds.isVariation (hA : S.HasNondegenerateEnds A)
    (hb : F.cylinder.IsConnection b)
    (h : ∀ p, F.cylinder.deformation A b p + S.line.deriv A b p = 0)
    (h2 : MemLp b 2 T.cylinder.volume) : S.IsVariation A b := by
  obtain ⟨δ, hδ, C₀, hC₀⟩ := exists_integral_strip_le hb h hA h2
  choose D hD using exists_orderSize_sum_deriv_le hb h hA.isConnection hA.orderSize_le
  refine ⟨hb, h, δ, hδ, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    choose! C hC using ih
    set L := ∑ i ∈ Finset.range m, C i
    set K := ∑ i ∈ Finset.range (m + 1), D i
    set e := (Real.exp δ).toNNReal
    obtain ⟨B, hB⟩ := F.toMetricBundle.exists_orderSize_le_strip m K
    refine ⟨B * (K * (L * e) + C₀), fun p => ?_⟩
    set x := (Real.exp (-δ * |p.1|)).toNNReal
    have hx : (x : ℝ) = Real.exp (-δ * |p.1|) := Real.coe_toNNReal _ (Real.exp_pos _).le
    refine (hB b p.1 ((K * (L * e) + C₀) * x) hb.1 (fun i hi s hs b₀ hb₀ y => ?_) ?_
      p.2).trans_eq ?_
    · have hK : D i ≤ K := Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      refine (hD i s (b₀ + L * (e * x)) (fun j hj z => ?_) y).trans ?_
      · rcases (hj.trans hi).lt_or_eq with hjm | rfl
        · have h3 : (Real.exp (-δ * |s|)).toNNReal ≤ e * x := by
            rw [← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
            nlinarith [abs_sub_abs_le_abs_sub p.1 s, abs_sub_comm p.1 s]
          refine (hC j hjm (s, z)).trans (ENNReal.coe_le_coe.2 (le_trans ?_ le_add_self))
          exact mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le)
            (Finset.mem_range.2 hjm)) h3
        · obtain rfl := le_antisymm hi hj
          exact (hb₀ z).trans (ENNReal.coe_le_coe.2 le_self_add)
      · norm_cast
        calc D i * (b₀ + L * (e * x)) ≤ K * (b₀ + L * (e * x)) := mul_le_mul' hK le_rfl
          _ = K * b₀ + K * (L * e) * x := by ring
          _ ≤ K * b₀ + (K * (L * e) + C₀) * x := by
            gcongr
            exact le_self_add
    · refine (hC₀ p.1).trans ?_
      rw [← hx, ← NNReal.coe_mul, ← NNReal.coe_pow, ← NNReal.coe_pow, NNReal.coe_le_coe]
      gcongr
      exact le_add_self
    · show _ = _ * (x : ℝ≥0∞)
      push_cast
      ring

end FurtherProofs.InstantonKnot.SliceTerm
