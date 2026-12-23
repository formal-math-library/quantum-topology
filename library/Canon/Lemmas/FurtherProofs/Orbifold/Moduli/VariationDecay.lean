/-
Exponential decay of solutions of the linearised equation over the cylinder of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ForcedDecay
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearDecay
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NondegenerateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.StripOrders
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.VelocityForm

/-!
# Solutions of the linearised equation over orbifolds decay

Let a connection over the cylinder of a closed three-orbifold tend to non-degenerate connections at
both ends.  The solutions of the linearised equation with gauge fixing in `L²` decay exponentially
there if its right side does.  By elliptic regularity on strips of the cylinder all their
derivatives decay at the same rate.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds.exists_orderSize_le`: the decay.
* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds.isVariation`: the same without a right
  side.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace formBracket norm_formBracket_le)
open FurtherProofs.InstantonKnot
  (consForm exists_integral_le_exp_of_add headForm norm_headForm norm_tailForm_le pathForm timeSlice
  valueSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A b : ℝ × N → FormSpace}

/-- Exponential decay at one end of the line, in terms of integrals over intervals. -/
private theorem exists_setIntegral_le_exp {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (hi : Integrable g)
    {σ : ℝ} (hσ : |σ| = 1) {c C R : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ≥ R, ∫ s in Ioi t, g (σ * s) ≤ C * Real.exp (-c * t)) : ∃ C' : ℝ, ∀ t, 0 ≤ σ * t →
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
  refine ⟨|C| * Real.exp c + Real.exp (c * (R + 1)) * ∫ s, g s, fun t ht => ?_⟩
  have ht' : |t| = σ * t := by rw [← abs_of_nonneg ht, abs_mul, hσ, one_mul]
  rw [add_mul]
  rcases lt_or_ge (σ * t) (R + 1) with h6 | h6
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
    · have h7 : Real.exp (-c * (σ * t - 1)) = Real.exp c * Real.exp (-c * |t|) := by
        rw [← Real.exp_add, ht']
        ring_nf
      rw [h7, ← mul_assoc]
      gcongr
      exact le_abs_self C

omit [SecondCountableTopology N] in
/-- Bounds by the averages of a slice term and by a constant hold in `L²`. -/
private theorem exists_norm_le_of_enorm_le [I.Boundaryless] (S : SliceTerm F) : ∃ C : ℝ≥0,
    ∀ (v u : SmoothSection F.imaginaryPairs) (K G : ℝ≥0),
      (∀ x, ‖v x‖ₑ ≤ K * (‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x) + G) →
        ‖v‖ ≤ C * (K * ‖u‖ + G) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = T.volume univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))⟩
  refine ⟨max (1 + S.majorant.bound) c, fun v u K G h => ?_⟩
  have hu : Measurable fun y => ‖u y‖ₑ := by
    simpa only [← ofReal_norm] using u.isSmooth.continuous_norm.measurable.ennreal_ofReal
  have hm := hu.add (S.majorant.measurable hu)
  have h2 := (eLpNorm_enorm u).trans u.eLpNorm_eq
  have h3 := (eLpNorm_add_le hu.aestronglyMeasurable (S.majorant.measurable hu).aestronglyMeasurable
    one_le_two).trans (add_le_add h2.le ((S.majorant.eLpNorm_le hu one_le_two).trans_eq
      (congrArg _ h2)))
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := T.volume) (c := K)
    (f := fun x => K * (‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x))
    (g := fun x => ‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x) (.of_forall fun x => by simp) 2
  have h4 := v.eLpNorm_eq.symm.trans_le ((eLpNorm_mono_enorm (g := fun x =>
    (K * (‖u x‖ₑ + S.majorant.toFun (fun y => ‖u y‖ₑ) x) + G : ℝ≥0∞)) fun x => by
      rw [enorm_eq_self]
      exact h x).trans ((eLpNorm_add_le (hm.const_mul _).aestronglyMeasurable
        (measurable_const (a := (G : ℝ≥0∞))).aestronglyMeasurable one_le_two).trans
          (add_le_add (h1.trans (mul_le_mul_right h3 _))
            (eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top).le)))
  rw [← hc, enorm_eq_self] at h4
  simp only [enorm_eq_nnnorm] at h4
  have h5 : ‖v‖₊ ≤ K * (‖u‖₊ + S.majorant.bound * ‖u‖₊) + G * c := by exact_mod_cast h4
  have h6 : ‖v‖₊ ≤ max (1 + S.majorant.bound) c * (K * ‖u‖₊ + G) := by
    refine h5.trans (Eq.trans_le (b := (1 + S.majorant.bound) * (K * ‖u‖₊) + c * G) (by ring) ?_)
    rw [mul_add]
    gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  exact_mod_cast h6

/-- The square of a one-form over a cylinder as an integral over the line. -/
private theorem setIntegral_norm_sq [I.Boundaryless] (hb : F.cylinder.IsConnection b)
    (h : MemLp b 2 T.cylinder.volume) :
    Integrable (fun t => ‖hb.isSmooth_pair.path t‖ ^ 2) ∧ ∀ s : Set ℝ,
      ∫ p in s ×ˢ univ, ‖b p‖ ^ 2 ∂T.cylinder.volume = ∫ t in s, ‖hb.isSmooth_pair.path t‖ ^ 2 := by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  have h1 (t : ℝ) : ‖hb.isSmooth_pair.path t‖ ^ 2 = ∫ y, ‖b (t, y)‖ ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (.of_forall fun y => congrArg (· ^ 2) (hb.norm_pair (t, y)))
  have h2 := h.integrable_norm_pow two_ne_zero
  rw [T.volume_cylinder] at h2 ⊢
  refine ⟨by simpa only [h1] using h2.integral_prod_left, fun s => ?_⟩
  simp only [h1]
  rw [setIntegral_prod _ h2.integrableOn, Measure.restrict_univ]

section Slices

variable [I.Boundaryless] (hb : F.cylinder.IsConnection b) {g : ℝ × N → FormSpace}
  (h : ∀ p, F.cylinder.deformation A b p + S.line.deriv A b p = g p)

include h in
/-- The linearised equation in terms of the symbol. -/
private theorem sum_deriv_eq (p : ℝ × N) :
    ∑ k, valueSymbol ℍ[ℝ] k (F.cylinder.forms.deriv k b p) = g p - (formBracket (A p) (b p) +
      headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice b p.1) p.2)) := by
  rw [← h p, QuaternionBundle.deformation_eq, line_deriv, add_assoc, add_sub_cancel_right]

include h in
/-- The linearised equation on the slices, near the connection `X`. -/
private theorem consForm_deriv_add_hessian (hX : F.IsConnection X) (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 hb.pair p +
      S.hessian hX (hb.isSmooth_pair.path p.1) p.2).1 =
        g p - (formBracket (A p - headForm 3 ℍ[ℝ] (X p.2)) (b p) +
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
      S.hessian hX (hb.isSmooth_pair.path t) y‖ₑ ≤ ((32 + S.bound) * ε : ℝ≥0) *
        (‖b (t, y)‖ₑ + S.majorant.toFun (fun z => ‖b (t, z)‖ₑ) y) + ‖g (t, y)‖ₑ := by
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
  rw [consForm_deriv_add_hessian hb h hX (t, y)] at h3
  refine (enorm_eq_iff_norm_eq.2 h3.symm).trans_le ((enorm_sub_le ..).trans ?_)
  rw [add_comm]
  refine add_le_add_left ((enorm_add_le _ _).trans
    ((add_le_add h2 ((enorm_eq_iff_norm_eq.2 (norm_headForm _)).trans_le h1)).trans ?_)) _
  push_cast
  calc _ = 32 * ε * ‖b (t, y)‖ₑ + S.bound * ε * M := by ring
    _ ≤ (32 + S.bound) * ε * ‖b (t, y)‖ₑ + (32 + S.bound) * ε * M := by
      gcongr
      exacts [le_self_add, le_add_self]
    _ = _ := by ring

include h in
/-- The error in `L²`. -/
private theorem exists_norm_path_le : ∃ C : ℝ≥0, ∀ (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (hX : F.IsConnection X) (t : ℝ) (ε G : ℝ≥0), F.cylinder.IsConnection A →
      (∀ y, ‖A (t, y) - headForm 3 ℍ[ℝ] (X y)‖ ≤ ε) → (∀ y, ‖g (t, y)‖ ≤ G) →
        ‖hb.isSmooth_pair.cylinder_deriv_zero.path t + S.hessian hX (hb.isSmooth_pair.path t)‖ ≤
          C * (ε * ‖hb.isSmooth_pair.path t‖ + G) := by
  obtain ⟨C, hC⟩ := S.exists_norm_le_of_enorm_le
  refine ⟨C * (32 + S.bound), fun X hX t ε G hA hε hG => (hC _ (hb.isSmooth_pair.path t)
    ((32 + S.bound) * ε) G fun y => ?_).trans ?_⟩
  · have h2 (z : N) : ‖hb.isSmooth_pair.path t z‖ₑ = ‖b (t, z)‖ₑ :=
      enorm_eq_iff_norm_eq.2 (hb.norm_pair (t, z))
    simp only [h2]
    exact (enorm_deriv_add_hessian_le hb h hA hX hε y).trans
      (add_le_add_right (enorm_le_coe.2 (hG y)) _)
  · push_cast
    rw [mul_assoc (C : ℝ), mul_add (32 + S.bound : ℝ), mul_assoc]
    gcongr
    exact le_mul_of_one_le_left G.coe_nonneg (by linarith [S.bound.coe_nonneg])

include h in
/-- The decay in the mean at one end. -/
private theorem exists_integral_le_end [T2Space N] (hA : S.HasNondegenerateEnds A)
    (h2 : MemLp b 2 T.cylinder.volume) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {G : ℝ≥0}
    (hG : ∀ p, ‖g p‖ ≤ G * Real.exp (-δ₀ * |p.1|)) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ σ * t →
      ∫ s in Ioo (t - 1) (t + 1), ‖hb.isSmooth_pair.path s‖ ^ 2 ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨X, hX, hker, hR⟩ := hA.exists_end σ hσ
  obtain ⟨-, c, hc, hgap⟩ := (S.solvableOperator_hessian hX).exists_gap hker
  obtain ⟨C, hC⟩ := exists_norm_path_le hb h
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ2
  have hu := hb.isSmooth_pair
  have hmp : MeasurePreserving (fun s : ℝ => σ * s) volume volume :=
    ⟨measurable_const_mul σ, by
      rw [Real.map_volume_mul_left hσ0, abs_inv, hσ, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hme : MeasurableEmbedding fun s : ℝ => σ * s := measurableEmbedding_mulLeft₀ hσ0
  obtain ⟨hi, -⟩ := setIntegral_norm_sq hb h2
  have hH : F.imaginaryPairs.cylinder.IsSmooth fun p => S.hessian hX (hu.path p.1) p.2 :=
    (QuaternionBundle.isSmooth_hessian_path hX.1 hu).add (S.isSmooth_hessianTerm_path hX hu)
  obtain ⟨δ, hδ, C₁, R₁, h5⟩ := exists_integral_le_exp_of_add (D := σ • S.hessian hX)
    (fun v w => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        S.isSymmetric_hessian hX]) hc
    (fun v => by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      exact hgap v) (u := fun s => hu.path (σ * s))
    (u' := fun s => σ • hu.cylinder_deriv_zero.path (σ * s))
    (fun s => (hu.hasDerivAt_path (σ * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul σ))
    ((hu.cylinder_deriv_zero.continuous_path.comp (continuous_const_mul σ)).const_smul σ)
    ((hH.continuous_path.comp (continuous_const_mul σ)).const_smul σ)
    ((hmp.integrable_comp_emb hme).2 hi) hδ₀ (K := C * G) fun η hη => by
      obtain ⟨R, hR⟩ := hR (η / (C + 1)) (by positivity)
      refine ⟨max R 0, fun s hs => ?_⟩
      obtain ⟨hs, hs0⟩ := max_lt_iff.1 hs
      have h3 : σ * (σ * s) = s := by rw [← mul_assoc, hσ2, one_mul]
      have h4 : |σ * s| = s := by rw [abs_mul, hσ, one_mul, abs_of_pos hs0]
      rw [LinearMap.smul_apply, ← smul_add, norm_smul, Real.norm_eq_abs, hσ, one_mul]
      refine (hC X hX (σ * s) (η / (C + 1)).toNNReal (G * (Real.exp (-δ₀ * s)).toNNReal)
        hA.isConnection (fun y => ?_) fun y => ?_).trans ?_
      · rw [Real.coe_toNNReal _ (by positivity)]
        exact hR (σ * s, y) (by rwa [h3])
      · rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
        exact (hG (σ * s, y)).trans_eq (by rw [h4])
      · rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
          Real.coe_toNNReal _ (by positivity), mul_add, ← mul_assoc, ← mul_assoc]
        gcongr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  exact ⟨δ, hδ, exists_setIntegral_le_exp (fun s => sq_nonneg _) hi hσ hδ.le h5⟩

include hb h in
/-- **The decay in the mean** over strips. -/
private theorem exists_integral_strip_le [T2Space N] (hA : S.HasNondegenerateEnds A)
    (h2 : MemLp b 2 T.cylinder.volume) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {G : ℝ≥0}
    (hG : ∀ p, ‖g p‖ ≤ G * Real.exp (-δ₀ * |p.1|)) : ∃ δ > 0, δ ≤ δ₀ ∧ ∃ C : ℝ≥0, ∀ t,
      ∫ p in Ioo (t - 1) (t + 1) ×ˢ univ, ‖b p‖ ^ 2 ∂T.cylinder.volume ≤
        (C * Real.exp (-δ * |t|)) ^ 2 := by
  obtain ⟨δ₁, hδ₁, C₁, h₁⟩ := exists_integral_le_end hb h hA h2 hδ₀ hG (σ := 1) (by simp)
  obtain ⟨δ₂, hδ₂, C₂, h₂⟩ := exists_integral_le_end hb h hA h2 hδ₀ hG (σ := -1) (by simp)
  obtain ⟨δ, hδ, hδ0, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ 2 * δ ≤ δ₁ ∧ 2 * δ ≤ δ₂ :=
    ⟨min δ₀ (min (δ₁ / 2) (δ₂ / 2)), by positivity, min_le_left _ _, by
      linarith [(min_le_right δ₀ _).trans (min_le_left (δ₁ / 2) (δ₂ / 2))], by
      linarith [(min_le_right δ₀ _).trans (min_le_right (δ₁ / 2) (δ₂ / 2))]⟩
  refine ⟨δ, hδ, hδ0, (√(|C₁| + |C₂|)).toNNReal, fun t => ?_⟩
  rw [(setIntegral_norm_sq hb h2).2, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h3 : ((2 : ℕ) : ℝ) * (-δ * |t|) = -(2 * δ) * |t| := by
    push_cast
    ring
  rw [h3]
  rcases le_total 0 t with ht | ht
  · refine (h₁ t (by simpa using ht)).trans (mul_le_mul ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hδ1) (abs_nonneg _)
  · refine (h₂ t (by simpa using ht)).trans (mul_le_mul ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hδ2) (abs_nonneg _)

include hb h in
/-- **One order of the equation** is bounded by the derivatives of the solution and of the right
side. -/
private theorem exists_orderSize_sum_deriv_le (hA : F.cylinder.IsConnection A)
    (hAK : ∀ m, ∃ K : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m A p ≤ K)
    (hg : F.cylinder.values.IsSmooth g) (m : ℕ) : ∃ K : ℝ≥0,
      ∀ (t : ℝ) (B : ℝ≥0), (∀ i ≤ m, ∀ y, F.cylinder.forms.orderSize i b (t, y) ≤ B) → ∀ y,
        F.cylinder.values.orderSize m
          (fun p => ∑ j, valueSymbol ℍ[ℝ] j (F.cylinder.forms.deriv j b p)) (t, y) ≤
            K * B + F.cylinder.values.orderSize m g (t, y) := by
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
        headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice b p.1) p.2)) + g p :=
    funext fun p => by rw [sum_deriv_eq h, neg_one_smul, neg_add_eq_sub]
  have h2 : F.cylinder.values.IsSmooth fun p => formBracket (A p) (b p) :=
    F.cylinder.isParallelPairing_formBracket.isSmooth hA.1 hb.1
  have h3 := (S.isConnectionPath_deriv hA' hb').isSmooth
  have h6 := h2.add (hP.isSmooth h3)
  rw [h1]
  refine (MetricBundle.orderSize_add_le m (h6.const_smul (-1)) hg _).trans (add_le_add_left ?_ _)
  rw [MetricBundle.orderSize_const_smul m h6, enorm_neg, enorm_one, one_mul]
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

/-- **Square integrable solutions of the linearised equation decay** with all their derivatives, if
its right side does. -/
theorem HasNondegenerateEnds.exists_orderSize_le [T2Space N] [I.Boundaryless]
    (hA : S.HasNondegenerateEnds A) (hb : F.cylinder.IsConnection b)
    (h2 : MemLp b 2 T.cylinder.volume) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hg : ∀ m, ∃ C : ℝ≥0, ∀ p,
      F.cylinder.values.orderSize m (fun p => F.cylinder.deformation A b p + S.line.deriv A b p) p ≤
        C * ENNReal.ofReal (Real.exp (-δ₀ * |p.1|))) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m b p ≤
      C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  set g := fun p => F.cylinder.deformation A b p + S.line.deriv A b p
  have hP : IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
    F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm
  have hgs : F.cylinder.values.IsSmooth g := by
    have h1 := hP.isSmooth (S.isConnectionPath_deriv hA.isConnection.isConnectionPath_timeSlice
      hb.isConnectionPath_timeSlice).isSmooth
    rw [← funext (line_deriv (S := S) (A := A) (a := b))] at h1
    exact (MetricBundle.isSmooth_iff.2 fun p => QuaternionBundle.isSmoothAt_deformation
      (hA.isConnection.1.isSmoothAt p) (hb.1.isSmoothAt p)).add h1
  choose G hG using hg
  obtain ⟨δ, hδ, hδ0, C₀, hC₀⟩ := exists_integral_strip_le hb (fun _ => rfl) hA h2 hδ₀
    (G := G 0) (g := g) fun p => by
      have h1 := hG 0 p
      rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (G 0).coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  choose D hD using exists_orderSize_sum_deriv_le hb (g := g) (fun _ => rfl) hA.isConnection
    hA.orderSize_le hgs
  refine ⟨δ, hδ, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    choose! C hC using ih
    set L := ∑ i ∈ Finset.range m, C i
    set K := ∑ i ∈ Finset.range (m + 1), D i
    set Γ := ∑ i ∈ Finset.range (m + 1), G i
    set e := (Real.exp δ).toNNReal
    obtain ⟨B, hB⟩ := F.toMetricBundle.exists_orderSize_le_strip m K
    refine ⟨B * ((K * L + Γ) * e + C₀), fun p => ?_⟩
    set x := (Real.exp (-δ * |p.1|)).toNNReal
    have hx : (x : ℝ) = Real.exp (-δ * |p.1|) := Real.coe_toNNReal _ (Real.exp_pos _).le
    refine (hB b p.1 (((K * L + Γ) * e + C₀) * x) hb.1 (fun i hi s hs b₀ hb₀ y => ?_) ?_
      p.2).trans_eq ?_
    · have h3 : (Real.exp (-δ * |s|)).toNNReal ≤ e * x := by
        rw [← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
        nlinarith [abs_sub_abs_le_abs_sub p.1 s, abs_sub_comm p.1 s]
      have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      have hK : D i ≤ K := Finset.single_le_sum (fun _ _ => zero_le) hi'
      have hΓ : F.cylinder.values.orderSize i g (s, y) ≤ (Γ * (e * x) : ℝ≥0) := by
        refine (hG i (s, y)).trans (ENNReal.coe_le_coe.2 (mul_le_mul'
          (Finset.single_le_sum (f := G) (fun _ _ => zero_le) hi') (le_trans ?_ h3)))
        exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right (neg_le_neg hδ0) (abs_nonneg s)))
      refine (hD i s (b₀ + L * (e * x)) (fun j hj z => ?_) y).trans ((add_le_add_right hΓ _).trans
        ?_)
      · rcases (hj.trans hi).lt_or_eq with hjm | rfl
        · refine (hC j hjm (s, z)).trans (ENNReal.coe_le_coe.2 (le_trans ?_ le_add_self))
          exact mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le)
            (Finset.mem_range.2 hjm)) h3
        · obtain rfl := le_antisymm hi hj
          exact (hb₀ z).trans (ENNReal.coe_le_coe.2 le_self_add)
      · norm_cast
        calc D i * (b₀ + L * (e * x)) + Γ * (e * x) ≤ K * (b₀ + L * (e * x)) + Γ * (e * x) := by
              gcongr
          _ = K * b₀ + (K * L + Γ) * e * x := by ring
          _ ≤ K * b₀ + ((K * L + Γ) * e + C₀) * x := by
            gcongr
            exact le_self_add
    · refine (hC₀ p.1).trans ?_
      rw [← hx, ← NNReal.coe_mul, ← NNReal.coe_pow, ← NNReal.coe_pow, NNReal.coe_le_coe]
      gcongr
      exact le_add_self
    · show _ = _ * (x : ℝ≥0∞)
      push_cast
      ring

/-- **Square integrable solutions of the linearised equation** without a right side decay with all
their derivatives. -/
theorem HasNondegenerateEnds.isVariation [T2Space N] [I.Boundaryless]
    (hA : S.HasNondegenerateEnds A) (hb : F.cylinder.IsConnection b)
    (h : ∀ p, F.cylinder.deformation A b p + S.line.deriv A b p = 0)
    (h2 : MemLp b 2 T.cylinder.volume) : S.IsVariation A b := by
  refine ⟨hb, h, hA.exists_orderSize_le hb h2 one_pos fun m => ⟨0, fun p => ?_⟩⟩
  rw [funext h, MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)]
  exact zero_le

end FurtherProofs.Orbifold.SliceTerm
