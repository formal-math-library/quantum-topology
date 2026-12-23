/-
One-forms of functions along closed curves over the complement of a link, with bounds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Spread
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Boxes
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Forms

/-!
# Bounds of one-forms of functions along closed curves

A function along the loops of a system over the complement of a link, with support in a box, is a
one-form on the manifold.  This form and its covariant derivatives are bounded by powers of the size
of the system.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.exists_enorm_spread_le_of_hasSize`.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_orderSize_spread_le_of_hasSize`.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open SingularInstanton Set Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivatives of the inverse of a function. -/
private theorem exists_isPointBound_inv (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (f : ℝ × Plane → ℝ) (z : ℝ × Plane) (B : ℝ≥0), IsPointBound m f z B → 1 ≤ B →
      1 ≤ B * f z → IsPointBound m (fun y => (f y)⁻¹) z (C * B ^ (2 * m + 1)) := by
  set K := ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (fun x : ℝ => x⁻¹) 1‖₊
  have hK : IsPointBound m (fun x : ℝ => x⁻¹) 1 K :=
    ⟨contDiffAt_inv ℝ one_ne_zero, fun {l} hl => Finset.single_le_sum
      (f := fun l => ‖iteratedFDeriv ℝ l (fun x : ℝ => x⁻¹) 1‖₊) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩
  refine ⟨m.factorial * K * 2 ^ m, fun f z B hf hB h => ?_⟩
  have h0 : 0 < f z := pos_of_mul_pos_right (one_pos.trans_le h) B.2
  have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ (f z)⁻¹ : ℝ →L[ℝ] ℝ)‖₊ ≤ B := by
    refine (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (f z)⁻¹).trans ?_
    rw [Real.norm_of_nonneg (inv_pos.2 h0).le, inv_le_iff_one_le_mul₀ h0]
    exact h
  have h2 := hf.clm (ContinuousLinearMap.lsmul ℝ ℝ (f z)⁻¹)
  have h3 : (ContinuousLinearMap.lsmul ℝ ℝ (f z)⁻¹) (f z) = 1 := inv_mul_cancel₀ h0.ne'
  refine (((IsPointBound.comp (h3.symm ▸ hK) h2).clm
    (ContinuousLinearMap.lsmul ℝ ℝ (f z)⁻¹)).congr (.of_forall fun y => ?_)).mono ?_
  · show (f y)⁻¹ = (f z)⁻¹ * ((f z)⁻¹ * f y)⁻¹
    rw [mul_inv, inv_inv, inv_mul_cancel_left₀ h0.ne']
  · have h4 : 1 + ‖(ContinuousLinearMap.lsmul ℝ ℝ (f z)⁻¹ : ℝ →L[ℝ] ℝ)‖₊ * B ≤ 2 * B ^ 2 := by
      rw [two_mul, sq]
      exact add_le_add (one_le_mul_of_one_le_of_one_le hB hB) (mul_le_mul_left h1 B)
    refine (mul_le_mul' h1 (mul_le_mul_right (pow_le_pow_left₀ zero_le h4 m) _)).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, pow_succ]
    ring

set_option maxSynthPendingDepth 3 in
/-- The derivatives of a one-form dual to a field, with conjugated values. -/
private theorem exists_isPointBound_dual (m : ℕ) : ∃ C : ℝ≥0, ∀ (ρ : ℝ × Plane → ℝ)
    (u : ℝ × Plane → ℍ[ℝ]) (c : Fin 3 → ℝ × Plane → ℝ × Plane →L[ℝ] ℝ)
    (w : ℝ × (ℝ × Plane) → ℍ[ℝ]) (t : ℝ) (z : ℝ × Plane) (P Q U D : ℝ≥0),
      IsPointBound m ρ z P → IsPointBound m u z U → (∀ i, IsPointBound m (c i) z Q) →
        IsPointBound m w (t, z) D → IsPointBound m (fun y : ℝ × (ℝ × Plane) =>
          ρ y.2 • WithLp.toLp 2 fun i => c i y.2 (1, 0) • (u y.2 * w y * star (u y.2))) (t, z)
            (C * P * Q * U ^ 2 * D) := by
  let Λ (i : Fin 3) : ℍ[ℝ] →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm : (Fin 3 → ℍ[ℝ]) →L[ℝ] _) ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℍ[ℝ]) i
  let ν := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  let e := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Plane)
  refine ⟨2 ^ m * ∑ i, ‖Λ i‖₊ * (2 ^ m * (‖e‖₊ * (‖ν‖₊ * (2 ^ m * (‖ν‖₊ * (2 ^ m *
    ‖PropertyP.conjugation‖₊)))))), fun ρ u c w t z P Q U D hρ hu hc hw => ?_⟩
  have h0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × Plane → W} {B : ℝ≥0}
      (hf : IsPointBound m f z B) : IsPointBound m (fun w : ℝ × (ℝ × Plane) => f w.2) (t, z) B :=
    IsPointBound.comp_clm (L := .snd ℝ ℝ (ℝ × Plane)) (ContinuousLinearMap.norm_snd_le ..) hf
  have h1 := ((h0 hu).bilinear ν hw).bilinear ν ((h0 hu).clm PropertyP.conjugation)
  have h2 := (h0 hρ).smul (IsPointBound.sum (s := Finset.univ) fun i _ =>
    (((h0 (hc i)).clm e).smul h1).clm (Λ i))
  refine (h2.congr (.of_forall fun y => congrArg (ρ y.2 • ·) ?_)).mono (le_of_eq ?_)
  · refine PiLp.ext fun j => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact ((Finset.sum_pi_single (M := fun _ : Fin 3 => ℍ[ℝ]) j (fun i => c i y.2 (1, 0) •
      (u y.2 * w y * star (u y.2))) Finset.univ).trans (if_pos (Finset.mem_univ j))).symm
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end FurtherProofs.InstantonKnot

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} [T2Space N] [BoundarylessManifold I N]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [BoundarylessManifold I N] in
/-- The norm of the one-form dual to the velocity. -/
private theorem norm_dual_le {q : ℝ × Plane → N} {s : Set (ℝ × Plane)} (g : LoopGauge F q s)
    {z : ℝ × Plane} {M : ℝ≥0} (hM : ∀ i, |T.coeff i (q z) (velocity I q z)| ≤ M) (v : ℍ[ℝ]) :
    ‖g.dual z v‖ₑ ≤ (2 * M : ℝ≥0) * ‖v‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe]
  push_cast
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [g.dual_apply, norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs]
  have h1 (i : Fin 3) : |T.coeff i (q z) (velocity I q z)| ^ 2 * ‖v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) (sq_nonneg _)
  nlinarith [h1 0, h1 1, h1 2, mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg ‖v‖)]

/-- **The norm** of the one-form of a function with support in a box. -/
theorem exists_enorm_spread_le_of_hasSize (h : IsReading V G A₀ R F p) : ∃ (C : ℝ≥0) (n : ℕ),
    ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0), S.HasSize V G A₀ p 1 s →
      ∀ (j : ι) (b : Box T (S.loop j)) (χ : ℝ × Plane → ℝ) (B : ℝ≥0),
        tsupport χ ⊆ b.map.source → tsupport χ ⊆ univ ×ˢ ball 0 1 → (∀ z, ‖χ z‖₊ ≤ B) →
          ∀ (w : ℝ × Plane → ℍ[ℝ]) (D : ℝ≥0∞) (x : N),
            (∀ z ∈ tsupport χ, S.loop j z = x → ‖w z‖ₑ ≤ D) →
              ‖S.spread b (fun z => χ z • w z) x‖ₑ ≤ (C * s ^ n * B : ℝ≥0) * D := by
  obtain ⟨C₁, n₁, h1⟩ := exists_density_le h 0
  obtain ⟨C₂, n₂, h2⟩ := exists_mfderiv_loop_eq h
  refine ⟨C₁ * (2 * C₂), n₁ + n₂, fun {ι} S s hS j b χ B hχb hχ1 hχB w D x hw => ?_⟩
  by_cases hx : x ∈ S.loop j '' tsupport χ
  · obtain ⟨z, hz, rfl⟩ := hx
    have hz1 : ‖z.2‖ < 1 := mem_ball_zero_iff.1 (hχ1 hz).2
    have h3 : ‖(b.density z)⁻¹‖₊ ≤ C₁ * s ^ n₁ := by
      have h4 := b.density_pos z (hχb hz)
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (inv_pos.2 h4).le,
        inv_le_iff_one_le_mul₀ h4]
      exact (h1 S s hS j b z (hχb hz) hz1).2
    have h4 (i : Fin 3) : |T.coeff i (S.loop j z) (velocity I (S.loop j) z)| ≤
        (C₂ * s ^ n₂ : ℝ≥0) := by
      obtain ⟨c, hc, hc'⟩ := h2 S s hS j z (1, 0) hz1.le
      rw [velocity, hc, T.coeff_sum_smul]
      simpa using hc' i
    rw [spread, b.push_apply (hχb hz), enorm_smul]
    refine (mul_le_mul' (enorm_le_coe.2 h3) ((norm_dual_le _ h4 _).trans (mul_le_mul_right
      ((enorm_smul _ _).trans_le (mul_le_mul' (enorm_le_coe.2 (hχB z)) (hw z hz rfl))) _))).trans_eq
        ?_
    push_cast
    rw [pow_add]
    ring
  · rw [spread, b.push_eq_zero (K := tsupport χ) (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, map_zero]) hx, enorm_zero]
    exact zero_le

omit [T2Space N] [BoundarylessManifold I N] in
/-- The one-form of a function in a trivial gauge of another system. -/
private theorem turn_spread {T₁ : MetricFrame I N 3} {F₁ : QuaternionBundle T₁}
    (hT : T₁.frame = T.frame) {ι : Type} {S : LoopSystem F ι} {r : ℝ} (hr : S.IsStandard V A₀ p r)
    {j : ι} (b : Box T (S.loop j)) {k : T₁.Index} {y : ℝ × Plane} (hy : y ∈ b.map.source)
    (hk : S.loop j y ∈ T₁.source k) (h1 : ∀ v, F₁.turn k (S.loop j y) v = v)
    (w : ℝ × Plane → ℍ[ℝ]) :
    F₁.forms.turn k (S.loop j y) (S.spread b w (S.loop j y)) = (b.density y)⁻¹ •
      WithLp.toLp 2 fun i => T₁.component k (S.loop j) i y (1, 0) •
        (PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, y.2))) y.1 * w y *
          star (PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, y.2))) y.1)) := by
  set u := PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, y.2))) y.1
  have hu : star u * u = 1 := by
    simpa using (hr.turn_eq j y 1).symm.trans ((S.gauge j).turn_one y)
  have h2 : ((S.gauge j).turn y).symm (w y) = u * w y * star u := by
    rw [LinearIsometryEquiv.symm_apply_eq, hr.turn_eq]
    show w y = star u * (u * w y * star u) * u
    rw [mul_assoc, mul_assoc, mul_assoc, hu, mul_one, ← mul_assoc, hu, one_mul]
  rw [spread, b.push_apply hy, map_smul]
  refine congrArg _ (PiLp.ext fun i => (F₁.forms_turn_apply k _ _ i).trans ?_)
  simp only [h1, (S.gauge j).dual_apply, h2, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • _) (Eq.trans ?_ (T₁.coeff_gauge hk i _).symm)
  simp only [MetricFrame.coeff_congr hT]
  rfl

/-- **The covariant derivatives** of a path of one-forms of functions with supports in a box. -/
theorem exists_orderSize_spread_le_of_hasSize (h : IsReading V G A₀ R F p)
    (hA : ∀ a, SmoothOn (A₀ a) V) (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (m : ℕ) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0),
      S.HasSize V G A₀ p (m + 2) s → ∀ (j : ι) (b : Box T (S.loop j)) (χ : ℝ × Plane → ℝ) (B : ℝ≥0),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ b.map.source →
        tsupport χ ⊆ Icc 0 (5 * Real.pi) ×ˢ ball 0 1 →
        (∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i χ z‖₊ ≤ B) →
          ∀ w : ℝ → ℝ × Plane → ℍ[ℝ], (ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) →
            ∀ (t : ℝ) (x : N) (D K : ℝ≥0), 1 ≤ D → (∀ z ∈ tsupport χ, S.loop j z = x → ∀ i ≤ m,
              ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, z)‖ₑ ≤ K * D ^ i) →
                F.forms.cylinder.orderSize m
                  (fun q => S.spread b (fun z => χ z • w q.1 z) q.2) (t, x) ≤
                    (C * s ^ n * B : ℝ≥0) * K * D ^ m := by
  obtain ⟨T₁, F₁, hT, hF, hg⟩ := h.exists_isGaugeBound hA (ℝ × Plane) (by simp)
  obtain ⟨C₁, n₁, h1⟩ := hg m
  obtain ⟨C₂, h2⟩ := F₁.exists_isGaugeBound_forms (Z := ℝ × Plane) m
  obtain ⟨C₃, n₃, h3⟩ := F₁.forms.cylinder.exists_orderSize_le (Z := ℝ × (ℝ × Plane)) m
  obtain ⟨C₄, n₄, h4⟩ := exists_isPointBound_gauge h hA h0 m
  obtain ⟨C₅, n₅, h5⟩ := exists_density_le h m
  obtain ⟨C₆, h6⟩ := exists_isPointBound_inv m
  obtain ⟨C₇, h7⟩ := exists_isPointBound_dual m
  refine ⟨C₃ * (C₂ * C₁ + C₁ + 1) ^ n₃ * ((m + 1 : ℕ) *
    (C₇ * (2 ^ m * (C₆ * (C₅ + 1) ^ (2 * m + 1))) * C₁ * C₄ ^ 2)),
    n₁ * n₃ + n₅ * (2 * m + 1) + n₁ + 2 * n₄,
    fun {ι} S s hs j b χ B hχ hχc hχb hχ1 hχB w hw t x D K hD hK => ?_⟩
  obtain ⟨r, hr, -⟩ := hs.exists_isStandard
  have hχw : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => χ z.2 • w z.1 z.2 :=
    (hχ.comp contDiff_snd).smul hw
  have hf := S.isSmoothFamily_spread b (w := fun t z => χ z • w t z) (K := tsupport χ) hχc hχb
    (by simp [hr.domain_eq]) hχw fun t z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hfs := MetricBundle.isSmoothFamily_univ_iff.1 hf
  have hθ := S.contMDiff_loop j
  by_cases hx : x ∈ S.loop j '' tsupport χ
  · obtain ⟨z, hz, rfl⟩ := hx
    have hz1 : |z.1| ≤ 24 := by
      have h8 := (hχ1 hz).1
      rw [abs_of_nonneg h8.1]
      linarith [h8.2, Real.pi_le_four]
    have hz2 : ‖z.2‖ < 1 := mem_ball_zero_iff.1 (hχ1 hz).2
    have hθ' : ContMDiff 𝓘(ℝ, ℝ × (ℝ × Plane)) (𝓘(ℝ, ℝ).prod I) ∞
        fun y : ℝ × (ℝ × Plane) => (y.1, S.loop j y.2) :=
      contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)
    obtain ⟨k, v, hk1, hk2, hk3⟩ := h1 (S.loop j) s z hθ (hr.mem j) hs.one_le
      (fun i hi => hs.curve j i hi z hz2) (fun v => hs.norm_le j z v hz2) (hs.one_le_det j z hz2)
    have hF' := hF.forms.cylinder
    have hf₁ : F₁.forms.cylinder.IsSmooth fun q => S.spread b (fun z => χ z • w q.1 z) q.2 :=
      MetricBundle.isSmooth_iff.2 fun x =>
        (hF'.isSmoothAt_comp_iff (x := x) ⟨trivial, trivial⟩).1 (hfs.isSmoothAt x)
    -- the derivatives of the form in the gauge
    have hρ : IsPointBound m (fun y => (b.density y)⁻¹ • χ y) z
        (2 ^ m * (C₆ * ((C₅ + 1) * s ^ n₅) ^ (2 * m + 1) * B)) := by
      have h8 := h5 S s (hs.mono (by omega)) j b z (hχb hz) hz2
      have h9 : C₅ * s ^ n₅ ≤ (C₅ + 1) * s ^ n₅ := mul_le_mul_left le_self_add _
      exact (h6 b.density z _ ⟨b.contDiffOn_density.contDiffAt
        (b.map.open_source.mem_nhds (hχb hz)), fun hi => (h8.1 _ hi).trans h9⟩
          (one_le_mul_of_one_le_of_one_le le_add_self (one_le_pow₀ hs.one_le))
            (h8.2.trans (mul_le_mul_of_nonneg_right h9 (b.density_pos z (hχb hz)).le))).smul
              ⟨hχ.contDiffAt, fun hi => hχB _ hi z⟩
    have hw' : IsPointBound m (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, z) (K * D ^ m) :=
      ⟨hw.contDiffAt, fun hi => enorm_le_coe.1 ((hK z hz rfl _ hi).trans
        (mod_cast mul_le_mul_right (pow_le_pow_right₀ hD hi) K))⟩
    have h8 := h7 _ _ (fun i => T₁.component k (S.loop j) i) _ t z _ _ _ _ hρ
      (h4 S s (hs.mono (by omega)) j z hz1 hz2) (fun i =>
        ⟨T₁.contDiffAt_component hθ hk2.mem_source i, hk2.component_le i⟩) hw'
    have h9 := h8.congr (g := fun y : ℝ × (ℝ × Plane) => F₁.forms.cylinder.read k
      (fun q => S.spread b (fun z => χ z • w q.1 z) q.2) (y.1, S.loop j y.2)) (by
        filter_upwards [(b.map.open_source.preimage continuous_snd).mem_nhds
          (show (t, z) ∈ _ from hχb hz), ((T₁.isOpen_source k).preimage
            (hθ.continuous.comp continuous_snd)).mem_nhds (show (t, z) ∈ _ from hk2.mem_source)]
          with y hy hy'
        refine (turn_spread hT hr b hy hy' (hk1 _ hy') fun z => χ z • w y.1 z).trans ?_
        rw [smul_assoc]
        refine congrArg _ (PiLp.ext fun i => ?_)
        simp only [mul_smul_comm, smul_mul_assoc, PiLp.smul_apply]
        exact smul_comm _ _ _)
    -- the comparison
    have hs1 : 1 ≤ s ^ n₁ := one_le_pow₀ hs.one_le
    have h10 := h3 k _ _ ((C₂ * C₁ + C₁ + 1) * s ^ n₁) (t, z) hθ'
      (one_le_mul_of_one_le_of_one_le le_add_self hs1)
      (((h2 k _ _ z hθ hk2).cylinder hθ t).mono le_rfl (by
        rw [add_mul, add_mul, one_mul, mul_assoc]
        exact add_le_add le_self_add hs1))
      ((hk3.cylinder hθ t).mono le_rfl (by
        rw [add_mul, add_mul, one_mul]
        exact add_le_add le_add_self hs1)) _ hf₁
    refine (hF'.orderSize_comp m (x := (t, S.loop j z)) ⟨trivial, trivial⟩
      (hf₁.isSmoothAt _)).trans_le (h10.trans ((mul_le_mul_right (Finset.sum_le_sum fun l hl =>
        enorm_le_coe.2 (h9.nnnorm_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))) _).trans ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 (le_of_eq ?_)
    rw [mul_pow _ (s ^ n₁), mul_pow _ (s ^ n₅)]
    ring
  · rw [F.forms.cylinder.orderSize_eq_zero_of_notMem_tsupport]
    · exact zero_le
    · rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [((hχc.isCompact.image hθ.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds (show (t, x) ∈ _ from hx)] with q hq
      refine b.push_eq_zero (K := tsupport χ) (fun z hz => ?_) hq
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, map_zero]

end FurtherProofs.InstantonKnot.LoopSystem
