/-
A gauge transformation of a manifold with a long neck from those of both halves.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patching
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# Joining gauge transformations on a long neck

On a manifold with a long neck let gauge transformations of the halves carry a connection `A`
nearly to a connection `B`, and let them nearly agree somewhere in the neck.  Then a gauge
transformation of the whole manifold carries `A` nearly to `B`.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_gauge_of_halves`: the gauge transformation.
* `FurtherProofs.PropertyP.IsLongNeck.exists_isClose_of_halves`: the distance in `L²` and `L⁴`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {i : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ} {u : L → ℍ[ℝ]} {y : M}

/-- The function `u` of a half on the manifold, one beyond the neck. -/
def fromHalf (i : OpenPartialHomeomorph L M) (σ : M → ℝ) (T : ℝ) (u : L → ℍ[ℝ]) (y : M) : ℍ[ℝ] :=
  if σ y < T then u (i.symm y) else 1

theorem fromHalf_eq (hy : σ y < T) : fromHalf i σ T u y = u (i.symm y) := if_pos hy

namespace IsNeckHalf

variable (h : IsNeckHalf G e' e i s σ T)
include h

/-- It is a section. -/
theorem isTwisted_fromHalf (ht : IsTwist e q) (hs : IsNeckTimeFunction G e' s)
    (hσ : IsNeckTimeFunction G e σ) (hu : u ∈ gaugeGroup I q) :
    IsTwisted q (fromHalf i σ T u) := fun g y => by
  rw [eq_mul_inv_iff_mul_eq₀ (ht.ne_zero g)]
  by_cases hy : σ y < T
  · rw [fromHalf_eq hy, fromHalf_eq (by rwa [hσ.smul]), h.symm_smul hs g hy, hu.2.2]
  · simp [fromHalf, hσ.smul, hy]

theorem contMDiffAt_fromHalf (hσ : Continuous σ) (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hy : σ y < T) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fromHalf i σ T u) y := by
  refine (hu.contMDiffAt.comp y (h.identification.contMDiffOn_symm.contMDiffAt
    (i.open_target.mem_nhds (by rwa [h.target_eq])))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt hσ continuous_const).mem_nhds hy] with z hz using fromHalf_eq hz

/-- **Transforms of connections** on the half and on the manifold agree. -/
theorem gaugeTransform_fromHalf (hσ : Continuous σ) (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    {A : ι → M → ℍ[ℝ]} {B : ι → L → ℍ[ℝ]} (hy : σ y < T) (hAB : ∀ l, B l (i.symm y) = A l y)
    (l : ι) : gaugeTransform e (fromHalf i σ T u) A l y = gaugeTransform e' u B l (i.symm y) := by
  have h1 : y ∈ i.target := by rwa [h.target_eq]
  have h2 : fromHalf i σ T u =ᶠ[𝓝 y] u ∘ i.symm := by
    filter_upwards [(isOpen_lt hσ continuous_const).mem_nhds hy] with z hz using fromHalf_eq hz
  have h3 : frameDeriv e l (fromHalf i σ T u) y = frameDeriv e' l u (i.symm y) := by
    rw [← h.identification.symm.frameDeriv_comp h1 l (hu.mdifferentiableAt (by simp))]
    unfold frameDeriv
    rw [h2.mfderiv_eq]
    rfl
  rw [gaugeTransform, gaugeTransform, h3, fromHalf_eq hy, hAB]

end IsNeckHalf

/-- The norm of a form and the sum of those of its components. -/
private theorem norm_le_sum_norm (a : FormSpace) :
    ‖a‖ ≤ ∑ l, ‖a l‖ ∧ ∑ l, ‖a l‖ ≤ 2 * ‖a‖ := by
  have h2 := PiLp.norm_sq_eq_of_L2 _ a
  have h3 : 0 ≤ ∑ l, ‖a l‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨abs_le_of_sq_le_sq' (h2.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg
    fun i _ => norm_nonneg _)) h3 |>.2, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => ‖a l‖)
  simp only [Finset.card_univ, Fintype.card_fin, ← h2] at h4
  rw [mul_pow]
  norm_num at h4 ⊢
  exact h4

/-- The distance of the transform of `A` from `B` on a half. -/
private theorem IsNeckHalf.mul_sum_norm_le {e : Fin 4 → (x : M) → TangentSpace I x}
    {e' : Fin 4 → (x : L) → TangentSpace I x} (h : IsNeckHalf G e' e i s σ T) (hσ : Continuous σ)
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) {A B : Fin 4 → M → ℍ[ℝ]} {A₁ : Fin 4 → L → ℍ[ℝ]} {c w : ℝ}
    (hc : c ≤ T) (hA : ∀ y, σ y < c → ∀ l, A₁ l (i.symm y) = A l y) (hw : w ≤ 1)
    (hw0 : c ≤ σ y → w = 0) :
    w * ∑ l, ‖gaugeTransform e (fromHalf i σ T u) A l y - B l y‖ ≤ 2 * ‖{y | σ y < c}.indicator
      (fun y => toForm (gaugeTransform e' u A₁) (i.symm y) - toForm B y) y‖ := by
  rcases lt_or_ge (σ y) c with hy | hy
  · rw [indicator_of_mem (by exact hy)]
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun l _ => norm_nonneg _) hw).trans ?_
    simp only [h.gaugeTransform_fromHalf hσ hu (hy.trans_le hc) (hA y hy)]
    exact (norm_le_sum_norm (toForm (gaugeTransform e' u A₁) (i.symm y) - toForm B y)).2
  · rw [hw0 hy, zero_mul]
    positivity

namespace IsLongNeck

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [MulAction G R]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {k : OpenPartialHomeomorph R M} {s' : R → ℝ}
  {v : R → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]} {A₁ : Fin 4 → L → ℍ[ℝ]} {A₂ : Fin 4 → R → ℍ[ℝ]}

/-- **Gauge transformations of the halves which nearly agree in the neck** give one of the whole
manifold. -/
theorem exists_gauge_of_halves (h : IsLongNeck G e' e'' e i k s s' σ T) (ht : IsTwist e q) {c : ℝ}
    (hc : |c| + 1 ≤ T) (hA : ∀ l x, (A l x).re = 0) (hB : ∀ l x, (B l x).re = 0)
    (hu : u ∈ gaugeGroup I q) (hv : v ∈ gaugeGroup I q)
    (hA₁ : ∀ y, σ y < c + 1 → ∀ l, A₁ l (i.symm y) = A l y)
    (hA₂ : ∀ y, c - 1 < σ y → ∀ l, A₂ l (k.symm y) = A l y) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (huv : ∀ y, |σ y - c| < 1 → ‖u (i.symm y) - v (k.symm y)‖ ≤ δ) :
    ∃ g ∈ gaugeGroup I q, ∀ y, ‖toForm (gaugeTransform e g A - B) y‖ ≤
      4 * ‖{y | σ y < c + 1}.indicator
        (fun y => toForm (gaugeTransform e' u A₁) (i.symm y) - toForm B y) y‖ +
      4 * ‖{y | c - 1 < σ y}.indicator
        (fun y => toForm (gaugeTransform e'' v A₂) (k.symm y) - toForm B y) y‖ +
      {y | |σ y - c| < 1}.indicator (fun _ => 32 * δ) y := by
  have hσ := h.time.contMDiff.continuous
  have hc1 : c + 1 ≤ T := by linarith [le_abs_self c]
  have hc2 : -T ≤ c - 1 := by linarith [neg_abs_le c]
  -- the partition of unity
  set p : ℝ → ℝ := fun t => Real.smoothTransition (c + 1 / 2 - t)
  have hps : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hp1 : ∀ {t}, t ≤ c - 1 / 2 → p t = 1 := fun ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hp0 : ∀ {t}, c + 1 / 2 ≤ t → p t = 0 := fun ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hpd : ∀ t, |deriv p t| ≤ {t | |t - c| < 1}.indicator (fun _ => 2) t := fun t => by
    by_cases ht : |t - c| < 1
    · rw [indicator_of_mem (by exact ht), show p = fun t => Real.smoothTransition (c + 1 / 2 - t)
        from rfl, deriv_comp_const_sub, abs_neg,
        abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Real.deriv_smoothTransition_le_two _
    · rw [indicator_of_notMem (by exact ht)]
      have h1 : ∃ b, p =ᶠ[𝓝 t] fun _ => b := by
        rcases lt_or_ge t c with h2 | h2
        · refine ⟨1, ?_⟩
          have h3 : t < c - 1 / 2 := by
            rw [abs_of_neg (by linarith)] at ht
            linarith
          filter_upwards [Iio_mem_nhds h3] with r hr using hp1 (le_of_lt hr)
        · refine ⟨0, ?_⟩
          have h3 : c + 1 / 2 < t := by
            rw [abs_of_nonneg (by linarith)] at ht
            linarith
          filter_upwards [Ioi_mem_nhds h3] with r hr using hp0 (le_of_lt hr)
      obtain ⟨b, hb⟩ := h1
      rw [hb.deriv_eq, deriv_const, abs_zero]
  set w : Bool → M → ℝ := fun b y => cond b (p (σ y)) (1 - p (σ y)) with hw
  have hpσ : ContMDiff I 𝓘(ℝ) ∞ fun y => p (σ y) := hps.comp_contMDiff h.time.contMDiff
  have hwl : tsupport (w true) ⊆ {y | σ y ≤ c + 1 / 2} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (hp0 h'))
      (isClosed_le hσ continuous_const)
  have hwr : tsupport (w false) ⊆ {y | c - 1 / 2 ≤ σ y} :=
    closure_minimal (fun y hy => le_of_not_ge fun h' => hy (sub_eq_zero.2 (hp1 h').symm))
      (isClosed_le continuous_const hσ)
  set U : Bool → M → ℍ[ℝ] := fun b =>
    cond b (fromHalf i σ T u) (fromHalf k (fun y => -σ y) T v) with hU
  have hright : ∀ {y}, c - 1 / 2 ≤ σ y → -σ y < T := fun hy => by linarith
  have hleft : ∀ {y}, σ y ≤ c + 1 / 2 → σ y < T := fun hy => by linarith
  have hUt : ∀ {y}, σ y < T → U true y = u (i.symm y) := fun hy => fromHalf_eq hy
  have hUf : ∀ {y}, -σ y < T → U false y = v (k.symm y) := fun hy =>
    fromHalf_eq (σ := fun y => -σ y) hy
  have key := exists_gauge_of_pieces (e := e) (w := w) (A := A) (B := B) (u := U)
    (v := fun _ _ => 1) ht (fun l => hA l) (fun l => hB l) ?_ (fun y => by simp [hw])
    ?_ ?_ hδ ?_
  · obtain ⟨g, hg, hgle⟩ := key
    refine ⟨g, hg, fun y => ?_⟩
    have h1 := h.left.mul_sum_norm_le (y := y) (w := w true y) (B := B) hσ hu.1 hc1 hA₁
      (Real.smoothTransition.le_one _) fun hy => hp0 (by linarith)
    have h2 := h.right.mul_sum_norm_le (y := y) (w := w false y) (B := B) hσ.neg hv.1
      (show 1 - c ≤ T by linarith) (fun y hy => hA₂ y (by linarith))
      (sub_le_self _ (Real.smoothTransition.nonneg _)) fun hy =>
        sub_eq_zero.2 (hp1 (by linarith)).symm
    rw [show {y | -σ y < 1 - c} = {y | c - 1 < σ y} from ext fun y =>
      ⟨fun hy => by have : -σ y < 1 - c := hy; show c - 1 < σ y; linarith,
        fun hy => by have : c - 1 < σ y := hy; show -σ y < 1 - c; linarith⟩] at h2
    have h3 : ∀ l, ∑ b, ‖frameDeriv e l (w b) y‖ ≤ {y | |σ y - c| < 1}.indicator (fun _ => 4) y :=
      fun l => by
        have h4 : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → (∀ t, |deriv f t| = |deriv p t|) →
            ‖frameDeriv e l (fun y => f (σ y)) y‖ ≤ |deriv p (σ y)| := fun hf hfp => by
          rw [frameDeriv_comp_real (hf _) (h.time.contMDiff.mdifferentiableAt (by simp)), norm_mul,
            Real.norm_eq_abs, hfp]
          exact mul_le_of_le_one_right (abs_nonneg _) (h.time.abs_frameDeriv_le l y)
        have h5 := hps.differentiable (by simp)
        rw [Fintype.sum_bool]
        refine (add_le_add (h4 h5 fun _ => rfl) (h4 (f := fun t => 1 - p t) (h5.const_sub 1)
          fun t => by rw [deriv_const_sub, abs_neg])).trans ((add_le_add (hpd _) (hpd _)).trans ?_)
        by_cases hy : |σ y - c| < 1
        · rw [indicator_of_mem (by exact hy), indicator_of_mem (by exact hy)]
          norm_num
        · rw [indicator_of_notMem (by exact hy), indicator_of_notMem (by exact hy), add_zero]
    have h4 : ∀ l, ‖toForm (gaugeTransform e g A - B) y l‖ ≤
        2 * (w true y * ‖gaugeTransform e (U true) A l y - B l y‖ +
          w false y * ‖gaugeTransform e (U false) A l y - B l y‖ +
            {y | |σ y - c| < 1}.indicator (fun _ => 4) y * δ) := fun l => by
      refine ((norm_gaugeTransform_sub (hg.2.1 y) l).trans_le (hgle l y)).trans ?_
      have h5 : gaugeTransform e (fun _ => 1) B = B := gaugeTransform_one _
      rw [Fintype.sum_bool, h5]
      gcongr
      exact h3 l
    refine (norm_le_sum_norm _).1.trans ((Finset.sum_le_sum fun l _ => h4 l).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : {y | |σ y - c| < 1}.indicator (fun _ => 32 * δ) y =
        8 * ({y | |σ y - c| < 1}.indicator (fun _ => 4) y * δ) := by
      by_cases hy : |σ y - c| < 1
      · rw [indicator_of_mem (by exact hy), indicator_of_mem (by exact hy)]
        ring
      · rw [indicator_of_notMem (by exact hy), indicator_of_notMem (by exact hy), zero_mul,
          mul_zero]
    rw [show fromHalf i σ T u = U true from rfl] at h1
    rw [show fromHalf k (fun y => -σ y) T v = U false from rfl] at h2
    rw [h5]
    push_cast
    linarith
  · rintro (_ | _)
    · exact ⟨contMDiff_const.sub hpσ, fun y => sub_nonneg.2 (Real.smoothTransition.le_one _),
        fun g y => by simp [hw, h.time.smul]⟩
    · exact ⟨hpσ, fun y => Real.smoothTransition.nonneg _, fun g y => by simp [hw, h.time.smul]⟩
  · have h1 : IsTwisted q fun _ : M => (1 : ℍ[ℝ]) :=
      isTwisted_of_mem_gaugeGroup (I := I) ht (gaugeGroup I q).one_mem
    rintro (_ | _)
    · exact ⟨h.right.isTwisted_fromHalf ht h.time_right h.time.neg hv, h1⟩
    · exact ⟨h.left.isTwisted_fromHalf ht h.time_left h.time hu, h1⟩
  · rintro (_ | _) y hy
    · have h1 := hright (hwr hy)
      exact ⟨h.right.contMDiffAt_fromHalf hσ.neg hv.1 h1, by rw [hUf h1, hv.2.1],
        contMDiffAt_const, norm_one⟩
    · have h1 := hleft (hwl hy)
      exact ⟨h.left.contMDiffAt_fromHalf hσ hu.1 h1, by rw [hUt h1, hu.2.1], contMDiffAt_const,
        norm_one⟩
  · have h1 : ∀ {a b : ℍ[ℝ]}, ‖a‖ = 1 → ‖(1 : ℍ[ℝ])⁻¹ * 1 - a⁻¹ * b‖ = ‖a - b‖ := fun {a b} ha => by
      have h0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
      rw [inv_one, one_mul, show 1 - a⁻¹ * b = a⁻¹ * (a - b) by rw [mul_sub, inv_mul_cancel₀ h0],
        norm_mul, norm_inv, ha, inv_one, one_mul]
    have h2 : ∀ y ∈ tsupport (w true) ∩ tsupport (w false),
        ‖U true y - U false y‖ ≤ δ ∧ ‖U true y‖ = 1 ∧ ‖U false y‖ = 1 := fun y hy => by
      have h1 : σ y ≤ c + 1 / 2 := hwl hy.1
      have h2 : c - 1 / 2 ≤ σ y := hwr hy.2
      rw [hUt (hleft h1), hUf (hright h2)]
      exact ⟨huv y (abs_lt.2 ⟨by linarith, by linarith⟩), hu.2.1 _, hv.2.1 _⟩
    rintro (_ | _) (_ | _) y hy
    · rw [h1 (by rw [hUf (hright (hwr hy.1)), hv.2.1]), sub_self, norm_zero]
      exact hδ0
    · rw [h1 (h2 y hy.symm).2.2, norm_sub_rev]
      exact (h2 y hy.symm).1
    · rw [h1 (h2 y hy).2.1]
      exact (h2 y hy).1
    · rw [h1 (by rw [hUt (hleft (hwl hy.1)), hu.2.1]), sub_self, norm_zero]
      exact hδ0

end IsLongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The form `F` is bounded on the set `S`, and at most `ε` in `L²` and in `L⁴` there. -/
structure IsSmallOn (e : Fin 4 → (x : M) → TangentSpace I x) (S : Set M) (F : M → FormSpace)
    (ε : ℝ≥0∞) : Prop where
  exists_norm_le : ∃ C : ℝ, ∀ x ∈ S, ‖F x‖ ≤ C
  eLpNorm_le : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm F p ((frameVolume e).restrict S) ≤ ε

namespace IsLongNeck

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [MulAction G R]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {k : OpenPartialHomeomorph R M} {s' : R → ℝ} {v : R → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}
  {A₁ : Fin 4 → L → ℍ[ℝ]} {A₂ : Fin 4 → R → ℍ[ℝ]}

/-- **Connections which are close to each other on both halves** modulo gauge transformations are
so on the whole manifold, if the gauge transformations nearly agree in the neck. -/
theorem exists_isClose_of_halves (h : IsLongNeck G e' e'' e i k s s' σ T) (ht : IsTwist e q) {c : ℝ}
    (hc : |c| + 1 ≤ T) (hA : ∀ l x, (A l x).re = 0) (hB : IsConnection I q B)
    (hu : u ∈ gaugeGroup I q) (hv : v ∈ gaugeGroup I q)
    (hA₁ : ∀ y, σ y < c + 1 → ∀ l, A₁ l (i.symm y) = A l y)
    (hA₂ : ∀ y, c - 1 < σ y → ∀ l, A₂ l (k.symm y) = A l y) {δ : ℝ≥0} (hδ : δ ≤ 1 / 2)
    (huv : ∀ y, |σ y - c| < 1 → ‖u (i.symm y) - v (k.symm y)‖ ≤ δ)
    (huA : Continuous (toForm (gaugeTransform e' u A₁)))
    (hvA : Continuous (toForm (gaugeTransform e'' v A₂))) {ε V : ℝ≥0∞}
    (h₁ : IsSmallOn e {y | σ y < c + 1}
      (fun y => toForm (gaugeTransform e' u A₁) (i.symm y) - toForm B y) ε)
    (h₂ : IsSmallOn e {y | c - 1 < σ y}
      (fun y => toForm (gaugeTransform e'' v A₂) (k.symm y) - toForm B y) ε)
    (hV : frameVolume e {y | |σ y - c| < 1} ≤ V) :
    ∃ g ∈ gaugeGroup I q,
      IsClose e univ (gaugeTransform e g A) B (8 * ε + 32 * (δ * (1 + V))) := by
  obtain ⟨g, hg, hgle⟩ := h.exists_gauge_of_halves ht hc hA (fun l => (hB l).2.1)
    hu hv hA₁ hA₂ δ.coe_nonneg hδ huv
  have hσ := h.time.contMDiff.continuous
  have hBc : Continuous (toForm B) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l =>
    (hB l).1.continuous)
  set S₁ := {y | σ y < c + 1}
  set S₂ := {y | c - 1 < σ y}
  set S₃ := {y | |σ y - c| < 1}
  set F₁ : M → FormSpace := fun y => toForm (gaugeTransform e' u A₁) (i.symm y) - toForm B y
  set F₂ : M → FormSpace := fun y => toForm (gaugeTransform e'' v A₂) (k.symm y) - toForm B y
  have hS₁ : IsOpen S₁ := isOpen_lt hσ continuous_const
  have hS₂ : IsOpen S₂ := isOpen_lt continuous_const hσ
  have hS₃ : IsOpen S₃ := isOpen_lt (hσ.sub continuous_const).abs continuous_const
  have hm₁ : AEStronglyMeasurable (S₁.indicator F₁) (frameVolume e) := by
    refine (aestronglyMeasurable_indicator_iff hS₁.measurableSet).2
      (ContinuousOn.aestronglyMeasurable ?_ hS₁.measurableSet)
    refine (huA.comp_continuousOn (i.continuousOn_symm.mono fun y hy => ?_)).sub hBc.continuousOn
    rw [h.left.target_eq]
    have hy' : σ y < c + 1 := hy
    show σ y < T
    linarith [le_abs_self c]
  have hm₂ : AEStronglyMeasurable (S₂.indicator F₂) (frameVolume e) := by
    refine (aestronglyMeasurable_indicator_iff hS₂.measurableSet).2
      (ContinuousOn.aestronglyMeasurable ?_ hS₂.measurableSet)
    refine (hvA.comp_continuousOn (k.continuousOn_symm.mono fun y hy => ?_)).sub hBc.continuousOn
    rw [h.right.target_eq]
    have hy' : c - 1 < σ y := hy
    show -σ y < T
    linarith [neg_abs_le c]
  refine ⟨g, hg, ?_, fun p hp => ?_, fun x hx => absurd (mem_univ x) hx⟩
  · obtain ⟨C₁, hC₁⟩ := h₁.exists_norm_le
    obtain ⟨C₂, hC₂⟩ := h₂.exists_norm_le
    have h3 : ∀ {S : Set M} {F : M → FormSpace} {C : ℝ}, (∀ y ∈ S, ‖F y‖ ≤ C) →
        ∀ y, ‖S.indicator F y‖ ≤ |C| := fun {S F C} hC y => by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact (hC y hy).trans (le_abs_self C)
      · rw [indicator_of_notMem hy, norm_zero]
        exact abs_nonneg C
    refine ⟨4 * |C₁| + 4 * |C₂| + 32 * δ, fun y => (hgle y).trans ?_⟩
    gcongr
    · exact h3 hC₁ y
    · exact h3 hC₂ y
    · exact indicator_le_self' (fun _ _ => by positivity) y
  · have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    have h3 : ∀ {S : Set M} {F : M → FormSpace}, MeasurableSet S → IsSmallOn e S F ε →
        eLpNorm (fun y => 4 * ‖S.indicator F y‖) p (frameVolume e) ≤ 4 * ε := fun hS hF => by
      refine (eLpNorm_const_smul (4 : ℝ) _ p _).trans_le ?_
      rw [eLpNorm_norm, eLpNorm_indicator_eq_eLpNorm_restrict hS]
      exact mul_le_mul' (by simp [enorm]) (hF.eLpNorm_le p hp)
    have h4 : eLpNorm (S₃.indicator fun _ => 32 * (δ : ℝ)) p (frameVolume e) ≤
        32 * (δ * (1 + V)) := by
      have h5 : ∀ {x : ℝ≥0∞} {r : ℝ}, 0 ≤ r → r ≤ 1 → x ^ r ≤ 1 + x := fun {x r} h0 h1 => by
        rcases le_total x 1 with hx | hx
        · exact (ENNReal.rpow_le_one hx h0).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h1).trans
            ((ENNReal.rpow_one x).trans_le le_add_self)
      have h6 : ‖32 * (δ : ℝ)‖ₑ = 32 * (δ : ℝ≥0∞) := by
        rw [enorm_mul, Real.enorm_of_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        simp [enorm]
      refine (eLpNorm_indicator_const_le _ p).trans ?_
      rw [h6, mul_assoc]
      gcongr
      refine (h5 (by positivity) ?_).trans (add_le_add le_rfl hV)
      rcases hp with rfl | rfl <;> norm_num
    refine (eLpNorm_mono_real hgle).trans ((eLpNorm_add_le ?_ ?_ hp1).trans
      (add_le_add ((eLpNorm_add_le ?_ ?_ hp1).trans (add_le_add (h3 hS₁.measurableSet h₁)
        (h3 hS₂.measurableSet h₂))) h4) |>.trans_eq ?_)
    · exact (hm₁.norm.const_mul 4).add (hm₂.norm.const_mul 4)
    · exact aestronglyMeasurable_const.indicator hS₃.measurableSet
    · exact hm₁.norm.const_mul 4
    · exact hm₂.norm.const_mul 4
    · ring

end IsLongNeck

end FurtherProofs.PropertyP
