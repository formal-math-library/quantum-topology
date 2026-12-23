/-
Solutions on a product end, cut off where they are close to a flat model.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietCut

/-!
# Cutting energy off at product ends

On a product end let a solution of the perturbed equation of anti-self-duality have little energy
between two times and be close to a flat model there.  Then it is changed behind this part, so that
it is close to the model on the whole end and almost solves the equation.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_isCut`: the change.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Cutting energy off at a product end.**  A solution which is close to a flat model `X` about
the time `c` is changed behind `c`.  If it is close to the model from the time `t` on up to `c`,
then the result is close to the model behind `t`. -/
theorem IsProductEnd.exists_isCut (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {P : Perturbation (I := I) e q} (hP : P.IsLocalOver fun x => max 0 (τ x))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτg : ∀ (g : G) x, τ (g • x) = τ x) {X : Fin 4 → M → ℍ[ℝ]}
    (hX : IsConnection I q X)
    (hX0 : ∀ i x, 1 < τ x → selfDualCurvature he X i x + P.toFun X i x = 0)
    (hXF : ∀ i k x, 1 < τ x → curvature he X i k x = 0) {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}
    (hX𝓑 : X ∈ 𝓑) :
    ∃ K : ℝ≥0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → ℍ[ℝ]) (c : ℝ) (η : ℝ≥0), IsConnection I q A →
      IsTwisted q w → 2 ≤ c → η ≤ 1 →
      (∀ x, τ x ∈ Ioo (c - 1) (c + 1) → (∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) ∧
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
        ‖toForm (gaugeTransform e w A - X) x‖ ≤ η ∧ √(energyDensity he A x) ≤ η) →
      ∃ A' : Fin 4 → M → ℍ[ℝ], IsCut he P A A' {x | c ≤ τ x} (K * η : ℝ≥0) ∧
        (∀ (t : ℝ) (δ : ℝ≥0), η ≤ δ →
          (∀ x, τ x ∈ Ioo t (c + 1) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
            ‖toForm (gaugeTransform e w A - X) x‖ ≤ δ ∧ √(energyDensity he A x) ≤ δ) →
          (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (toForm (gaugeTransform e w A - X)) p
            ((frameVolume e).restrict {x | τ x ∈ Ioo t (c + 1)}) ≤ δ) →
          IsQuiet he q τ 𝓑 A' t (K * δ)) ∧
        ∀ x, c + 1 / 2 < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hτD : ∀ i x, 0 < τ x → |frameDeriv e i τ x| ≤ 1 := fun i x hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    rw [← hy, h.isProductPart.frameDeriv_time (p := (τ x, y)) hx]
    exact entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i
  set b := P.majorant.bound
  set W : ℝ≥0 := 1 + (frameVolume f univ).toNNReal
  have hW : 1 ≤ W := le_self_add
  refine ⟨(789 + 8 * b) * W, fun A w c η hA hw hc2 hη hA0 => ?_⟩
  have hc : 1 ≤ c := one_le_two.trans hc2
  have hη1 : (η : ℝ) ≤ 1 := hη
  obtain ⟨u, -, hut, -, hus, hu1, huw, -⟩ := h.exists_heldGauge hτ hτg ht.ne_zero hw hc
    fun x hx => ⟨(hA0 x hx).2.1, (hA0 x hx).2.2.1⟩
  have hO : IsOpen {x | c - 1 < τ x} := isOpen_lt continuous_const hτ.continuous
  have hu0 : ∀ x, c - 1 < τ x → u x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hu1 x hx])
  have hud : ∀ x, c - 1 < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x := fun x hx =>
    hus.contMDiffAt (hO.mem_nhds hx)
  have huw' : ∀ x, τ x < c + 3 / 4 → u =ᶠ[𝓝 x] w := fun x hx => by
    filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds hx] with y hy
      using huw y (le_of_lt hy)
  have hui : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (u y)⁻¹) {x | c - 1 < τ x} := fun x hx =>
    (contMDiffAt_inv (hud x hx) (hu0 x hx)).contMDiffWithinAt
  have hui1 : ∀ x, c - 1 < τ x → ‖(u x)⁻¹‖ = 1 := fun x hx => by rw [norm_inv, hu1 x hx, inv_one]
  obtain ⟨B, hB, hBX, hB0⟩ := exists_isConnection_eq_gaugeTransform (he := he) ht hτ hτg hP
    (a := c - 1) (b := c - 1 / 4) (by linarith) (by linarith) hut.inv hui hui1 hX
    fun i x hx => hX0 i x (by linarith)
  have hdist : ∀ x, c ≤ τ x → ∀ C : Fin 4 → M → ℍ[ℝ],
      ‖toForm (gaugeTransform e u C - X) x‖ = ‖toForm (C - B) x‖ := fun x hx C =>
    (norm_toForm_sub_of_eq_gaugeTransform_inv ((hud x (by linarith)).mdifferentiableAt (by simp))
      (hu1 x (by linarith)) fun i => hBX i x (by linarith)).symm
  have hgauge : ∀ x, τ x < c + 3 / 4 → ∀ C : Fin 4 → M → ℍ[ℝ],
      toForm (gaugeTransform e u C - X) x = toForm (gaugeTransform e w C - X) x := fun x hx C => by
    ext i : 1
    exact congrArg (· - X i x) (gaugeTransform_congr (huw' x hx) i)
  have hAB : ∀ x, τ x ∈ Icc c (c + 1 / 2) → ‖toForm (A - B) x‖ ≤ η := fun x hx => by
    rw [← hdist x hx.1, hgauge x (by linarith [hx.2])]
    exact (hA0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.2.1
  have hBF : ∀ i k x, c - 1 / 4 < τ x → curvature he B i k x = 0 := fun i k x hx => by
    rw [curvature_congr he (B := gaugeTransform e (fun y => (u y)⁻¹) X) fun i => ?_,
      curvature_gaugeTransform_of_contMDiffOn he hO hui hui1 (show c - 1 < τ x by linarith)
        (fun i => (hX i).1), hXF i k x (by linarith), mul_zero, zero_mul]
    filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with y hy
      using hBX i y (le_of_lt hy)
  obtain ⟨φ, hφ01, hφ1, hφ0, hA', h1, h2, h3, h4⟩ := exists_interpolate ht hτ hτg hτD hP hA hB hc
    (fun i x hx => (hA0 x hx).1 i) (fun i x hx => hB0 i x (by linarith)) hAB
  set A' := interpolate φ B A
  -- the curvature
  have hsum : ∀ (C : Fin 4 → M → ℍ[ℝ]) (x : M) (m : ℝ), (∀ i k, ‖curvature he C i k x‖ ≤ m) →
      energyDensity he C x ≤ 6 * m ^ 2 := fun C x m hm => by
    have h5 := fun i k => pow_le_pow_left₀ (norm_nonneg _) (hm i k) 2
    refine (Finset.sum_le_card_nsmul _ _ (2 * m ^ 2) fun i _ => ?_).trans_eq ?_
    · linarith [h5 0 i.succ, h5 (i + 1).succ (i + 2).succ]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hE0 : ∀ x, c + 1 / 2 < τ x → energyDensity he A' x = 0 := fun x hx => by
    refine le_antisymm ((hsum A' x 0 fun i k => ?_).trans_eq (by ring))
      (energyDensity_nonneg he A' x)
    rw [curvature_congr he (B := B) fun i => ?_, hBF i k x (by linarith), norm_zero]
    filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with y hy
      using interpolate_eq_right (hφ0 y (le_of_lt hy)) i
  have hE1 : ∀ x, τ x ∈ Icc c (c + 1 / 2) → energyDensity he A' x ≤ (27 * η) ^ 2 := fun x hx => by
    refine (hsum A' x (11 * η) fun i k => (h4 i k x hx).trans ?_).trans ?_
    · have h5 := (Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i k x)).trans
        (hA0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.2.2
      rw [hBF i k x (by linarith [hx.1]), norm_zero]
      nlinarith [η.coe_nonneg]
    · nlinarith [sq_nonneg (η : ℝ)]
  -- the part of the end where the new curvature does not vanish
  set S : Set M := {x | τ x ∈ Icc c (c + 1 / 2)}
  have hSW : frameVolume e S ≤ ENNReal.ofReal W := by
    rw [ENNReal.ofReal_coe_nnreal]
    refine (measure_mono (t := {x | τ x ∈ Icc c (c + 1)}) fun x hx =>
      ⟨hx.1, hx.2.trans (by linarith)⟩).trans ((h.frameVolume_shell_le hf he
        hτ.continuous.measurable (zero_lt_one.trans_le hc)).trans ?_)
    rw [← ENNReal.coe_toNNReal (isCompact_univ.measure_lt_top (μ := frameVolume f)).ne]
    exact ENNReal.coe_le_coe.2 le_add_self
  have hcut := IsCut.of_norm_le (he := he) (P := P) (S := S) (W := W) (δ := 729 * η)
    (δ' := (60 + 8 * b) * η) hτ.continuous ht.ne_zero hA hA'
    (fun x hx i => interpolate_eq_left (hφ1 x hx.le) i) (fun x hx => ?_)
    (hτ.continuous.measurable measurableSet_Icc) hW hSW (by positivity) (by positivity)
    (fun x hx => ?_) fun x hx => ?_
  · refine ⟨A', hcut.mono ?_, fun t δ hηδ hAt hAp => ?_, fun x hx i => h2 i x hx⟩
    · rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      ring
    have hηδ' : (η : ℝ) ≤ δ := hηδ
    have hK : (27 : ℝ) ≤ (789 + 8 * b) * W := by
      have h5 : (1 : ℝ) ≤ W := hW
      have h6 := b.coe_nonneg
      nlinarith
    have hK' : (δ : ℝ) ≤ ((789 + 8 * b) * W * δ : ℝ≥0) := by
      push_cast
      nlinarith [δ.coe_nonneg]
    set T : Set M := {x | τ x ∈ Ioo t (c + 1)}
    have hT : MeasurableSet T := hτ.continuous.measurable measurableSet_Ioo
    have hE : ∀ x, t < τ x → √(energyDensity he A' x) ≤ 27 * δ := fun x hx => by
      rcases lt_or_ge (τ x) c with h5 | h5
      · have h6 : energyDensity he A' x = energyDensity he A x := by
          simp only [energyDensity, curvature_congr he fun i => show A' i =ᶠ[𝓝 x] A i by
            filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds h5] with y hy
              using interpolate_eq_left (hφ1 y (le_of_lt hy)) i]
        rw [h6]
        exact (hAt x ⟨hx, by linarith⟩).2.2.2.trans (by linarith [δ.coe_nonneg])
      · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rcases le_or_gt (τ x) (c + 1 / 2) with h6 | h6
        · exact (hE1 x ⟨h5, h6⟩).trans (by gcongr)
        · rw [hE0 x h6]
          positivity
    have hX' : ∀ x, t < τ x → ‖toForm (gaugeTransform e u A' - X) x‖ ≤
        ‖T.indicator (toForm (gaugeTransform e w A - X)) x‖ := fun x hx => by
      rcases le_or_gt (τ x) (c + 1 / 2) with h5 | h5
      · rw [indicator_of_mem (show x ∈ T from ⟨hx, by linarith⟩), ← hgauge x (by linarith)]
        rcases le_total (τ x) c with h6 | h6
        · refine (congrArg norm ?_).le
          ext i : 1
          simp only [toForm_apply, Pi.sub_apply, gaugeTransform, A', interpolate_eq_left (hφ1 x h6)]
        · have h7 : toForm (A' - B) x = φ x • toForm (A - B) x := by
            ext i : 1
            exact add_sub_cancel_left (B i x) (φ x • (A i x - B i x))
          rw [hdist x h6, hdist x h6, h7, norm_smul, Real.norm_of_nonneg (hφ01 x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 x).2
      · have h6 : toForm (A' - B) x = 0 := by
          ext i : 1
          exact sub_eq_zero.2 (interpolate_eq_right (hφ0 x h5.le) i)
        rw [hdist x (by linarith), h6, norm_zero]
        exact norm_nonneg _
    refine ⟨fun x hx => (hE x hx).trans ?_, X, hX𝓑, u, hut, fun x hx => ?_, fun p hp => ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_right hK δ.coe_nonneg
    · have h5 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 := by
        rcases lt_or_ge (τ x) (c + 3 / 4) with h5 | h5
        · obtain ⟨h6, h7, -⟩ := hAt x ⟨hx, by linarith⟩
          exact ⟨h6.congr_of_eventuallyEq (huw' x h5), by rwa [huw x h5.le]⟩
        · exact ⟨hud x (by linarith), hu1 x (by linarith)⟩
      refine ⟨h5.1, h5.2, ((hX' x hx).trans ?_).trans hK'⟩
      by_cases h6 : x ∈ T
      · rw [indicator_of_mem h6]
        exact (hAt x h6).2.2.1
      · rw [indicator_of_notMem h6, norm_zero]
        exact δ.coe_nonneg
    · have h5 : MeasurableSet {x | t < τ x} := measurableSet_lt measurable_const
        hτ.continuous.measurable
      refine (eLpNorm_mono_ae (ae_restrict_of_forall_mem h5 hX')).trans
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hT]
      exact (hAp p hp).trans (ENNReal.coe_le_coe.2 hK')
  · ext i : 1
    exact Fin.cases rfl (fun i => h1 i x hx) i
  · rcases le_or_gt (τ x) (c + 1 / 2) with h5 | h5
    · rw [indicator_of_mem (show x ∈ S from ⟨hx, h5⟩)]
      exact (hE1 x ⟨hx, h5⟩).trans (by nlinarith [η.coe_nonneg])
    · rw [hE0 x h5]
      exact indicator_nonneg (fun _ _ => by positivity) x
  · rcases le_or_gt (τ x) (c + 1 / 2) with h5 | h5
    · rw [indicator_of_mem (show x ∈ S from ⟨hx, h5⟩)]
      refine (h3 x hx).trans (mul_le_mul_of_nonneg_right ?_ η.coe_nonneg)
      linarith
    · have h6 : selfDualForm (selfDualCurvature he A' + P.toFun A') x = 0 := by
        ext i : 1
        exact Fin.cases rfl (fun i => h2 i x h5) i
      rw [h6, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) x

end FurtherProofs.PropertyP
