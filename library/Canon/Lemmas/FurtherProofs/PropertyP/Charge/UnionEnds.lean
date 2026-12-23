/-
The charge of a connection on a four-manifold with two product ends, from its limits there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnionEnd

/-!
# The charge on manifolds with two product ends

On two disjoint product ends of a framed four-manifold let a connection of finite energy be near
forms `β₁` and `β₂` on the slices.  Then its charge is the sum of the values of these forms.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.charge_eq`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [CompactSpace N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [CompactSpace N₂] [MeasurableSpace N₂] [BorelSpace N₂]
  {G : Type*} [Group G] [MulAction G N₁] [MulAction G N₂] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y}
  {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y}
  {τ₁ τ₂ τ : M → ℝ} {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}

/-- **The charge is the value of the limits at the ends.**  The connection `A` of finite energy is
on the ends at a distance in `L²` and `L⁴` from the forms `β₁` and `β₂` on the slices. -/
theorem IsTimeUnion.charge_eq (h : IsTimeUnion τ₁ τ₂ τ) (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁)
    (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ)
    (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hτ : IsExhaustion e τ) (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {β₁ : Fin 3 → N₁ → ℍ[ℝ]}
    {β₂ : Fin 3 → N₂ → ℍ[ℝ]} (hβ₁ : ∀ i, Continuous (β₁ i)) (hβ₂ : ∀ i, Continuous (β₂ i))
    (hβ₁' : ∀ i y, (β₁ i y).re = 0) (hβ₂' : ∀ i y, (β₂ i y).re = 0)
    (hA₁ : ∀ p ∈ ({2, 4} : Set ENNReal), ∀ i, MemLp (fun x => A i x -
      ∑ l : Fin 3, R₁ (j₁.symm x).2 l.succ i • β₁ l (j₁.symm x).2) p
        ((frameVolume e).restrict {x | 1 ≤ τ₁ x}))
    (hA₂ : ∀ p ∈ ({2, 4} : Set ENNReal), ∀ i, MemLp (fun x => A i x -
      ∑ l : Fin 3, R₂ (j₂.symm x).2 l.succ i • β₂ l (j₂.symm x).2) p
        ((frameVolume e).restrict {x | 1 ≤ τ₂ x})) :
    charge he A = (2 * Real.pi ^ 2)⁻¹ * (∫ y, inner ℝ (β₁ 0 y) (β₁ 1 y * β₁ 2 y) ∂frameVolume f₁ +
      ∫ y, inner ℝ (β₂ 0 y) (β₂ 1 y * β₂ 2 y) ∂frameVolume f₂) := by
  have := isLocallyFiniteMeasure_frameVolume hf₁
  have := isLocallyFiniteMeasure_frameVolume hf₂
  have := isLocallyFiniteMeasure_frameVolume he
  -- the forms in the frame of the manifold
  set F₁ : Fin 4 → N₁ → ℍ[ℝ] := fun i y => ∑ l : Fin 3, R₁ y l.succ i • β₁ l y
  set F₂ : Fin 4 → N₂ → ℍ[ℝ] := fun i y => ∑ l : Fin 3, R₂ y l.succ i • β₂ l y
  have hF₁ : ∀ i, Continuous (F₁ i) := fun i => continuous_finsetSum _ fun l _ =>
    (h₁.contMDiff_turn _ _).continuous.smul (hβ₁ l)
  have hF₂ : ∀ i, Continuous (F₂ i) := fun i => continuous_finsetSum _ fun l _ =>
    (h₂.contMDiff_turn _ _).continuous.smul (hβ₂ l)
  obtain ⟨K₁, hK₁⟩ := (isCompact_univ.image (continuous_pi hF₁)).isBounded.exists_norm_le
  obtain ⟨K₂, hK₂⟩ := (isCompact_univ.image (continuous_pi hF₂)).isBounded.exists_norm_le
  set S₁ := {x | 0 < τ₁ x}
  set S₂ := {x | 0 < τ₂ x}
  have hS₁ : IsOpen S₁ := isOpen_lt continuous_const hc₁
  have hS₂ : IsOpen S₂ := isOpen_lt continuous_const hc₂
  set B : Fin 4 → M → ℍ[ℝ] := fun i x => S₁.indicator (fun x => F₁ i (j₁.symm x).2) x +
    S₂.indicator (fun x => F₂ i (j₂.symm x).2) x with hB
  have hB₁ : ∀ x ∈ S₁, ∀ i, B i x = F₁ i (j₁.symm x).2 := fun x hx i => by
    have h3 : x ∉ S₂ := (h.disjoint x hx).not_gt
    simp only [hB, indicator_of_mem hx, indicator_of_notMem h3, add_zero]
  have hB₂ : ∀ x ∈ S₂, ∀ i, B i x = F₂ i (j₂.symm x).2 := fun x hx i => by
    have h3 : x ∉ S₁ := (h.symm.disjoint x hx).not_gt
    simp only [hB, indicator_of_mem hx, indicator_of_notMem h3, zero_add]
  have hB₀ : ∀ x, x ∉ S₁ → x ∉ S₂ → ∀ i, B i x = 0 := fun x hx hx' i => by
    simp only [hB, indicator_of_notMem hx, indicator_of_notMem hx', zero_add]
  have hBm : ∀ i, AEStronglyMeasurable (B i) (frameVolume e) := fun i =>
    ((aestronglyMeasurable_indicator_iff hS₁.measurableSet).2 <| ContinuousOn.aestronglyMeasurable
      ((hF₁ i).comp_continuousOn (continuous_snd.comp_continuousOn
        (j₁.continuousOn_symm.mono h₁.target_eq.ge))) hS₁.measurableSet).add
      ((aestronglyMeasurable_indicator_iff hS₂.measurableSet).2 <| ContinuousOn.aestronglyMeasurable
        ((hF₂ i).comp_continuousOn (continuous_snd.comp_continuousOn
          (j₂.continuousOn_symm.mono h₂.target_eq.ge))) hS₂.measurableSet)
  have hBK : ∀ i x, ‖B i x‖ ≤ max (max K₁ K₂) 0 := fun i x => by
    by_cases hx : x ∈ S₁
    · rw [hB₁ x hx]
      exact (norm_le_pi_norm (fun i => F₁ i (j₁.symm x).2) i).trans
        ((hK₁ _ (mem_image_of_mem _ (mem_univ _))).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
    by_cases hx' : x ∈ S₂
    · rw [hB₂ x hx']
      exact (norm_le_pi_norm (fun i => F₂ i (j₂.symm x).2) i).trans
        ((hK₂ _ (mem_image_of_mem _ (mem_univ _))).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    · rw [hB₀ x hx hx', norm_zero]
      exact le_max_right _ _
  have hτm : Measurable τ := hτ.contMDiff.continuous.measurable
  have hV : ∀ n : ℕ, frameVolume e {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ ENNReal.ofReal
      (frameVolume e {x | τ x ≤ 1} + frameVolume f₁ univ + frameVolume f₂ univ).toReal :=
    fun n => by
      rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨(hτ.isCompact_le 1).measure_lt_top.ne, measure_ne_top _ _⟩, measure_ne_top _ _⟩)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (measure_mono fun x hx => by simpa using hx.2).trans
          (le_self_add.trans le_self_add)
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine (measure_mono fun x (hx : τ x ∈ Icc (n : ℝ) (n + 1)) => ?_).trans
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add_right
          (h₁.frameVolume_shell_le hf₁ he hc₁.measurable hn') _))
            (h₂.frameVolume_shell_le hf₂ he hc₂.measurable hn')))
      rcases le_or_gt (τ x) 1 with h3 | h3
      · exact .inl (.inl h3)
      rcases h.pos_or_pos x h3 with h4 | h4
      · exact .inl (.inr (show τ₁ x ∈ _ from h.left x h4 ▸ hx))
      · exact .inr (show τ₂ x ∈ _ from h.right x h4 ▸ hx)
  have hAB : ∀ p ∈ ({2, 4} : Set ENNReal), ∀ i, MemLp (fun x => A i x - B i x) p
      ((frameVolume e).restrict {x | 1 ≤ τ x}) := fun p hp i => by
    set Z := {x | τ x ≤ 1} \ (S₁ ∪ S₂)
    have hZ : MeasurableSet Z := (measurableSet_le hτm measurable_const).diff
      (hS₁.union hS₂).measurableSet
    set T₁ := {x | 1 ≤ τ₁ x}
    set T₂ := {x | 1 ≤ τ₂ x}
    have hT₁ : MeasurableSet T₁ := measurableSet_le measurable_const hc₁.measurable
    have hT₂ : MeasurableSet T₂ := measurableSet_le measurable_const hc₂.measurable
    have h3 : MemLp (Z.indicator (A i)) p (frameVolume e) := by
      have hc := hτ.isCompact_le 1
      have : IsFiniteMeasure ((frameVolume e).restrict {x | τ x ≤ 1}) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
      obtain ⟨K, hK⟩ := (hc.image (hA i).continuous).isBounded.exists_norm_le
      exact (memLp_indicator_iff_restrict hZ).2 ((MemLp.of_bound
        (hA i).continuous.aestronglyMeasurable.restrict K (ae_restrict_of_forall_mem
          (measurableSet_le hτm measurable_const) fun x hx =>
            hK _ (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
    refine (((memLp_indicator_iff_restrict hT₁).2 (hA₁ p hp i)).add
      (((memLp_indicator_iff_restrict hT₂).2 (hA₂ p hp i)).add h3)).restrict _ |>.ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hτm)] with x hx
    simp only [Pi.add_apply]
    by_cases h4 : x ∈ S₁
    · have h6 : x ∈ T₁ := show 1 ≤ τ₁ x from h.left x h4 ▸ hx
      have h7 : x ∉ T₂ := fun h5 : 1 ≤ τ₂ x => absurd (h.disjoint x h4) (by linarith)
      have h8 : x ∉ Z := fun h5 => h5.2 (.inl h4)
      rw [indicator_of_mem h6, indicator_of_notMem h7, indicator_of_notMem h8, hB₁ x h4, add_zero,
        add_zero]
    have h6 : x ∉ T₁ := fun h6 : 1 ≤ τ₁ x => h4 (one_pos.trans_le h6)
    by_cases h5 : x ∈ S₂
    · have h7 : x ∈ T₂ := show 1 ≤ τ₂ x from h.right x h5 ▸ hx
      have h8 : x ∉ Z := fun h6 => h6.2 (.inr h5)
      rw [indicator_of_notMem h6, indicator_of_mem h7, indicator_of_notMem h8, hB₂ x h5, add_zero,
        zero_add]
    · have h7 : x ∉ T₂ := fun h7 : 1 ≤ τ₂ x => h5 (one_pos.trans_le h7)
      have h8 : x ∈ Z :=
        ⟨not_lt.1 fun h6 => (h.pos_or_pos x h6).elim h4 h5, fun h6 => h6.elim h4 h5⟩
      rw [indicator_of_notMem h6, indicator_of_notMem h7, indicator_of_mem h8, hB₀ x h4 h5,
        sub_zero, zero_add, zero_add]
  refine congrArg _ (integral_chargeDensity_eq he hτ hA hA0 hE hV (fun i => (hBm i).restrict) hBK
    (hAB 2 (by simp)) (hAB 4 (by simp)) fun n hn => ?_)
  obtain ⟨hi₁, hv₁⟩ := h₁.integral_wedgeField_eq hf₁ he hc₁ hβ₁ hβ₁' hn
  obtain ⟨hi₂, hv₂⟩ := h₂.integral_wedgeField_eq hf₂ he hc₂ hβ₂ hβ₂' hn
  rw [mul_add, ← hv₁, ← hv₂, ← integral_add hi₁ hi₂]
  have h0 : ∀ {σ : M → ℝ} {x}, ¬ 0 < σ x → deriv (stepCutoff n) (σ x) = 0 := fun hx =>
    deriv_stepCutoff_eq_zero fun h' => hx (one_pos.trans_le
      ((Nat.one_le_cast (α := ℝ).2 hn).trans h'.1))
  have hd : ∀ {σ : M → ℝ} {x}, τ =ᶠ[𝓝 x] σ → ∀ l, frameDeriv e l τ x = frameDeriv e l σ x :=
    fun hσ l => by rw [frameDeriv, hσ.mfderiv_eq]; rfl
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h4 : x ∈ S₁
  · have h5 : ¬ 0 < τ₂ x := (h.disjoint x h4).not_gt
    have h6 : τ =ᶠ[𝓝 x] τ₁ := Filter.eventuallyEq_of_mem (hS₁.mem_nhds h4) h.left
    simp only [h0 h5, zero_mul, add_zero, hd h6, hB₁ x h4, h6.eq_of_nhds]
    rfl
  by_cases h5 : x ∈ S₂
  · have h6 : τ =ᶠ[𝓝 x] τ₂ := Filter.eventuallyEq_of_mem (hS₂.mem_nhds h5) h.right
    simp only [h0 h4, zero_mul, zero_add, hd h6, hB₂ x h5, h6.eq_of_nhds]
    rfl
  · have h6 : ∀ l, wedgeField (fun i => B i x) (fun i k => ⁅B i x, B k x⁆) l = 0 := fun l => by
      simp only [hB₀ x h4 h5]
      refine Fin.cases ?_ (fun l => ?_) l <;> simp [wedgeField]
    simp only [h0 h4, h0 h5, zero_mul, h6, mul_zero, Finset.sum_const_zero, add_zero]

end FurtherProofs.PropertyP
