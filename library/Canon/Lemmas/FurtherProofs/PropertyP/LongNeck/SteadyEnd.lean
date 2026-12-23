/-
Gauge transformations between connections with limits on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlabSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteadyGauge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate

/-!
# Gauge transformations on a product end

On a product end let two connections tend to constant ones, which are transforms of a connection of
the slices without parallel functions.  Then a gauge transformation of a long part of the end which
carries the first connection near to the second one hardly depends on the time.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.norm_defect_le`: the slices of a gauge transformation.
* `FurtherProofs.PropertyP.IsProductEnd.exists_norm_frameDeriv_slice_le`: the slices of an
  equivalence have bounded derivatives.
* `FurtherProofs.PropertyP.IsProductEnd.isGaugeEquivalent_of_gaugeTransform_eq`: equivalent
  connections have equivalent limits.
* `FurtherProofs.PropertyP.IsProductEnd.exists_eLpNorm_sub_le`: the slices agree in the mean.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {a a' X X' : Fin 4 → M → ℍ[ℝ]} {x x' : Fin 3 → N → ℍ[ℝ]} {v : M → ℍ[ℝ]}

/-- The failure of `v` to carry `X` to `X'`, from that for forms `a` and `a'` nearby. -/
def errorSize (e : Fin 4 → (x : M) → TangentSpace I x) (a a' X X' : Fin 4 → M → ℍ[ℝ]) (v : M → ℍ[ℝ])
    (z : M) : ℝ :=
  ‖toForm (gaugeTransform e v a - a') z‖ + (‖toForm (a - X) z‖ + ‖toForm (a' - X') z‖)

/-- Differences of forms in the frame of the product. -/
theorem IsProductEnd.norm_productForm_sub_le (h : IsProductEnd G f e τ R j) (A B : Fin 4 → M → ℍ[ℝ])
    (k : Fin 4) (p : ℝ × N) :
    ‖productForm R j A k p - productForm R j B k p‖ ≤ ‖toForm (A - B) (j p)‖ := by
  rw [← h.isProductPart.norm_toForm_productForm]
  refine le_trans (le_of_eq (congrArg norm ?_)) (PiLp.norm_apply_le
    (toForm (productForm R j (A - B)) p) k)
  simp [productForm, smul_sub]

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N]

/-- **The slices of a gauge transformation** on a product end where forms are near constant ones. -/
theorem IsProductEnd.norm_defect_le (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) {t : ℝ} (ht : 0 < t) (hX : IsConstantAt R j X x t)
    (hX' : IsConstantAt R j X' x' t) {y : N}
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v (j (t, y))) (hv1 : ‖v (j (t, y))‖ = 1) :
    ‖deriv (fun r => v (j (r, y))) t‖ ≤ errorSize e a a' X X' v (j (t, y)) ∧
      ∀ i, ‖defect f x x' (fun y => v (j (t, y))) i y‖ ≤ errorSize e a a' X X' v (j (t, y)) := by
  have hvj : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => v (j p)) (t, y) :=
    hv.comp (t, y) ((h.contMDiffAt (p := (t, y)) ht).mdifferentiableAt (by simp))
  have key : ∀ k, ‖defect (cylinderFrame f) (productForm R j X) (productForm R j X')
      (fun p => v (j p)) k (t, y)‖ ≤ errorSize e a a' X X' v (j (t, y)) := fun k => by
    have h1 : defect (cylinderFrame f) (productForm R j X) (productForm R j X')
        (fun p => v (j p)) k (t, y) = defect (cylinderFrame f) (productForm R j a)
          (productForm R j a') (fun p => v (j p)) k (t, y) +
          ((productForm R j X k (t, y) - productForm R j a k (t, y)) * v (j (t, y)) -
            v (j (t, y)) * (productForm R j X' k (t, y) - productForm R j a' k (t, y))) := by
      simp only [defect]
      noncomm_ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
    · rw [← norm_gaugeTransform_sub (f := fun p => v (j p)) (x := (t, y)) hv1,
        h.isProductPart.gaugeTransform_productForm hf (p := (t, y)) ht hv]
      exact h.norm_productForm_sub_le _ _ k _
    · rw [norm_mul, hv1, mul_one, norm_toForm_sub_comm]
      exact h.norm_productForm_sub_le _ _ k _
    · rw [norm_mul, hv1, one_mul, norm_toForm_sub_comm]
      exact h.norm_productForm_sub_le _ _ k _
  refine ⟨?_, fun i => ?_⟩
  · have h1 := key 0
    rwa [defect, (hX y).1, (hX' y).1, zero_mul, mul_zero, add_zero, sub_zero,
      frameDeriv_cylinderFrame_zero hvj] at h1
  · have h1 := key i.succ
    rwa [defect, (hX y).2, (hX' y).2, frameDeriv_cylinderFrame_succ hvj] at h1

variable [CompactSpace N]

/-- **The slices of an equivalence** have bounded derivatives. -/
theorem IsProductEnd.exists_norm_frameDeriv_slice_le (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (hx : ∀ i, Continuous (x i)) (hx' : ∀ i, Continuous (x' i))
    (hX : ∀ t, 1 ≤ t → IsConstantAt R j X x t) (hX' : ∀ t, 1 ≤ t → IsConstantAt R j X' x' t)
    {m m' : ℝ} (hm : ∀ z, 0 < τ z → ‖toForm (a - X) z‖ ≤ m)
    (hm' : ∀ z, 0 < τ z → ‖toForm (a' - X') z‖ ≤ m') (hv : v ∈ gaugeGroup I q)
    (hva : gaugeTransform e v a = a') :
    ∃ K : ℝ, ∀ t, 1 ≤ t → ∀ i y, ‖frameDeriv f i (fun y => v (j (t, y))) y‖ ≤ K := by
  choose C hC using fun i => isCompact_univ.exists_bound_of_continuousOn (hx i).continuousOn
  choose C' hC' using fun i => isCompact_univ.exists_bound_of_continuousOn (hx' i).continuousOn
  refine ⟨(m + m') + ((∑ i, |C i|) + ∑ i, |C' i|), fun t ht i y => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have h1 := (h.norm_defect_le (a := a) (a' := a') hf ht0 (hX t ht) (hX' t ht) (y := y)
    (hv.1.mdifferentiableAt (by simp)) (hv.2.1 _)).2 i
  have h2 : errorSize e a a' X X' v (j (t, y)) ≤ m + m' := by
    have h3 : 0 < τ (j (t, y)) := ht0.trans_eq (h.height (t, y) ht0).symm
    rw [errorSize, hva, sub_self, show toForm (0 : Fin 4 → M → ℍ[ℝ]) (j (t, y)) = 0 from rfl,
      norm_zero, zero_add]
    exact add_le_add (hm _ h3) (hm' _ h3)
  have h4 : frameDeriv f i (fun y => v (j (t, y))) y = defect f x x' (fun y => v (j (t, y))) i y +
      (v (j (t, y)) * x' i y - x i y * v (j (t, y))) := by
    rw [defect]
    abel
  rw [h4]
  refine norm_add_le_of_le (h1.trans h2) ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_mul, hv.2.1, one_mul, mul_one, add_comm]
  exact add_le_add (((hC i y (mem_univ y)).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (((hC' i y (mem_univ y)).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun i => |C' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N]

/-- What holds almost everywhere holds almost everywhere on some slice. -/
theorem IsProductEnd.exists_ae_slice (h : IsProductEnd G f e τ R j) (hτ : Measurable τ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) {P : M → Prop}
    (hP : ∀ᵐ z ∂frameVolume e, P z) {r : ℝ} (hr : 0 < r) :
    ∃ t, r ≤ t ∧ ∀ᵐ y ∂frameVolume f, P (j (t, y)) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, hmap⟩ := h.map_prod_restrict hf he (S := Icc r (r + 1)) measurableSet_Icc
    (fun t ht => hr.trans_le ht.1) hτ
  have h1 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm (hmap ▸ ae_restrict_of_ae hP))
  have h2 : (ae (volume.restrict (Icc r (r + 1)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    simp
  obtain ⟨t, h3, h4⟩ := (h1.and (ae_restrict_mem measurableSet_Icc)).exists
  exact ⟨t, h4.1, h3⟩

/-- **Slices of square integrable functions** are small at some late times. -/
theorem IsProductEnd.exists_slice_eLpNorm_le (h : IsProductEnd G f e τ R j) (hτ : Measurable τ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) {W : Type*}
    [NormedAddCommGroup W] {F : M → W} (hF : MemLp F 2 (frameVolume e)) (r : ℝ) {η : ℝ≥0}
    (hη : 0 < η) : ∃ t, r ≤ t ∧ eLpNorm (fun y => F (j (t, y))) 2 (frameVolume f) ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨c, hc, hFc⟩ := ((eventually_ge_atTop (max r 1)).and ((tendsto_eLpNorm_indicator_le hτ
    two_ne_zero ENNReal.ofNat_ne_top hF).eventually_lt_const (ENNReal.coe_pos.2 hη))).exists
  have hc1 := (le_max_right r 1).trans hc
  obtain ⟨hm, hmap⟩ := h.map_prod_restrict hf he (S := Icc c (c + 1)) measurableSet_Icc
    (fun t ht => one_pos.trans_le (hc1.trans ht.1)) hτ
  have hFm : AEStronglyMeasurable F
      (((volume.restrict (Icc c (c + 1))).prod (frameVolume f)).map j) := by
    rw [hmap]
    exact hF.1.mono_measure Measure.restrict_le_self
  obtain ⟨t, ht, h1⟩ := exists_eLpNorm_slice_le (hFm.comp_aemeasurable hm)
  refine ⟨t, (le_max_left r 1).trans (hc.trans ht.1), h1.trans (le_trans ?_ hFc.le)⟩
  rw [← eLpNorm_map_measure hFm hm, hmap,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_le measurable_const hτ)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => hz.1) le_rfl)

variable [T2Space N]

/-- **Equivalent connections** have equivalent limits on a product end. -/
theorem IsProductEnd.isGaugeEquivalent_of_gaugeTransform_eq (h : IsProductEnd G f e τ R j)
    (hτ : Measurable τ) (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist f q) (hx : IsConnection J q x) (hx' : IsConnection J q x')
    (hXx : ∀ t, 1 ≤ t → IsConstantAt R j X x t) (hXx' : ∀ t, 1 ≤ t → IsConstantAt R j X' x' t)
    (haX : MemLp ({y | 0 < τ y}.indicator (toForm (a - X))) 2 (frameVolume e))
    (haX' : MemLp ({y | 0 < τ y}.indicator (toForm (a' - X'))) 2 (frameVolume e))
    (hv : v ∈ gaugeGroup I q) (hva : gaugeTransform e v a = a') : IsGaugeEquivalent f q x x' := by
  by_contra hno
  obtain ⟨ε, hε, hεu⟩ := exists_lt_eLpNorm_gaugeTransform_sub hf ht hx hx' hno
  obtain ⟨t, ht1, hFt⟩ := h.exists_slice_eLpNorm_le hτ hf he (haX.norm.add haX'.norm) 1 hε
  have ht0 : 0 < t := one_pos.trans_le ht1
  obtain ⟨i, hi⟩ := hεu _ (h.slice_mem_gaugeGroup hv ht0)
  refine hi.not_ge (le_trans (eLpNorm_mono fun y => ?_) hFt)
  have h1 := (h.norm_defect_le (a := a) (a' := a') hf ht0 (hXx t ht1) (hXx' t ht1) (y := y)
    (hv.1.mdifferentiableAt (by simp)) (hv.2.1 _)).2 i
  have h2 : j (t, y) ∈ {y | 0 < τ y} := ht0.trans_eq (h.height (t, y) ht0).symm
  rw [errorSize, hva, sub_self, show toForm (0 : Fin 4 → M → ℍ[ℝ]) (j (t, y)) = 0 from rfl,
    norm_zero, zero_add] at h1
  refine ((norm_gaugeTransform_sub (f := fun y => v (j (t, y))) (x := y) (hv.2.1 _) i).trans_le
    (h1.trans_eq ?_)).trans (le_abs_self _)
  simp [indicator_of_mem h2]

variable [T2Space M] [SigmaCompactSpace M]

/-- **Gauge transformations between connections with limits** hardly depend on the time on a long
neck. -/
theorem IsProductEnd.exists_eLpNorm_sub_le (h : IsProductEnd G f e τ R j) (hτ : Continuous τ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist f q)
    (hx : IsConnection J q x)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f x h i y = 0) → h = 0)
    {w w' : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J q) (hw' : w' ∈ gaugeGroup J q)
    (ha : IsConnection I q a) (ha' : IsConnection I q a') (hX : IsConnection I q X)
    (hX' : IsConnection I q X') (hXx : ∀ t, 1 ≤ t → IsConstantAt R j X (gaugeTransform f w x) t)
    (hXx' : ∀ t, 1 ≤ t → IsConstantAt R j X' (gaugeTransform f w' x) t)
    (haX : MemLp ({y | 0 < τ y}.indicator (toForm (a - X))) 2 (frameVolume e))
    (haX' : MemLp ({y | 0 < τ y}.indicator (toForm (a' - X'))) 2 (frameVolume e)) {η : ℝ≥0}
    (hη : 0 < η) : ∃ (δ : ℝ≥0) (r : ℝ), 0 < δ ∧ 1 ≤ r ∧ ∀ T, r + 1 ≤ T → ∀ v : M → ℍ[ℝ],
      (∀ z, τ z < 2 * T → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v z ∧ ‖v z‖ = 1 ∧
        ∀ g : G, v (g • z) * q g = q g * v z) →
      eLpNorm (toForm (gaugeTransform e v a - a')) 2 ((frameVolume e).restrict {z | τ z ≤ T}) ≤ δ →
        ∀ s ∈ Icc r T, ∀ t ∈ Icc r T,
          eLpNorm (fun y => v (j (t, y)) - v (j (s, y))) 2 (frameVolume f) ≤ η := by
  obtain ⟨ε, hε, hεv⟩ := exists_eLpNorm_sub_le_of_defect hf ht hx h0 hη
  have hδ : 0 < ε / 2 / 2 := by positivity
  -- the forms are near constant ones after the time `r`
  obtain ⟨r, hr1, hra, hra'⟩ : ∃ r : ℝ, 1 ≤ r ∧
      eLpNorm ({y | r ≤ τ y}.indicator ({y | 0 < τ y}.indicator (toForm (a - X)))) 2
        (frameVolume e) ≤ (ε / 2 / 2 : ℝ≥0) ∧
      eLpNorm ({y | r ≤ τ y}.indicator ({y | 0 < τ y}.indicator (toForm (a' - X')))) 2
        (frameVolume e) ≤ (ε / 2 / 2 : ℝ≥0) := by
    have h1 := tendsto_eLpNorm_indicator_le hτ.measurable two_ne_zero ENNReal.ofNat_ne_top haX
    have h2 := tendsto_eLpNorm_indicator_le hτ.measurable two_ne_zero ENNReal.ofNat_ne_top haX'
    obtain ⟨r, h3, h4, h5⟩ := ((eventually_ge_atTop 1).and
      ((h1.eventually_lt_const (ENNReal.coe_pos.2 hδ)).and
        (h2.eventually_lt_const (ENNReal.coe_pos.2 hδ)))).exists
    exact ⟨r, h3, h4.le, h5.le⟩
  refine ⟨ε / 2, r, by positivity, hr1, fun T hT v hv hva s hs t ht' => ?_⟩
  set V : ℝ × N → ℍ[ℝ] := fun p => w p.2 * (v (j p) * (w' p.2)⁻¹) with hV
  set Φ := errorSize e a a' X X' v with hΦ
  have hpos : ∀ t ∈ Icc r T, 0 < t := fun t ht => by linarith [ht.1]
  have hvt : ∀ t ∈ Icc r T, ∀ y, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v (j (t, y)) ∧ ‖v (j (t, y))‖ = 1 ∧
      ∀ g : G, v (g • j (t, y)) * q g = q g * v (j (t, y)) := fun t ht y =>
    hv _ ((h.height (t, y) (hpos t ht)).trans_lt (by linarith [ht.2]))
  have hvr : ∀ t ∈ Icc r T, ∀ y, ContDiffAt ℝ 1 (fun r => v (j (r, y))) t := fun t ht y => by
    have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun r => v (j (r, y))) t :=
      (hvt t ht y).1.comp t ((h.contMDiffAt (p := (t, y)) (hpos t ht)).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const))
    exact h1.contDiffAt.of_le (by simp)
  have hvs : ∀ t ∈ Icc r T, ∀ y, ContMDiffAt J 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => v (j (t, y))) y :=
    fun t ht y => (hvt t ht y).1.comp y ((h.contMDiffAt (p := (t, y)) (hpos t ht)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))
  have hbd := fun t (ht : t ∈ Icc r T) y => h.norm_defect_le (a := a) (a' := a') hf (hpos t ht)
    (hXx t (hr1.trans ht.1)) (hXx' t (hr1.trans ht.1))
    ((hvt t ht y).1.mdifferentiableAt (by simp)) (hvt t ht y).2.1
  have hw1 : ∀ {u : N → ℍ[ℝ]}, u ∈ gaugeGroup J q → ∀ b y, ‖u y * b‖ = ‖b‖ := fun hu b y => by
    rw [norm_mul, hu.2.1, one_mul]
  have hw1' : ∀ b y, ‖b * (w' y)⁻¹‖ = ‖b‖ := fun b y => by
    rw [norm_mul, norm_inv, hw'.2.1, inv_one, mul_one]
  -- the size of the error
  obtain ⟨hm, hmap⟩ := h.map_prod_restrict hf he (S := Icc r T) measurableSet_Icc hpos hτ.measurable
  have hA1 : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsConnection I q B →
      Continuous (toForm (A - B)) := fun hA hB => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (hA i).1.continuous.sub (hB i).1.continuous)
  have hA2 : ContinuousOn (toForm (gaugeTransform e v a - a')) (τ ⁻¹' Icc r T) := fun z hz => by
    refine ContinuousAt.continuousWithinAt ((PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun i => ContinuousAt.sub (contMDiffAt_gaugeTransform he ((ha i).1 z)
        ?_).continuousAt ((ha' i).1 z).continuousAt))
    have h1 : τ z < 2 * T := by linarith [hz.1, hz.2]
    filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds h1] with z' hz'
      using ⟨(hv z' hz').1, (hv z' hz').2.1⟩
  have hΦm : AEStronglyMeasurable Φ
      (((volume.restrict (Icc r T)).prod (frameVolume f)).map j) := by
    rw [hmap]
    exact (hA2.norm.add ((hA1 ha hX).norm.add (hA1 ha' hX').norm).continuousOn).aestronglyMeasurable
      (measurableSet_Icc.preimage hτ.measurable)
  refine (eLpNorm_congr_norm_ae (ae_of_all _ fun y => ?_)).trans_le (hεv V (fun p => Φ (j p)) r T hT
    (fun t ht => ⟨?_, fun y => ⟨?_, ?_, fun i => ?_⟩⟩) ?_ ?_ s hs t ht')
  · show _ = ‖V (t, y) - V (s, y)‖
    rw [hV]
    simp only
    rw [← mul_sub, ← sub_mul, hw1 hw, hw1']
  · refine mul_mem hw (mul_mem ⟨fun y => ?_, fun y => (hvt t ht y).2.1, fun g y => ?_⟩
      (inv_mem_gaugeGroup hw'))
    · exact hvs t ht y
    · show v (j (t, g • y)) * q g = _
      rw [h.smul g t y (hpos t ht)]
      exact (hvt t ht y).2.2 g
  · exact (contDiffAt_const (c := w y)).mul ((hvr t ht y).mul (contDiffAt_const (c := (w' y)⁻¹)))
  · have h1 : deriv (fun r => V (r, y)) t = w y * (deriv (fun r => v (j (r, y))) t * (w' y)⁻¹) := by
      have h2 := (hvr t ht y).differentiableAt one_ne_zero
      rw [hV]
      simp only
      rw [deriv_const_mul _ (h2.mul_const _), deriv_mul_const h2]
    rw [h1, hw1 hw, hw1']
    exact (hbd t ht y).1
  · have h1 : defect f x x (fun y => V (t, y)) i y = w y * (defect f (gaugeTransform f w x)
        (gaugeTransform f w' x) (fun y => v (j (t, y))) i y * (w' y)⁻¹) := by
      have h2 := (inv_mem_gaugeGroup hw').1 y
      rw [hV]
      simp only
      rw [defect_mul (B := gaugeTransform f w x) (hw.1.mdifferentiableAt (by simp))
        ((contMDiffAt_mul (hvs t ht y) h2).mdifferentiableAt (by simp)),
        defect_gaugeTransform (ne_zero_of_mem_gaugeGroup hw y), zero_mul, zero_add,
        defect_mul (B := gaugeTransform f w' x) ((hvs t ht y).mdifferentiableAt (by simp))
          (h2.mdifferentiableAt (by simp)), defect_gaugeTransform_inv
          (hw'.1.mdifferentiableAt (by simp)) (ne_zero_of_mem_gaugeGroup hw' y), mul_zero, add_zero]
    rw [h1, hw1 hw, hw1']
    exact (hbd t ht y).2 i
  · exact hΦm.comp_aemeasurable hm
  · refine (eLpNorm_map_measure hΦm hm).symm.trans_le ?_
    rw [hmap]
    have htail : ∀ {B : M → FormSpace}, eLpNorm ({y | r ≤ τ y}.indicator
        ({y | 0 < τ y}.indicator B)) 2 (frameVolume e) ≤ (ε / 2 / 2 : ℝ≥0) →
          eLpNorm (fun z => ‖B z‖) 2 ((frameVolume e).restrict (τ ⁻¹' Icc r T)) ≤
            (ε / 2 / 2 : ℝ≥0) := fun {B} hB => by
      refine le_trans ?_ hB
      rw [eLpNorm_norm]
      refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem (measurableSet_Icc.preimage hτ.measurable)] with z hz
      rw [indicator_of_mem (show z ∈ {y | r ≤ τ y} from hz.1),
        indicator_of_mem (show z ∈ {y | 0 < τ y} from hpos _ hz)]
    have h1 := eLpNorm_add_le (p := 2) (μ := (frameVolume e).restrict (τ ⁻¹' Icc r T))
      (hA2.norm.aestronglyMeasurable (measurableSet_Icc.preimage hτ.measurable))
      ((hA1 ha hX).norm.add (hA1 ha' hX').norm).aestronglyMeasurable one_le_two
    have h2 := eLpNorm_add_le (p := 2) (μ := (frameVolume e).restrict (τ ⁻¹' Icc r T))
      (hA1 ha hX).norm.aestronglyMeasurable (hA1 ha' hX').norm.aestronglyMeasurable one_le_two
    have h3 : eLpNorm (fun z => ‖toForm (gaugeTransform e v a - a') z‖) 2
        ((frameVolume e).restrict (τ ⁻¹' Icc r T)) ≤ (ε / 2 : ℝ≥0) := by
      rw [eLpNorm_norm]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => hz.2) le_rfl)).trans hva
    refine h1.trans ((add_le_add h3 (h2.trans (add_le_add (htail hra) (htail hra')))).trans ?_)
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_halves, add_halves]

end FurtherProofs.PropertyP
