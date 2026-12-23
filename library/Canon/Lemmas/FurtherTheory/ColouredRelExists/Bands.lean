/-
Flat bands along regular curves of an oriented surface.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Fields
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Skein.BoundaryTangle

/-!
# Flat bands along curves

Along a closed regular curve of an oriented surface there is a band which is periodic, and along
a regular arc a rectangle which is unchanged near its two ends.  Both are immersed along the
curve; their widths are left to the tubular neighbourhood lemmas of relative links.

## Main results

* `FurtherTheory.ColouredRelExists.exists_loopBand`: the band along a closed curve.
* `FurtherTheory.ColouredRelExists.exists_arcBand`: the rectangle along an arc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F) {γ : ℝ → F} {Φ : ℝ × ℝ → F}
  {J : Set ℝ}

variable {o} in
/-- A field is smooth in a strip of positive width over a compact set of parameters. -/
theorem IsField.exists_width (h : IsField o γ Φ J) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ s ∈ K, ∀ t : ℝ, |t| ≤ ρ →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ (s, t) := by
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t s => ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ (s, t)) fun s hs =>
        (continuous_swap.tendsto ((0 : ℝ), s)).eventually (h.smooth s (hKJ hs)))
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, min_le_right _ _,
    fun s hs t ht => hsub ?_ s hs⟩
  rw [Real.dist_eq, sub_zero]
  linarith [min_le_left (r / 2) 1]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A composite with a differentiable change of the parameters of injective differential. -/
theorem injective_mfderiv_comp {Θ : ℝ × ℝ → F} {ρ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hΘ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Θ (ρ q)) (hρ : DifferentiableAt ℝ ρ q)
    (hρi : Function.Injective (fderiv ℝ ρ q))
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Θ (ρ q))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Θ ∘ ρ) q) := by
  rw [mfderiv_comp q hΘ hρ.mdifferentiableAt, mfderiv_eq_fderiv]
  exact hi.comp hρi

include o in
/-- **The band along a closed curve.** -/
theorem exists_loopBand {ℓ : ℝ → F} (hℓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ℓ)
    (hper : ∀ s, ℓ (s + 1) = ℓ s) (hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ℓ s ≠ 0) :
    ∃ β : ℝ × ℝ → F, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β ∧ (∀ s t, β (s + 1, t) = β (s, t)) ∧
      (∀ s, β (s, 0) = ℓ s) ∧
      ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) β ((s, 0) : ℝ × ℝ)) := by
  obtain ⟨ψ, hψp, hψ, hψ', hψpos⟩ := exists_positiveChart o (ℓ 0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hℓ.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hψp))
  set e := min r (1 / 4)
  have he : 0 < e := lt_min hr (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Φ, hΦ⟩ := exists_chartField (o := o) hψ hψ' hψpos (u := -e) (v := e)
    hℓ.contMDiffOn (fun s _ => hreg s) fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 hs).trans_le (min_le_left _ _))
  -- the same field one period later
  set T : ℝ → ℝ × ℝ → ℝ × ℝ := fun k q => (-k + 1 * q.1, 0 + 1 * q.2)
  have hTs : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (T k) := fun k =>
    (show ContDiff ℝ ∞ (T k) by fun_prop).contMDiff
  have hΦ₁ : IsField o ℓ (Φ ∘ T 1) (Ioo (1 - e) (1 + e)) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    all_goals
      have hs' : -1 + 1 * s ∈ Ioo (-e) e := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · show Φ (-1 + 1 * s, 0 + 1 * 0) = ℓ s
      rw [mul_zero, add_zero, hΦ.core _ hs', ← hper (-1 + 1 * s)]
      ring_nf
    · have h1 : T 1 (s, 0) = ((-1 + 1 * s, 0) : ℝ × ℝ) := by simp [T]
      filter_upwards [(hTs 1).continuous.continuousAt.eventually (h1.symm ▸ hΦ.smooth _ hs')]
        with q hq using hq.comp q (hTs 1 q)
    · exact preservesAt_affine o (by simpa using hΦ.positive _ hs')
        (by simpa using hΦ.mdifferentiableAt hs') (by norm_num)
  obtain ⟨Ξ, hΞ, hl, hr'⟩ := exists_field (o := o) (A := -(e / 2)) (a₀ := e / 4) (a₁ := e / 2)
    (b₁ := 1 - e / 2) (b₀ := 1 - e / 4) (B := 1 + e / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hℓ.contMDiffOn (fun s _ => hreg s)
    (hΦ.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    (hΦ₁.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
  obtain ⟨ρ, hρ, -, hρΞ⟩ := hΞ.exists_width (K := Icc 0 1) isCompact_Icc
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set P : ℝ × ℝ → F := fun q => Ξ (Int.fract q.1, q.2)
  have hseam : ∀ q : ℝ × ℝ, -(e / 4) ≤ q.1 → q.1 ≤ e / 4 → Ξ (q.1 + 1, q.2) = Ξ q :=
    fun q h1 h2 => by
    rw [hl q h2, hr' (q.1 + 1, q.2) (by show _ ≤ q.1 + 1; linarith)]
    simp [T]
  -- near every point the periodic map is a shift of the field
  have hloc : ∀ q : ℝ × ℝ, P =ᶠ[𝓝 q] Ξ ∘ T ⌊q.1⌋ := by
    intro q
    set k : ℤ := ⌊q.1⌋
    have h0 : (k : ℝ) ≤ q.1 := Int.floor_le _
    have h1 : q.1 < k + 1 := Int.lt_floor_add_one _
    filter_upwards [(continuous_fst.continuousAt (x := q)).preimage_mem_nhds
      (Ioo_mem_nhds (show (k : ℝ) - e / 4 < q.1 by linarith) h1)] with p hp
    simp only [P, Function.comp, T, one_mul, zero_add]
    rcases le_or_gt (k : ℝ) p.1 with h | h
    · rw [Int.fract, show ⌊p.1⌋ = k from Int.floor_eq_iff.2 ⟨h, hp.2⟩]
      ring_nf
    · have hf : ⌊p.1⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hp.1], by
        push_cast; linarith⟩
      rw [Int.fract, hf, ← hseam (-(k : ℝ) + p.1, p.2) (by show _ ≤ -(k : ℝ) + p.1; linarith [hp.1])
        (by show -(k : ℝ) + p.1 ≤ _; linarith)]
      push_cast
      ring_nf
  set c : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ρ * bandClamp q.2)
  have hc : ContDiff ℝ ∞ c :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_bandClamp.comp contDiff_snd))
  have hfr : ∀ s : ℝ, -(⌊s⌋ : ℝ) + 1 * s = Int.fract s := fun s => by rw [Int.fract]; ring
  refine ⟨P ∘ c, fun q => ?_, fun s t => ?_, fun s => ?_, fun s => ?_⟩
  · have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ξ (T ⌊q.1⌋ (c q)) := by
      rw [show T ⌊q.1⌋ (c q) = (Int.fract q.1, ρ * bandClamp q.2) by
        show (-(⌊q.1⌋ : ℝ) + 1 * q.1, 0 + 1 * (ρ * bandClamp q.2)) = _
        rw [hfr, zero_add, one_mul]]
      refine hρΞ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _ ?_
      rw [abs_mul, abs_of_pos hρ]
      exact mul_le_of_le_one_right hρ.le (abs_bandClamp_le _)
    exact ((hs.comp (c q) (hTs _ (c q))).congr_of_eventuallyEq (hloc (c q))).comp q
      (hc.contMDiff q)
  · simp [P, c]
  · show Ξ (Int.fract s, ρ * bandClamp 0) = ℓ s
    rw [bandClamp_zero, mul_zero,
      hΞ.core _ ⟨by linarith [Int.fract_nonneg s], by linarith [Int.fract_lt_one s]⟩, Int.fract]
    have := Function.Periodic.sub_int_mul_eq (f := ℓ) hper ⌊s⌋ (x := s)
    rwa [mul_one] at this
  · set A : ℝ × ℝ → ℝ × ℝ := fun p => (-(⌊s⌋ : ℝ) + 1 * p.1, 0 + ρ * p.2)
    have hm : Int.fract s ∈ Ioo (-(e / 2)) (1 + e / 2) :=
      ⟨by linarith [Int.fract_nonneg s], by linarith [Int.fract_lt_one s]⟩
    have heq : P ∘ c =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Ξ ∘ A := by
      have h2 : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), |p.2| ≤ 1 / 2 :=
        (continuous_snd.abs.tendsto ((s, (0 : ℝ)) : ℝ × ℝ)).eventually
          (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
      filter_upwards [hc.continuous.continuousAt.eventually (hloc (c (s, 0))), h2] with p hp hp2
      rw [Function.comp_apply, hp]
      simp [T, A, c, bandClamp_of_abs_le hp2]
    have hpos : stdPlane.PreservesAt o (Ξ ∘ A) (s, 0) := preservesAt_affine o
      (by rw [hfr, mul_zero, add_zero]; exact hΞ.positive _ hm)
      (by rw [hfr, mul_zero, add_zero]; exact hΞ.mdifferentiableAt hm)
      (by linarith)
    rw [heq.mfderiv_eq]
    exact injective_of_preservesAt o hpos

/-- **The rectangle along an arc.**  Fields at the two ends of a regular arc, smooth up to them,
continue along all of it to a rectangle which is unchanged near the ends. -/
theorem exists_arcBand {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo 0 1))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0) {Φ₀ Φ₁ : ℝ × ℝ → F}
    (h₀ : IsField o γ Φ₀ (Ioo 0 a)) (h₁ : IsField o γ Φ₁ (Ioo (1 - a) 1))
    (hs₀ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ₀ (Icc 0 a ×ˢ Icc (-1) 1))
    (hs₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ₁ (Icc (1 - a) 1 ×ˢ Icc (-1) 1)) :
    ∃ α : ℝ × ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ α bandRect ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α (s, 0) = γ s ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) α bandRect ((s, 0) : ℝ × ℝ))) ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ, (q.1 ≤ δ → α q = Φ₀ q) ∧ (1 - δ ≤ q.1 → α q = Φ₁ q) := by
  obtain ⟨Ξ, hΞ, hl, hr⟩ := exists_field (o := o) (A := a / 4) (a₀ := a / 2) (a₁ := a)
    (b₁ := 1 - a) (b₀ := 1 - a / 2) (B := 1 - a / 4) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (hγ.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    (fun s hs => hreg s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (h₀.mono (Ioo_subset_Ioo_left (by linarith))) (h₁.mono (Ioo_subset_Ioo_right (by linarith)))
  obtain ⟨ρ, hρ, hρ1, hρΞ⟩ := hΞ.exists_width (K := Icc (a / 2) (1 - a / 2)) isCompact_Icc
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set δ := a / 8 with hδ
  have hδ0 : 0 < δ := by linarith
  set χ : ℝ → ℝ := fun s =>
    Real.smoothTransition ((s - δ) / δ) * Real.smoothTransition ((1 - δ - s) / δ) with hχ
  set w : ℝ → ℝ := fun s => 1 - (1 - ρ) * χ s with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.sub (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))))
  have hw01 : ∀ s, w s ∈ Ioc (0 : ℝ) 1 := fun s => by
    have h1 : 0 ≤ χ s :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h2 : χ s ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    constructor <;> simp only [hw] <;> nlinarith
  have hwρ : ∀ s, a / 4 ≤ s → s ≤ 1 - a / 4 → w s = ρ := fun s h1 h2 => by
    simp only [hw, hχ, Real.smoothTransition.one_of_one_le
        (show 1 ≤ (s - δ) / δ by rw [le_div_iff₀ hδ0]; linarith),
      Real.smoothTransition.one_of_one_le
        (show 1 ≤ (1 - δ - s) / δ by rw [le_div_iff₀ hδ0]; linarith)]
    ring
  have hw1 : ∀ s, s ≤ δ ∨ 1 - δ ≤ s → w s = 1 := by
    rintro s (h | h)
    · simp [hw, hχ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : s - δ ≤ 0) hδ0.le)]
    · simp [hw, hχ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - δ - s ≤ 0) hδ0.le)]
  set N : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, w q.1 * q.2)
  have hN : ContDiff ℝ ∞ N := contDiff_fst.prodMk ((hws.comp contDiff_fst).mul contDiff_snd)
  have hNt : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → |w q.1 * q.2| ≤ w q.1 := fun q hq => by
    rw [abs_mul, abs_of_pos (hw01 _).1]
    exact mul_le_of_le_one_right (hw01 _).1.le (abs_le.2 hq)
  have hN1 : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → w q.1 * q.2 ∈ Icc (-1 : ℝ) 1 := fun q hq =>
    abs_le.1 ((hNt q hq).trans (hw01 _).2)
  set α : ℝ × ℝ → F := Ξ ∘ N
  have hαl : ∀ q : ℝ × ℝ, q.1 ≤ a / 2 → α q = Φ₀ (N q) := fun q hq => hl _ hq
  have hαr : ∀ q : ℝ × ℝ, 1 - a / 2 ≤ q.1 → α q = Φ₁ (N q) := fun q hq => hr _ hq
  refine ⟨α, ?_, fun s hs => ?_, δ, hδ0, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · intro q hq
    rcases lt_or_ge q.1 (a / 2) with h | h
    · have hnb : bandRect ∩ Prod.fst ⁻¹' Iio (a / 2) ∈ 𝓝[bandRect] q :=
        inter_mem_nhdsWithin _ (continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))
      refine ((((hs₀.comp (s := bandRect ∩ Prod.fst ⁻¹' Iio (a / 2)) hN.contMDiff.contMDiffOn
          fun p hp => ⟨⟨hp.1.1.1,
          le_trans (le_of_lt hp.2) (by linarith)⟩, hN1 p hp.1.2⟩) q ⟨hq, h⟩).mono_of_mem_nhdsWithin
        hnb).congr_of_eventuallyEq ?_ (hαl q h.le))
      filter_upwards [hnb] with p hp using hαl p (le_of_lt hp.2)
    rcases lt_or_ge (1 - a / 2) q.1 with h' | h'
    · have hnb : bandRect ∩ Prod.fst ⁻¹' Ioi (1 - a / 2) ∈ 𝓝[bandRect] q :=
        inter_mem_nhdsWithin _ (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h'))
      refine ((((hs₁.comp (s := bandRect ∩ Prod.fst ⁻¹' Ioi (1 - a / 2)) hN.contMDiff.contMDiffOn
          fun p hp => ⟨⟨le_trans (by linarith)
          (le_of_lt hp.2), hp.1.1.2⟩, hN1 p hp.1.2⟩) q ⟨hq, h'⟩).mono_of_mem_nhdsWithin
        hnb).congr_of_eventuallyEq ?_ (hαr q h'.le))
      filter_upwards [hnb] with p hp using hαr p (le_of_lt hp.2)
    exact ((hρΞ q.1 ⟨h, h'⟩ _ ((hNt q hq.2).trans (hwρ _ (by linarith) (by linarith)).le)).comp q
      (hN.contMDiff q)).contMDiffWithinAt
  · have hN0 : N (s, 0) = ((s, 0) : ℝ × ℝ) := by simp [N]
    obtain ⟨Θ, J, hΘ, hsJ, heq⟩ : ∃ Θ J, IsField o γ Θ J ∧ s ∈ J ∧
        α =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Θ ∘ N := by
      rcases le_or_gt s (a / 4) with h | h
      · refine ⟨Φ₀, Ioo 0 a, h₀, ⟨hs.1, by linarith⟩, ?_⟩
        filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
          (Iio_mem_nhds (show s < a / 2 by linarith) : Iio (a / 2) ∈ 𝓝 s)] with p hp
        exact hαl p (le_of_lt hp)
      rcases le_or_gt (1 - a / 4) s with h' | h'
      · refine ⟨Φ₁, Ioo (1 - a) 1, h₁, ⟨by linarith, hs.2⟩, ?_⟩
        filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
          (Ioi_mem_nhds (show 1 - a / 2 < s by linarith) : Ioi (1 - a / 2) ∈ 𝓝 s)] with p hp
        exact hαr p (le_of_lt hp)
      exact ⟨Ξ, _, hΞ, ⟨h, h'⟩, EventuallyEq.rfl⟩
    refine ⟨by rw [heq.eq_of_nhds, Function.comp_apply, hN0]; exact hΘ.core s hsJ, ?_⟩
    have hnb : bandRect ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [mfderivWithin_of_mem_nhds hnb, heq.mfderiv_eq]
    exact injective_mfderiv_comp (by rw [hN0]; exact hΘ.mdifferentiableAt hsJ)
      (hN.differentiable (by simp) _)
      (injective_fderiv_narrow _ (hws.differentiable (by simp) _) (hw01 _).1.ne')
      (by rw [hN0]; exact injective_of_preservesAt o (hΘ.positive s hsJ))
  · rw [hαl q (by linarith)]
    simp [N, hw1 q.1 (Or.inl hq)]
  · rw [hαr q (by linarith)]
    simp [N, hw1 q.1 (Or.inr hq)]

end FurtherTheory.ColouredRelExists
