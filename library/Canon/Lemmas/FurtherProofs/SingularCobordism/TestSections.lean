/-
Smooth sections with compact support over the complement of a surface, over an orbifold.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.SingularCobordism.Descent
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold

/-!
# Sections with compact support over the complement of a surface

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  The
smooth one-forms with compact support over the complement of the surface and the sheet are those
over the orbifold which vanish near the rest.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_isSmooth_readPath`,
  `FurtherProofs.Orbifold.IsCobordism.exists_mem_testSections`: the sections over the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (ImaginaryForm IsSmoothOver component imaginaryPart readPath
  toForm)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

/-- The topology of the orbifold over the complement of surface and sheet. -/
theorem comap_nhds_le (h : IsCobordism W G A₀ R F r) {x : X} (hx : (r x).2 ∈ W (r x).1) :
    comap r (𝓝 (r x)) ≤ 𝓝 x := by
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.isReading.exists_section (y := y) hx
  have h0 : Tendsto Ψ (𝓝 (r (proj y))) (𝓝 (extChartAt I y y)) := by
    rw [← hΨ0.self_of_nhds]
    exact hΨ.continuousAt
  have h1 : Tendsto (fun q => proj ((extChartAt I y).symm (Ψ q))) (𝓝 (r (proj y)))
      (𝓝 (proj y)) := by
    have h2 := (continuousAt_extChartAt_symm (I := I) y).tendsto
    rw [extChartAt_to_inv] at h2
    exact (continuous_proj.tendsto y).comp (h2.comp h0)
  intro N hN
  refine mem_comap.2 ⟨_, (h1.eventually hN).and hΨ1, fun z hz => ?_⟩
  have h2 : r (proj ((extChartAt I y).symm (Ψ (r z)))) = r z := by
    refine hz.2.trans ?_
    rw [h.norm_eq_one z, inv_one, one_smul]
  exact h.injective h2 ▸ hz.1

/-- Compact parts of the complement of surface and sheet are compact parts of the orbifold. -/
theorem isCompact_preimage (h : IsCobordism W G A₀ R F r) {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K)
    (hKW : ∀ p ∈ K, p.2 ∈ W p.1) : IsCompact (r ⁻¹' K) := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun U hU => ?_
  obtain ⟨q, hq, hUq⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (U.map r) (by simpa using hU)
  obtain ⟨x, rfl : r x = q⟩ := h.mem_range (hKW q hq)
  exact ⟨x, hq, (map_le_iff_le_comap.1 hUq).trans (h.comap_nhds_le (hKW _ hq))⟩

omit [I.Boundaryless] in
/-- The components of a section with compact support are smooth over the complement. -/
theorem isSmoothOver_component (h : IsCobordism W G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces W G).testSections) (ν : Fin 4) :
    IsSmoothOver W (component φ ν) := by
  have h1 : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ⊆ {p | p.2 ≠ 0} := fun p hp hp0 => by
    obtain ⟨x, hx⟩ := h.mem_range hp
    have h1 := h.norm_eq_one x
    rw [hx, hp0, smul_zero, norm_zero] at h1
    exact zero_ne_one h1
  exact ν.cases (hφ.1.mono h1) fun a => (hφ.2.1 a).mono h1

/-- **Sections with compact support** over the complement as sections over the orbifold. -/
theorem exists_isSmooth_readPath (h : IsCobordism W G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces W G).testSections) :
    ∃ u : X → ImaginaryForm 4, F.imaginaryForms.IsSmooth u ∧ HasCompactSupport u ∧
      ∀ x, toForm (u x) = readPath R r φ x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  have h1 := h.isSmoothOver_component hφ
  obtain ⟨-, -, h3, K, hK, hKW, h0⟩ := hφ
  have h4 (x : X) (hx : r x ∉ K) : readPath R r φ x = 0 := by
    have h5 := h0 (r x).1 (r x).2 hx
    have h6 (ν : Fin 4) : component φ ν (r x).1 (r x).2 = 0 := ν.cases h5.1 h5.2
    exact PiLp.ext fun μ => by simp [readPath, h6]
  have h5 : F.forms.IsSmooth (readPath R r φ) := by
    refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : (r (proj y)).2 ∈ W (r (proj y)).1
    · exact h.isReading.isSmoothAt_readPath h1 hy
    · refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
        (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y) ?_
      filter_upwards [(hK.isClosed.preimage
        (h.continuous.comp continuous_proj)).isOpen_compl.mem_nhds fun h5 => hy (hKW _ h5)]
        with z hz using h4 _ hz
  refine ⟨fun x => imaginaryPart (readPath R r φ x),
    QuaternionBundle.isParallel_imaginaryPart.isSmooth h5,
    .intro (h.isCompact_preimage hK hKW) fun x hx => ?_, fun x =>
      InstantonKnot.toForm_imaginaryPart fun μ => ?_⟩
  · rw [h4 x hx, map_zero]
  · have h6 (ν : Fin 4) : (component φ ν (r x).1 (r x).2).re = 0 :=
      ν.cases (h3 _ _).1 (h3 _ _).2
    exact InstantonKnot.imaginary.sum_mem fun ν _ => InstantonKnot.imaginary.smul_mem _ (h6 ν)

/-- The components of a smooth one-form over the orbifold are smooth over the complement. -/
private theorem isSmoothOver_extend (h : IsCobordism W G A₀ R F r) {u : X → ImaginaryForm 4}
    (hu : F.imaginaryForms.IsSmooth u) (μ : Fin 4) :
    IsSmoothOver W fun t x => Function.extend r (fun y => toForm (u y) μ) 0 (t, x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine h.isReading.isSmoothOver_of_isSmoothAt (fun t x hx => ?_) fun y hy => ?_
  · obtain ⟨z, hz⟩ := h.mem_range hx
    exact ⟨lift z, (congrArg r (proj_lift z)).trans hz⟩
  · obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hy
    have h2 := (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1
      (InstantonKnot.MetricBundle.isSmooth_iff.1 (QuaternionBundle.isParallel_toForm.isSmooth hu) y)
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ])
      μ).contDiff.contMDiff.contMDiffAt.comp y h2).congr_of_eventuallyEq ?_)
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
    refine ((h1 z hz).2.2.1 _).trans ((h.injective.extend_apply _ _ _).trans ?_)
    refine Eq.trans ?_ (F.onCover.forms_turn_apply k z _ μ).symm
    simp [(h1 z hz).2.1, (h1 z hz).2.2.1, Matrix.one_apply]

/-- **Sections with compact support** over the orbifold as sections over the complement. -/
theorem exists_mem_testSections (h : IsCobordism W G A₀ R F r) {u : X → ImaginaryForm 4}
    (hu : F.imaginaryForms.IsSmooth u) (hc : HasCompactSupport u)
    (hW : ∀ x ∈ tsupport u, (r x).2 ∈ W (r x).1) :
    ∃ φ ∈ (cobordismSpaces W G).testSections, ∀ x, readPath R r φ x = toForm (u x) := by
  let f (μ : Fin 4) : ℝ × ℍ[ℝ] → ℍ[ℝ] := Function.extend r (fun y => toForm (u y) μ) 0
  let g (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] := ∑ μ, (R t x)⁻¹ ν μ • f μ (t, x)
  have hf (μ : Fin 4) (x : X) : f μ (r x) = toForm (u x) μ := h.injective.extend_apply _ _ _
  have hK : IsCompact (r '' tsupport u) := hc.isCompact.image h.continuous
  have hKW : ∀ p ∈ r '' tsupport u, p.2 ∈ W p.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hW x hx
  have hi (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : (g ν t x).re = 0 := by
    refine InstantonKnot.imaginary.sum_mem fun μ _ => InstantonKnot.imaginary.smul_mem _ ?_
    by_cases h2 : (t, x) ∈ range r
    · obtain ⟨y, hy⟩ := h2
      rw [← hy, hf]
      exact InstantonKnot.re_toForm _ _
    · exact (congrArg _ (Function.extend_apply' _ _ _ h2)).trans rfl
  have h0 (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) (hx : (t, x) ∉ r '' tsupport u) : g ν t x = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h1 : f μ (t, x) = 0 := by
      by_cases h2 : (t, x) ∈ range r
      · obtain ⟨y, hy⟩ := h2
        rw [← hy, hf, image_eq_zero_of_notMem_tsupport fun h3 => hx ⟨y, h3, hy⟩, map_zero]
        rfl
      · exact Function.extend_apply' _ _ _ h2
    rw [h1, smul_zero]
  have hg (ν : Fin 4) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g ν p.1 (‖p.2‖⁻¹ • p.2))
      {p | p.2 ≠ 0} := fun p hp => by
    by_cases hpW : ‖p.2‖⁻¹ • p.2 ∈ W p.1
    · have h1 (μ : Fin 4) : IsSmoothOver W fun t x => (R t x)⁻¹ ν μ :=
        PropertyP.contDiffOn_matrix_inv_apply h.isReading.isSmoothOver
          (fun p hp => (h.isReading.det_pos hp).ne') ν μ
      exact ((ContDiffOn.sum fun μ _ => (h1 μ).smul (h.isSmoothOver_extend hu μ)).contDiffAt
        (h.isReading.isOpen.mem_nhds hpW)).contDiffWithinAt
    · have h1 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) p :=
        continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hp)).smul
          continuousAt_snd)
      refine ((contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [h1.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h2 =>
        hpW (hKW _ h2))] with q hq using h0 _ _ _ hq
  refine ⟨fun t => (g 0 t, fun a => g a.succ t), ⟨hg 0, fun a => hg a.succ, fun t x =>
    ⟨hi 0 t x, fun a => hi _ t x⟩, _, hK, hKW, fun t x hx => ⟨h0 0 t x hx, fun a =>
      h0 _ t x hx⟩⟩, fun x => PiLp.ext fun μ => ?_⟩
  have h1 (ν : Fin 4) : component (fun t => (g 0 t, fun a => g a.succ t)) ν = g ν :=
    ν.cases rfl fun _ => rfl
  simp only [readPath, h1, g, hf]
  by_cases hx : (r x).2 ∈ W (r x).1
  · simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.isReading.det_pos hx).ne')]
    simp [Matrix.one_apply]
  · simp [image_eq_zero_of_notMem_tsupport fun h2 => hx (hW x h2)]

end FurtherProofs.Orbifold.IsCobordism
