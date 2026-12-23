/-
Haar measure in the chart at the identity of a compact Lie group.
-/
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Group.Prod

/-!
# Haar measure in the chart at the identity

In the translates of a small chart at the identity of a compact Lie group, Haar measure and
Lebesgue measure are comparable, as are their powers.  This comes from the fact that Lipschitz maps between spaces of the same dimension increase
Lebesgue measure by at most a constant factor.

## Main results

* `Goldman.exists_addHaar_image_le`: Lipschitz images in the same dimension.
* `Goldman.exists_haar_chart`: the comparison in one translate.
* `Goldman.exists_haar_pi_chart`: the comparison for powers.
-/

open Set Filter Function Module MeasureTheory LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology ENNReal NNReal Pointwise

noncomputable section

namespace Goldman

section Lebesgue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Lipschitz maps between spaces of the same dimension** increase Lebesgue measure by at most
a constant factor, which depends only on the Lipschitz constant. -/
theorem exists_addHaar_image_le (h : finrank ℝ X = finrank ℝ Y) (μ : Measure X)
    [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure] (K : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ (f : X → Y) (s : Set X), LipschitzOnWith K f s → ν (f '' s) ≤ c * μ s := by
  set mX : Measure X := μH[(finrank ℝ X : ℝ)] with hmX
  set mY : Measure Y := μH[(finrank ℝ Y : ℝ)] with hmY
  refine ⟨(ν.addHaarScalarFactor mY : ℝ≥0∞) * (K : ℝ≥0∞) ^ (finrank ℝ X : ℝ) *
      (mX.addHaarScalarFactor μ : ℝ≥0∞), ?_, fun f s hf => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)) ENNReal.coe_ne_top
  · have h1 : mY (f '' s) ≤ (K : ℝ≥0∞) ^ (finrank ℝ X : ℝ) * mX s := by
      rw [hmY, ← h]
      exact hf.hausdorffMeasure_image_le (by positivity)
    rw [Measure.isAddLeftInvariant_eq_smul mX μ, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul] at h1
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν mY]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl h1

end Lebesgue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

variable (G) in
/-- The part of the domain of the chart at the identity where the chart takes values in `O`. -/
abbrev chartDomain (O : Set E) : Set G :=
  (extChartAt 𝓘(ℝ, E) (1 : G)).source ∩ chart 𝓘(ℝ, E) G ⁻¹' O

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Where the chart takes values in an open set around the coordinates of the identity. -/
theorem chartDomain_isOpen {O : Set E} (hO : IsOpen O) (h0 : origin 𝓘(ℝ, E) G ∈ O) :
    IsOpen (chartDomain G O) ∧ (1 : G) ∈ chartDomain G O :=
  ⟨(continuousOn_extChartAt 1).isOpen_inter_preimage (isOpen_extChartAt_source 1) hO,
    mem_extChartAt_source 1, h0⟩

omit [FiniteDimensional ℝ E] in
/-- Near the coordinates of the identity, products and quotients of values of the inverse chart
lie in a given chart domain around the identity. -/
theorem exists_isOpen_mul_mem {O : Set E} (hO : IsOpen O) (h0 : origin 𝓘(ℝ, E) G ∈ O) :
    ∃ O' : Set E, IsOpen O' ∧ origin 𝓘(ℝ, E) G ∈ O' ∧ O' ⊆ O ∧ ∀ u ∈ O', ∀ a ∈ O',
      param 𝓘(ℝ, E) G u * param 𝓘(ℝ, E) G a ∈ chartDomain G O ∧
        param 𝓘(ℝ, E) G u * (param 𝓘(ℝ, E) G a)⁻¹ ∈ chartDomain G O := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨hN, hN1⟩ := chartDomain_isOpen (G := G) hO h0
  have hp : ContinuousAt (param 𝓘(ℝ, E) G) (origin 𝓘(ℝ, E) G) :=
    (contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))).continuousAt
  set o := origin 𝓘(ℝ, E) G
  have hf : ContinuousAt (fun z : E × E => param 𝓘(ℝ, E) G z.1) (o, o) :=
    hp.comp (f := Prod.fst) continuousAt_fst
  have hs : ContinuousAt (fun z : E × E => param 𝓘(ℝ, E) G z.2) (o, o) :=
    hp.comp (f := Prod.snd) continuousAt_snd
  have h : {z : E × E | param 𝓘(ℝ, E) G z.1 * param 𝓘(ℝ, E) G z.2 ∈ chartDomain G O ∧
      param 𝓘(ℝ, E) G z.1 * (param 𝓘(ℝ, E) G z.2)⁻¹ ∈ chartDomain G O} ∈ 𝓝 (o, o) :=
    inter_mem ((hf.mul hs).preimage_mem_nhds (hN.mem_nhds (by simpa [o] using hN1)))
      ((hf.mul hs.inv).preimage_mem_nhds (hN.mem_nhds (by simpa [o] using hN1)))
  rw [nhds_prod_eq] at h
  obtain ⟨t, ht, htp⟩ := mem_prod_self_iff.1 h
  obtain ⟨t', ht', hto, h0'⟩ := mem_nhds_iff.1 ht
  exact ⟨t' ∩ O, hto.inter hO, ⟨h0', h0⟩, inter_subset_right,
    fun u hu a ha => htp (mk_mem_prod (ht' hu.1) (ht' ha.1))⟩

variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [MeasurableSpace E] [BorelSpace E]
  (vol : Measure E) [vol.IsAddHaarMeasure]

/-- **Haar measure in a translate of the chart at the identity** is comparable to Lebesgue
measure. -/
theorem exists_haar_chart :
    ∃ U : Set E, IsOpen U ∧ origin 𝓘(ℝ, E) G ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) (1 : G)).target ∧
      ∃ a b : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ b ≠ 0 ∧ b ≠ ⊤ ∧
      ∀ (x : G) (A : Set E), A ⊆ U → MeasurableSet A →
        a * vol A ≤ μ ((fun ξ => x * param 𝓘(ℝ, E) G ξ) '' A) ∧
          μ ((fun ξ => x * param 𝓘(ℝ, E) G ξ) '' A) ≤ b * vol A := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) (origin 𝓘(ℝ, E) G) :=
    contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))
  have hfst := hsm.comp (origin 𝓘(ℝ, E) G, origin 𝓘(ℝ, E) G)
    (f := (Prod.fst : E × E → E)) contDiff_fst.contDiffAt.contMDiffAt
  have hsnd := hsm.comp (origin 𝓘(ℝ, E) G, origin 𝓘(ℝ, E) G)
    (f := (Prod.snd : E × E → E)) contDiff_snd.contDiffAt.contMDiffAt
  -- the two maps recovering one factor from the product and the other factor
  set F : E × E → E := fun z =>
    chart 𝓘(ℝ, E) G (param 𝓘(ℝ, E) G z.1 * (param 𝓘(ℝ, E) G z.2)⁻¹) with hF
  set H : E × E → E := fun z =>
    chart 𝓘(ℝ, E) G ((param 𝓘(ℝ, E) G z.2)⁻¹ * param 𝓘(ℝ, E) G z.1) with hH
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := ContDiffAt.exists_lipschitzOnWith (f := F)
    ((contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E) (hfst.mul hsnd.inv) (by simp)).of_le
      (by simp))
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := ContDiffAt.exists_lipschitzOnWith (f := H)
    ((contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E) (hsnd.inv.mul hfst) (by simp)).of_le
      (by simp))
  have hnhds := inter_mem ht₁ ht₂
  rw [nhds_prod_eq] at hnhds
  obtain ⟨t, ht, htp⟩ := mem_prod_self_iff.1 hnhds
  obtain ⟨O, hOt, hOo, hO0⟩ := mem_nhds_iff.1 (inter_mem ht (inter_mem (Metric.ball_mem_nhds
    (origin 𝓘(ℝ, E) G) one_pos) ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds
      (mem_extChartAt_target (1 : G)))))
  obtain ⟨O₁, hO₁o, hO₁0, hO₁O, hO₁⟩ := exists_isOpen_mul_mem (G := G) hOo hO0
  obtain ⟨O₂, hO₂o, hO₂0, hO₂O, hO₂⟩ := exists_isOpen_mul_mem (G := G) hO₁o hO₁0
  have hcod : O ⊆ (extChartAt 𝓘(ℝ, E) (1 : G)).target := fun u hu => (hOt hu).2.2
  have hcp : ∀ u ∈ O, chart 𝓘(ℝ, E) G (param 𝓘(ℝ, E) G u) = u :=
    fun u hu => (extChartAt _ _).right_inv (hcod hu)
  have hpc : ∀ g ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source,
      param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G g) = g :=
    fun g hg => (extChartAt _ _).left_inv hg
  obtain ⟨c₁, hc₁, hvol₁⟩ := exists_addHaar_image_le rfl vol vol K₁
  obtain ⟨c₂, hc₂, hvol₂⟩ := exists_addHaar_image_le rfl vol vol K₂
  have hlipF : ∀ w ∈ O, ∀ A ⊆ O, LipschitzOnWith K₁ (fun a => F (w, a)) A := fun w hw A hA a ha
      a' ha' => by
    have hmk : ∀ y ∈ A, (w, y) ∈ t₁ ∩ t₂ := fun y hy => htp ⟨(hOt hw).1, (hOt (hA hy)).1⟩
    simpa [Prod.edist_eq] using hL₁ (hmk a ha).1 (hmk a' ha').1
  have hlipH : ∀ w ∈ O, ∀ A ⊆ O, LipschitzOnWith K₂ (fun a => H (w, a)) A := fun w hw A hA a ha
      a' ha' => by
    have hmk : ∀ y ∈ A, (w, y) ∈ t₁ ∩ t₂ := fun y hy => htp ⟨(hOt hw).1, (hOt (hA hy)).1⟩
    simpa [Prod.edist_eq] using hL₂ (hmk a ha).2 (hmk a' ha').2
  have hv0 : vol O₁ ≠ 0 := (hO₁o.measure_pos vol ⟨_, hO₁0⟩).ne'
  have hv1 : vol O₁ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun u hu => (hOt (hO₁O hu)).2.1)
  set V₀ := chartDomain G O₂ with hV₀
  obtain ⟨hV₀o, hV₀1⟩ := chartDomain_isOpen (G := G) hO₂o hO₂0
  have hμ0 : μ V₀ ≠ 0 := (hV₀o.measure_pos μ ⟨1, hV₀1⟩).ne'
  -- translating by the elements of a chart domain and exchanging the order of integration
  set ψ : E → G := O₁.piecewise (fun u => (param 𝓘(ℝ, E) G u)⁻¹) fun _ => 1 with hψ
  have hψm : Measurable ψ :=
    (((continuousOn_extChartAt_symm (1 : G)).mono (hO₁O.trans hcod)).inv).measurable_piecewise
      continuousOn_const hO₁o.measurableSet
  refine ⟨O₂, hO₂o, hO₂0, (hO₂O.trans hO₁O).trans hcod, μ V₀ / ((c₂ + 1) * vol O₁),
    c₁ * μ univ / vol O₁ + 1, ?_, ?_, by simp, ?_, fun x A hA hAm => ?_⟩
  · exact (ENNReal.div_pos hμ0 (ENNReal.mul_ne_top (by simp [hc₂]) hv1)).ne'
  · exact ENNReal.div_ne_top (measure_ne_top μ _) (mul_ne_zero (by simp) hv0)
  · simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, hc₁, hv0, measure_ne_top]
  have hA' : A ⊆ O := (hA.trans hO₂O).trans hO₁O
  set S := param 𝓘(ℝ, E) G '' A with hS
  have hSm : MeasurableSet S := hAm.image_of_continuousOn_injOn
    ((continuousOn_extChartAt_symm (1 : G)).mono (hA'.trans hcod))
    ((extChartAt 𝓘(ℝ, E) (1 : G)).symm.injOn.mono (hA'.trans hcod))
  have hx : μ ((fun ξ => x * param 𝓘(ℝ, E) G ξ) '' A) = μ S := by
    rw [← image_image (fun g => x * g) (param 𝓘(ℝ, E) G), image_mul_left, measure_preimage_mul]
  rw [hx]
  set P : Set (E × G) := {p | p.1 ∈ O₁ ∧ ψ p.1 * p.2 ∈ S} with hP
  have hPm : MeasurableSet P :=
    (measurable_fst hO₁o.measurableSet).inter (((hψm.comp measurable_fst).mul measurable_snd) hSm)
  have hPu : (vol.prod μ) P = vol O₁ * μ S := by
    rw [Measure.prod_apply hPm, mul_comm, ← lintegral_indicator_const hO₁o.measurableSet]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ O₁
    · have : Prod.mk u ⁻¹' P = (fun g => ψ u * g) ⁻¹' S := by ext; simp [hP, hu]
      rw [indicator_of_mem hu, this, measure_preimage_mul]
    · simp [hP, hu]
  have hPg : (vol.prod μ) P = ∫⁻ g, vol ((fun u => (u, g)) ⁻¹' P) ∂μ :=
    Measure.prod_apply_symm hPm
  constructor
  · -- lower bound
    have hg : ∀ g ∈ V₀, vol A ≤ (c₂ + 1) * vol ((fun u => (u, g)) ⁻¹' P) := by
      intro g hg
      have hw : chart 𝓘(ℝ, E) G g ∈ O := hO₁O (hO₂O hg.2)
      have key : ∀ a ∈ A, F (chart 𝓘(ℝ, E) G g, a) ∈ (fun u => (u, g)) ⁻¹' P ∧
          H (chart 𝓘(ℝ, E) G g, F (chart 𝓘(ℝ, E) G g, a)) = a := by
        intro a ha
        obtain ⟨h1, h2⟩ := (hO₂ _ hg.2 a (hA ha)).2
        have hu : param 𝓘(ℝ, E) G (F (chart 𝓘(ℝ, E) G g, a)) = g * (param 𝓘(ℝ, E) G a)⁻¹ := by
          rw [hF]
          simp only
          rw [hpc _ h1, hpc g hg.1]
        refine ⟨⟨h2, a, ha, ?_⟩, ?_⟩
        · simp only [hψ, piecewise_eq_of_mem _ _ _ (show F (chart 𝓘(ℝ, E) G g, a) ∈ O₁ from h2)]
          rw [hu]
          simp
        · simp only [hH]
          rw [hu, hpc g hg.1]
          simpa using hcp a (hA' ha)
      calc vol A ≤ vol ((fun u => H (chart 𝓘(ℝ, E) G g, u)) ''
          ((fun a => F (chart 𝓘(ℝ, E) G g, a)) '' A)) :=
            measure_mono fun a ha => ⟨_, mem_image_of_mem _ ha, (key a ha).2⟩
        _ ≤ c₂ * vol ((fun a => F (chart 𝓘(ℝ, E) G g, a)) '' A) := hvol₂ _ _ (hlipH _ hw _ (by
            rintro _ ⟨a, ha, rfl⟩
            exact hO₁O (hO₂ _ hg.2 a (hA ha)).2.2))
        _ ≤ _ := mul_le_mul' le_self_add
            (measure_mono (by rintro _ ⟨a, ha, rfl⟩; exact (key a ha).1))
    have h1 : vol A * μ V₀ ≤ (c₂ + 1) * (vol O₁ * μ S) := by
      rw [← hPu, hPg, ← lintegral_const_mul' _ _ (by simp [hc₂]), ← setLIntegral_const]
      exact (setLIntegral_mono' hV₀o.measurableSet hg).trans (setLIntegral_le_lintegral _ _)
    rw [ENNReal.mul_comm_div, mul_div, mul_comm (μ V₀)]
    exact ENNReal.div_le_of_le_mul' (by rwa [mul_assoc])
  · -- upper bound
    have hg : ∀ g, vol ((fun u => (u, g)) ⁻¹' P) ≤ c₁ * vol A := by
      intro g
      by_cases hne : ((fun u => (u, g)) ⁻¹' P).Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.1 hne]
      obtain ⟨u₀, hu₀, a₀, ha₀, hga₀⟩ := hne
      have hg0 : g = param 𝓘(ℝ, E) G u₀ * param 𝓘(ℝ, E) G a₀ := by
        rw [hga₀, hψ, piecewise_eq_of_mem _ _ _ hu₀]
        simp
      obtain ⟨h1, h2⟩ := (hO₁ u₀ hu₀ a₀ (hO₂O (hA ha₀))).1
      refine le_trans (measure_mono ?_) (hvol₁ _ _ (hlipF (chart 𝓘(ℝ, E) G g) (hg0 ▸ h2) A hA'))
      rintro u ⟨hu, a, ha, hga⟩
      refine ⟨a, ha, ?_⟩
      simp only [hF]
      rw [hpc g (hg0 ▸ h1), hga, hψ, piecewise_eq_of_mem _ _ _ hu]
      simpa using hcp u (hO₁O hu)
    have h1 : vol O₁ * μ S ≤ c₁ * μ univ * vol A := by
      rw [← hPu, hPg, mul_right_comm]
      exact (lintegral_mono hg).trans_eq (lintegral_const _)
    calc μ S ≤ c₁ * μ univ * vol A / vol O₁ :=
          (ENNReal.le_div_iff_mul_le (.inl hv0) (.inl hv1)).2 (by rwa [mul_comm])
      _ = c₁ * μ univ / vol O₁ * vol A := by rw [ENNReal.mul_div_right_comm]
      _ ≤ _ := mul_le_mul' le_self_add le_rfl

/-- A product of larger measures is larger. -/
theorem pi_mono_measure {ι α : Type*} [Fintype ι] [MeasurableSpace α] {ν ν' : ι → Measure α}
    (h : ∀ i, ν i ≤ ν' i) : Measure.pi ν ≤ Measure.pi ν' := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.pi_def, Measure.pi_def, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  exact OuterMeasure.le_boundedBy.2
    (fun t => (OuterMeasure.boundedBy_le t).trans (Finset.prod_le_prod' fun i _ => h i _)) s

/-- **Powers of Haar measure in translates of the chart at the identity** are comparable to the
powers of Lebesgue measure. -/
theorem exists_haar_pi_chart :
    ∃ U : Set E, IsOpen U ∧ origin 𝓘(ℝ, E) G ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) (1 : G)).target ∧
      ∃ a b : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ b ≠ 0 ∧ b ≠ ⊤ ∧
      ∀ (ι : Type) [Fintype ι] (x : ι → G) (A : Set (ι → E)),
        A ⊆ univ.pi (fun _ => U) → MeasurableSet A →
        a ^ Fintype.card ι * Measure.pi (fun _ : ι => vol) A ≤
            Measure.pi (fun _ : ι => μ) ((fun ξ i => x i * param 𝓘(ℝ, E) G (ξ i)) '' A) ∧
          Measure.pi (fun _ : ι => μ) ((fun ξ i => x i * param 𝓘(ℝ, E) G (ξ i)) '' A) ≤
            b ^ Fintype.card ι * Measure.pi (fun _ : ι => vol) A := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨U, hUo, hU0, hUt, a, b, ha, ha', hb, hb', hab⟩ := exists_haar_chart μ vol
  lift a to ℝ≥0 using ha'
  lift b to ℝ≥0 using hb'
  refine ⟨U, hUo, hU0, hUt, a, b, ha, ENNReal.coe_ne_top, hb, ENNReal.coe_ne_top,
    fun ι _ x A hA hAm => ?_⟩
  set T : ι → Set G := fun i => (fun g => (x i)⁻¹ * g) ⁻¹' (chartDomain G U) with hT
  have hTo : ∀ i, IsOpen (T i) := fun i =>
    (chartDomain_isOpen (G := G) hUo hU0).1.preimage (continuous_const_mul _)
  set h : ι → G → E := fun i =>
    (T i).piecewise (fun g => chart 𝓘(ℝ, E) G ((x i)⁻¹ * g)) fun _ => origin 𝓘(ℝ, E) G with hh
  have hhm : ∀ i, Measurable (h i) := fun i =>
    ((continuousOn_extChartAt (1 : G)).comp (continuous_const_mul (x i)⁻¹).continuousOn
      fun g hg => hg.1).measurable_piecewise continuousOn_const (hTo i).measurableSet
  set κ : ι → Measure E := fun i => (μ.restrict (T i)).map (h i) with hκ
  have hsets : ∀ i (s : Set E),
      h i ⁻¹' s ∩ T i = (fun ξ => x i * param 𝓘(ℝ, E) G ξ) '' (s ∩ U) := by
    intro i s
    refine Subset.antisymm (fun g ⟨hg, hgT⟩ => ?_) ?_
    · rw [mem_preimage, hh] at hg
      simp only [piecewise_eq_of_mem _ _ _ hgT] at hg
      refine ⟨_, ⟨hg, hgT.2⟩, ?_⟩
      show x i * param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G ((x i)⁻¹ * g)) = g
      rw [show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G ((x i)⁻¹ * g)) =
          (x i)⁻¹ * g from (extChartAt _ _).left_inv hgT.1]
      simp
    · rintro _ ⟨ξ, ⟨hξ, hξU⟩, rfl⟩
      have h1 : chart 𝓘(ℝ, E) G ((x i)⁻¹ * (x i * param 𝓘(ℝ, E) G ξ)) = ξ := by
        rw [inv_mul_cancel_left]
        exact (extChartAt _ _).right_inv (hUt hξU)
      have hgT : x i * param 𝓘(ℝ, E) G ξ ∈ T i := by
        refine ⟨?_, (h1.symm ▸ hξU : chart 𝓘(ℝ, E) G ((x i)⁻¹ * (x i * param 𝓘(ℝ, E) G ξ)) ∈ U)⟩
        show (x i)⁻¹ * (x i * param 𝓘(ℝ, E) G ξ) ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source
        rw [inv_mul_cancel_left]
        exact (extChartAt _ _).map_target (hUt hξU)
      refine ⟨?_, hgT⟩
      rw [mem_preimage, hh]
      simp only [piecewise_eq_of_mem _ _ _ hgT]
      rwa [h1]
  have hκv : ∀ i, a • vol.restrict U ≤ κ i ∧ κ i ≤ b • vol.restrict U := by
    refine fun i => ⟨Measure.le_iff.2 fun s hs => ?_, Measure.le_iff.2 fun s hs => ?_⟩ <;>
    · rw [hκ, Measure.map_apply (hhm i) hs, Measure.restrict_apply (hhm i hs), hsets,
        Measure.smul_apply, Measure.restrict_apply hs, ENNReal.smul_def, smul_eq_mul]
      first
        | exact (hab (x i) _ inter_subset_right (hs.inter hUo.measurableSet)).1
        | exact (hab (x i) _ inter_subset_right (hs.inter hUo.measurableSet)).2
  have hscale : ∀ c : ℝ≥0, Measure.pi (fun _ : ι => c • vol.restrict U) A =
      (c : ℝ≥0∞) ^ Fintype.card ι * Measure.pi (fun _ : ι => vol) A := by
    intro c
    have h1 : Measure.pi (fun _ : ι => c • vol.restrict U) =
        c ^ Fintype.card ι • Measure.pi (fun _ : ι => vol.restrict U) :=
      Measure.pi_eq fun s _ => by
        simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]
    rw [h1, ← Measure.restrict_pi_pi, Measure.smul_apply, Measure.restrict_apply hAm,
      inter_eq_left.2 hA, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow]
  have himage : Measure.pi κ A =
      Measure.pi (fun _ : ι => μ) ((fun ξ i => x i * param 𝓘(ℝ, E) G (ξ i)) '' A) := by
    have hm : Measurable fun (z : ι → G) i => h i (z i) :=
      measurable_pi_lambda _ fun i => (hhm i).comp (measurable_pi_apply i)
    rw [hκ, ← Measure.pi_map_pi (fun i => (hhm i).aemeasurable), ← Measure.restrict_pi_pi,
      Measure.map_apply hm hAm, Measure.restrict_apply (hm hAm)]
    congr 1
    refine Subset.antisymm (fun g ⟨hg, hgT⟩ => ⟨fun i => h i (g i), hg, funext fun i => ?_⟩) ?_
    · obtain ⟨ξ, hξ, hξg⟩ : g i ∈ (fun ξ => x i * param 𝓘(ℝ, E) G ξ) '' ({h i (g i)} ∩ U) := by
        rw [← hsets]
        exact ⟨rfl, hgT i (mem_univ i)⟩
      have he : ξ = h i (g i) := hξ.1
      subst he
      exact hξg
    · rintro _ ⟨ξ, hξ, rfl⟩
      have h1 : ∀ i, h i (x i * param 𝓘(ℝ, E) G (ξ i)) = ξ i ∧
          x i * param 𝓘(ℝ, E) G (ξ i) ∈ T i := fun i => by
        have h2 : x i * param 𝓘(ℝ, E) G (ξ i) ∈ h i ⁻¹' {ξ i} ∩ T i := by
          rw [hsets]
          exact ⟨ξ i, ⟨rfl, hA hξ i (mem_univ i)⟩, rfl⟩
        exact h2
      exact ⟨by simpa [funext fun i => (h1 i).1] using hξ, fun i _ => (h1 i).2⟩
  rw [← himage, ← hscale a, ← hscale b]
  exact ⟨pi_mono_measure (fun i => (hκv i).1) A, pi_mono_measure (fun i => (hκv i).2) A⟩

end Goldman
