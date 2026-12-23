/-
A set of representations is null when almost all conjugates of almost all representations miss it.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SubmersionNull
import Canon.Lemmas.Goldman.Ergodicity.HaarChart
import Canon.Lemmas.Goldman.Symplectic.Parametrization

/-!
# Null sets and conjugation

Conjugation by elements near the identity moves a local parametrisation of the representations by
a submersion.  By Fubini's theorem a measurable set of representations is null in the
parametrisation as soon as, for almost every representation in it, almost every conjugate lies
outside the set.

## Main results

* `FurtherTheorems.PickrellXia.measure_preimage_eq_zero_of_ae_conj`
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus TopologicalSpace Goldman
open Goldman.CompactErgodicity
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

/-- Where a map is continuous, the preimages of measurable sets are measurable. -/
theorem measurableSet_inter_preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    {U : Set X} (hU : MeasurableSet U) (hf : ContinuousOn f U) {t : Set Y} (ht : MeasurableSet t) :
    MeasurableSet (U ∩ f ⁻¹' t) := by
  have h := hU.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hf).measurable ht)
  rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h

/-- A family of representations is continuous when its values are. -/
theorem continuousAt_hom {X π G : Type*} [TopologicalSpace X] [Group π] [Group G]
    [TopologicalSpace G] {f : X → (π →* G)} {z : X} (h : ∀ γ, ContinuousAt (fun y => f y γ) z) :
    @ContinuousAt _ _ _ (homTopology π G) f z := by
  let _ := homTopology π G
  have hi : Topology.IsInducing fun φ : π →* G => (φ : π → G) := ⟨rfl⟩
  exact hi.continuousAt_iff.2 (continuousAt_pi.2 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) {n : ℕ}
  {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (π →* G)}
  (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ)

include e hψ in
/-- **Null sets by conjugation.**  A measurable set of representations is null in a local
parametrisation if for almost every representation in it almost all conjugates lie outside the
set. -/
theorem measure_preimage_eq_zero_of_ae_conj {N : Set (π →* G)}
    (hN : MeasurableSet[@borel _ (homTopology π G)] N)
    (h : ∀ᵐ y, y ∈ V → ∀ᵐ k ∂μ, conjHom k (extendParam ψ y) ∉ N) :
    volume ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ extendParam ψ ⁻¹' N) = 0 := by
  let _ := homTopology π G
  let _ : MeasurableSpace (π →* G) := borel _
  have : BorelSpace (π →* G) := ⟨rfl⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize E
  let vol : Measure E := Measure.addHaar
  have hsm := fun γ (y : V) => hψ.contMDiffAt_extendParam γ y
  have hZ : MeasurableSet ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ extendParam ψ ⁻¹' N) :=
    measurableSet_inter_preimage V.isOpen.measurableSet (fun y hy =>
      (continuousAt_hom fun γ => (hsm γ ⟨y, hy⟩).continuousAt).continuousWithinAt) hN
  -- the parametrisation moved by conjugations
  let ρ : EuclideanSpace ℝ (Fin n) × E → (π →* G) := fun z =>
    conjHom (param 𝓘(ℝ, E) G z.2) (extendParam ψ z.1)
  have hρ : ∀ z : EuclideanSpace ℝ (Fin n) × E, z.1 ∈ V →
      z.2 ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target → ∀ γ,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × E) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) z := by
    intro z h1 h2 γ
    have hp := (contMDiffAt_param 𝓘(ℝ, E) h2).comp z (f := Prod.snd)
      contDiff_snd.contDiffAt.contMDiffAt
    exact (hp.mul ((hsm γ ⟨z.1, h1⟩).comp z (f := Prod.fst)
      contDiff_fst.contDiffAt.contMDiffAt)).mul hp.inv
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  set o := origin 𝓘(ℝ, E) G with ho
  have hot : o ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target := mem_extChartAt_target (1 : G)
  obtain ⟨τ, hτ, hτ0, hev⟩ := hψ.exists_contDiffAt_factor e (hρ (x₀, o) hx₀.1 hot) ⟨x₀, hx₀.1⟩
    (by simp [ρ, ho, extendParam_coe ψ ⟨x₀, hx₀.1⟩])
  have hinj : ∀ y ∈ V, ∀ z ∈ V, extendParam ψ y = extendParam ψ z → y = z := fun y hy z hz h => by
    rw [extendParam_coe ψ ⟨y, hy⟩, extendParam_coe ψ ⟨z, hz⟩] at h
    exact congrArg Subtype.val (hψ.isEmbedding.injective h)
  -- without conjugation the parameters stay, so the movement is a submersion
  have hleft : (fun y => τ (y, o)) =ᶠ[𝓝 x₀] id := by
    have hc : Tendsto (fun y => (y, o)) (𝓝 x₀) (𝓝 (x₀, o)) :=
      (Continuous.prodMk_left o).tendsto x₀
    filter_upwards [hc.eventually hev, V.isOpen.mem_nhds hx₀.1] with y hy hyV
    exact hinj _ hy.1 _ hyV (hy.2.trans (by simp [ρ, ho]))
  have hsurj : Surjective (fderiv ℝ τ (x₀, o)) := fun v => by
    have hd := ((hτ.differentiableAt (by simp)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_left x₀ o)).unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq hleft)
    exact ⟨_, DFunLike.congr_fun hd v⟩
  obtain ⟨T, hTo, hT0, hT⟩ := exists_nhds_null_iff_of_surjective_fderiv (volume.prod vol) volume
    (hτ.of_le (by simp)) hsurj
  obtain ⟨U, hUo, hU0, hUt, a, b, ha, -, -, -, hab⟩ := exists_haar_chart μ vol
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 hev
  -- the pairs whose conjugate lies in the set form a null set
  have hP : MeasurableSet (((V : Set (EuclideanSpace ℝ (Fin n))) ×ˢ U) ∩ ρ ⁻¹' N) :=
    measurableSet_inter_preimage (V.isOpen.prod hUo).measurableSet (fun z hz =>
      (continuousAt_hom fun γ => (hρ z hz.1 (hUt hz.2) γ).continuousAt).continuousWithinAt) hN
  have hP0 : (volume.prod vol) (((V : Set (EuclideanSpace ℝ (Fin n))) ×ˢ U) ∩ ρ ⁻¹' N) = 0 := by
    refine (Measure.measure_prod_null hP).2 ?_
    filter_upwards [h] with y hy
    by_cases hyV : y ∈ V
    · have h1 := (hab 1 _ (fun w hw => (hw.1.2 : w ∈ U)) (measurable_prodMk_left (x := y) hP)).1
      have h2 : μ ((fun ξ => 1 * param 𝓘(ℝ, E) G ξ) ''
          (Prod.mk y ⁻¹' (((V : Set (EuclideanSpace ℝ (Fin n))) ×ˢ U) ∩ ρ ⁻¹' N))) = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 (hy hyV))
        rintro _ ⟨w, hw, rfl⟩ hk
        exact hk (by simpa [ρ] using hw.2)
      rw [h2, nonpos_iff_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_left ha
    · refine measure_mono_null (fun w hw => hyV hw.1.1) measure_empty
  obtain ⟨hopen, himg⟩ := hT (T ∩ (W ∩ (V : Set _) ×ˢ U)) inter_subset_left
    (hTo.inter (hWo.inter (V.isOpen.prod hUo)))
  refine ⟨_, inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨(x₀, o), ⟨hT0, hW0, hx₀.1, hU0⟩, hτ0⟩), ?_⟩
  rw [inter_comm]
  refine (himg _).2 hZ (measure_mono_null ?_ hP0)
  rintro z ⟨⟨-, hzW, hz⟩, -, hzN⟩
  exact ⟨hz, by rw [mem_preimage, ← (hW z hzW).2]; exact hzN⟩

end FurtherTheorems.PickrellXia
