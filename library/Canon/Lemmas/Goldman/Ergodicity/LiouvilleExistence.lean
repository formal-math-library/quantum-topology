/-
Existence and uniqueness of the Liouville measure of the Goldman pairing.
-/
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim
import Canon.Lemmas.Goldman.Ergodicity.SlicePieces

/-!
# The Liouville measure

On an open set of representations with minimal infinitesimal centralisers the integrals of the
density of the pairing over Borel pieces of slices define the Liouville measure; by the transfer
between families and slices it has the prescribed values on every family, and these values
determine it.

## Main results

* `Goldman.IsLiouvilleMeasure.measure_eq_tsum`: its values on pieces of slices.
* `Goldman.exists_unique_isLiouvilleMeasure`: existence and uniqueness.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type u}
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- The intersection of a measurable part of a slice with the preimage of a measurable set of
classes is measurable. -/
theorem IsSliceChart.measurableSet_inter_preimage {d : ℕ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → (π →* G)}
    (hS : IsSliceChart E D σ) (hAD : A ⊆ D) (hA : MeasurableSet A) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ S : Set (HomConj π G), MeasurableSet S →
      MeasurableSet (A ∩ (fun q => HomConj.mk (σ q)) ⁻¹' S) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  intro S hSm
  have hc := (hS.continuousOn.2.mono hAD).domRestrict.measurable hSm
  convert hA.subtype_image hc using 1
  ext q
  simp [domRestrict_apply, and_comm]

variable {D A : ℕ → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))}
  {σ : ℕ → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)}
  (hS : ∀ n, IsSliceChart E (D n) (σ n) ∧ ∀ q ∈ D n, σ n q ∈ U)
  (hAD : ∀ n, A n ⊆ D n) (hAm : ∀ n, MeasurableSet (A n))
  (hAi : ∀ n, InjOn (fun q => HomConj.mk (σ n q)) (A n))
  (hdisj : Pairwise (Disjoint on fun n => (fun q => HomConj.mk (σ n q)) '' A n))
  (hcov : ⋃ n, (fun q => HomConj.mk (σ n q)) '' A n = HomConj.mk '' U)

include e hB hsym hnd hUW hS hAD hAm hAi hdisj hcov in
/-- **The values of a Liouville measure on pieces of slices.** -/
theorem IsLiouvilleMeasure.measure_eq_tsum
    {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ S : Set (HomConj π G), MeasurableSet S → ν S =
      ∑' n, ∫⁻ q in A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S,
        ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ n) q) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have := t2Space_homConj E (G := G) e
  intro S hSm
  have hm := fun n => (hS n).1.measurableSet_inter_preimage (hAD n) (hAm n) S hSm
  have himgm : ∀ n, MeasurableSet ((fun q => HomConj.mk (σ n q)) ''
      (A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S)) := fun n =>
    (hm n).image_of_continuousOn_injOn
      ((hS n).1.continuousOn.2.mono (inter_subset_left.trans (hAD n)))
      ((hAi n).mono inter_subset_left)
  have hval : ∀ n, ν ((fun q => HomConj.mk (σ n q)) ''
      (A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S)) =
      ∫⁻ q in A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S,
        ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ n) q) := fun n =>
    hν.2.2.1 _ (D n) (σ n) (hS n).1.isOpen
      (fun γ q hq => ((hS n).1.contMDiffAt q hq γ).contMDiffWithinAt)
      (fun q hq => ⟨(hS n).2 q hq,
        finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW ((hS n).2 q hq))⟩)
      _ (inter_subset_left.trans (hAD n)) (hm n) ((hAi n).mono inter_subset_left)
  rw [← measure_inter_add_sdiff (s := S) (μ := ν)
      (show MeasurableSet (⋃ n, (fun q => HomConj.mk (σ n q)) '' A n) from
        MeasurableSet.iUnion fun n => (hAm n).image_of_continuousOn_injOn
          ((hS n).1.continuousOn.2.mono (hAD n)) (hAi n)),
    measure_mono_null (show S \ _ ⊆ (HomConj.mk '' U)ᶜ from hcov ▸ fun _ hz => hz.2) hν.2.1,
    add_zero, inter_iUnion]
  rw [measure_iUnion (fun a b hab => (hdisj hab).mono inter_subset_right inter_subset_right)
    fun n => by rw [inter_comm, ← image_inter_preimage]; exact himgm n]
  exact tsum_congr fun n => by rw [inter_comm, ← image_inter_preimage]; exact hval n

include e hBc hB hsym hnd hcyc hUW in
/-- **The Liouville measure exists and is unique** on every open set of representations with
minimal infinitesimal centralisers along which the pairing is symplectic, extended by zero. -/
theorem exists_unique_isLiouvilleMeasure (hUo : IsOpen[homTopology π G] U)
    (hsymp : ∀ φ ∈ U, IsSymplecticPairingAt 𝓘(ℝ, E) B c φ) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∃ ν : Measure (HomConj π G), IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν ∧
      ∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν' → ν' = ν := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have := secondCountableTopology_of_compact E G
  have := t2Space_homConj E (G := G) e
  have := secondCountableTopology_homConj E (G := G) e
  obtain ⟨D, A, σ, hS, hA, hdisj, hcov⟩ :=
    exists_slicePieces hBc hB hsym hcyc e hnd hUW hUo
  have hAD := fun n => (hA n).1
  have hAm := fun n => (hA n).2.1
  have hAi := fun n => (hA n).2.2.1
  let dens : ℕ → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → ℝ≥0∞ := fun n q =>
    ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ n) q)
  let m : ℕ → Measure (HomConj π G) := fun n =>
    Measure.map (fun q => HomConj.mk (σ n q)) ((volume.withDensity (dens n)).restrict (A n))
  have hm : ∀ n, ∀ S, MeasurableSet S →
      m n S = ∫⁻ q in A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S, dens n q := fun n S hSm => by
    rw [Measure.map_apply_of_aemeasurable
        (((hS n).1.continuousOn.2.mono (hAD n)).aemeasurable (hAm n)) hSm,
      Measure.restrict_apply' (hAm n), inter_comm,
      withDensity_apply _ ((hS n).1.measurableSet_inter_preimage (hAD n) (hAm n) S hSm)]
  have hUm : MeasurableSet (HomConj.mk '' U) := hcov ▸ MeasurableSet.iUnion fun n => (hA n).2.2.2
  have hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U (Measure.sum m) := by
    refine ⟨hsymp, ?_, fun n V ρ hV hρ hρU T hTV hTm hTi => ?_,
      ⟨fun _ => orbitSpaceDim ℝ E G g, D, A, σ, fun k => ⟨(hS k).1.isOpen,
        fun γ q hq => ((hS k).1.contMDiffAt q hq γ).contMDiffWithinAt,
        fun q hq => ⟨(hS k).2 q hq,
          finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW ((hS k).2 q hq))⟩,
        hAD k, hAm k, hAi k, (hA k).2.2.2⟩, hcov.ge⟩⟩
    · rw [Measure.sum_apply _ hUm.compl, ENNReal.tsum_eq_zero]
      intro n
      rw [hm n _ hUm.compl, show A n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' (HomConj.mk '' U)ᶜ = ∅
        from eq_empty_of_forall_notMem fun q hq =>
          hq.2 ⟨_, (hS n).2 q (hAD n hq.1), rfl⟩, Measure.restrict_empty, lintegral_zero_measure]
    · rcases T.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
      · simp
      obtain ⟨hy₀U, hn⟩ := hρU y₀ (hTV hy₀)
      rw [finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hUW hy₀U)] at hn
      subst hn
      have hρ' : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))
          𝓘(ℝ, E) ∞ (fun w => ρ w γ) y := fun y hy γ => (hρ γ).contMDiffAt (hV.mem_nhds hy)
      have hρc : ContinuousOn (fun y => HomConj.mk (ρ y)) T := by
        refine continuous_coinduced_rng.comp_continuousOn fun y hy => ?_
        refine ContinuousAt.continuousWithinAt ?_
        rw [(Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuousAt_iff]
        exact continuousAt_pi.2 fun γ => (hρ' y (hTV hy) γ).continuousAt
      set E' : ℕ → Set (HomConj π G) := fun n => (fun q => HomConj.mk (σ n q)) '' A n
      have hpre : ∀ n, MeasurableSet (T ∩ (fun y => HomConj.mk (ρ y)) ⁻¹' E' n) := fun n => by
        convert hTm.subtype_image (hρc.domRestrict.measurable (hA n).2.2.2) using 1
        ext q
        simp [E', domRestrict_apply, and_comm]
      have hsplit : T = ⋃ n, T ∩ (fun y => HomConj.mk (ρ y)) ⁻¹' E' n := by
        rw [← inter_iUnion, ← preimage_iUnion, hcov, inter_eq_left.2]
        exact fun y hy => ⟨_, (hρU y (hTV hy)).1, rfl⟩
      rw [Measure.sum_apply _ (hTm.image_of_continuousOn_injOn hρc hTi)]
      conv_rhs => rw [hsplit, lintegral_iUnion hpre fun a b hab =>
        ((hdisj hab).preimage _).mono inter_subset_right inter_subset_right]
      refine tsum_congr fun n => ?_
      rw [hm n _ (hTm.image_of_continuousOn_injOn hρc hTi)]
      refine ((hS n).1.setLIntegral_eq hBc hB hsym hcyc hV hρ' (inter_subset_left.trans hTV)
        (hpre n) (hTi.mono inter_subset_left) (inter_subset_left.trans (hAD n))
        ((hS n).1.measurableSet_inter_preimage (hAD n) (hAm n) _
          (hTm.image_of_continuousOn_injOn hρc hTi)) ((hAi n).mono inter_subset_left) ?_).symm
      rw [image_inter_preimage, image_inter_preimage, inter_comm]
  refine ⟨Measure.sum m, hν, fun ν' hν' => Measure.ext fun S hSm => ?_⟩
  rw [hν'.measure_eq_tsum e hB hsym hnd hUW hS hAD hAm hAi hdisj hcov S hSm,
    hν.measure_eq_tsum e hB hsym hnd hUW hS hAD hAm hAi hdisj hcov S hSm]

end Goldman
