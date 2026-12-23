/-
From bounds on free compact pieces to a bound on the mass.
-/
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim
import Canon.Lemmas.Goldman.Ergodicity.FixedNullDensity
import Canon.Lemmas.Goldman.Ergodicity.SlicePieces
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The mass from free compact pieces

Where the density of the pairing is not zero almost every point has the centre as stabiliser, and
integrals over measurable sets are suprema of integrals over compact subsets.  So a uniform bound
on finitely many free compact pieces bounds the integral over countably many measurable ones.

## Main results

* `Goldman.tsum_setLIntegral_le_of_isCompact`: the bound from compact pieces.
* `Goldman.continuousOn_pairingDensity`: the density is continuous.
* `Goldman.tsum_setLIntegral_pairingDensity_le`: the bound from free compact pieces.
* `Goldman.IsLiouvilleMeasure.measure_univ_le`: the total mass.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus groupCohomology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology ENNReal Matrix

noncomputable section

universe u

namespace Goldman

/-- A measurable set is, up to a null set, an increasing union of compact subsets. -/
private theorem exists_monotone_isCompact_measure_diff_eq_zero {α : Type*} [TopologicalSpace α]
    [R1Space α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [SigmaFinite μ]
    [μ.InnerRegularCompactLTTop] {A : Set α} (hA : MeasurableSet A) :
    ∃ K : ℕ → Set α, Monotone K ∧ (∀ n, IsCompact (K n) ∧ K n ⊆ A) ∧ μ (A \ ⋃ n, K n) = 0 := by
  have h : ∀ n : ℕ, ∃ K ⊆ A ∩ spanningSets μ n, IsCompact K ∧
      μ ((A ∩ spanningSets μ n) \ K) < (n : ℝ≥0∞)⁻¹ := fun n => by
    obtain ⟨K, hK, hKc, -, hlt⟩ := (hA.inter (measurableSet_spanningSets μ n)
      ).exists_isCompact_isClosed_sdiff_lt
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right))
        (ε := (n : ℝ≥0∞)⁻¹) (by simp)
    exact ⟨K, hK, hKc, hlt⟩
  choose K hK hKc hlt using h
  refine ⟨accumulate K, monotone_accumulate, fun n =>
    ⟨(finite_le_nat n).isCompact_biUnion fun i _ => hKc i,
      iUnion₂_subset fun i _ => (hK i).trans inter_subset_left⟩, ?_⟩
  rw [iUnion_accumulate]
  have hsub : A \ ⋃ n, K n ⊆ ⋃ m, (A ∩ spanningSets μ m) \ ⋃ n, K n := fun x hx =>
    mem_iUnion.2 ⟨_, ⟨hx.1, mem_spanningSetsIndex μ x⟩, hx.2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
  have ht : Tendsto (fun n : ℕ => ((max m n : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun n => le_max_right m n) tendsto_id)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => ?_) bot_le
  refine (measure_mono fun x hx => ?_).trans (hlt (max m n)).le
  exact ⟨⟨hx.1.1, monotone_spanningSets μ (le_max_left m n) hx.1.2⟩,
    fun h => hx.2 (mem_iUnion.2 ⟨_, h⟩)⟩

/-- **A bound on finitely many compact pieces bounds the sum of the integrals** over countably
many measurable sets. -/
theorem tsum_setLIntegral_le_of_isCompact {ι α : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [SigmaFinite μ]
    [μ.InnerRegularCompactLTTop] {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (f : ι → α → ℝ≥0∞) {C : ℝ≥0∞}
    (h : ∀ (t : Finset ι) (K : ι → Set α), (∀ i, IsCompact (K i) ∧ K i ⊆ A i) →
      ∑ i ∈ t, ∫⁻ x in K i, f i x ∂μ ≤ C) :
    ∑' i, ∫⁻ x in A i, f i x ∂μ ≤ C := by
  choose K hKm hKc hK0 using fun i =>
    exists_monotone_isCompact_measure_diff_eq_zero (μ := μ) (hA i)
  have he : ∀ i, ∫⁻ x in A i, f i x ∂μ = ⨆ n, ∫⁻ x in K i n, f i x ∂μ := fun i => by
    rw [← setLIntegral_iUnion_of_directed (f i) (hKm i).directed_le]
    refine setLIntegral_congr (ae_eq_set.2 ⟨hK0 i, ?_⟩)
    rw [sdiff_eq_empty.2 (iUnion_subset fun n => (hKc i n).2), measure_empty]
  simp only [ENNReal.tsum_eq_iSup_sum, he]
  refine iSup_le fun t => ?_
  rw [ENNReal.finsetSum_iSup_of_monotone fun i _ _ hn => lintegral_mono_set (hKm i hn)]
  exact iSup_le fun n => h t (fun i => K i n) fun i => hKc i n

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ} {n : ℕ}
  {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)}

omit [FiniteDimensional ℝ E] in
include hBc in
/-- **The density is continuous** where the family is smooth. -/
theorem continuousOn_pairingDensity {V : Set (EuclideanSpace ℝ (Fin n))}
    (hρ : ∀ y ∈ V, ∀ γ,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y) :
    ContinuousOn (pairingDensity 𝓘(ℝ, E) B c ρ) V := by
  refine ContinuousOn.congr ?_ fun y hy => pairingDensity_eq_sqrt_cupSum B Bc hBc c (hρ y hy)
  intro y hy
  have hd : ∀ (γ : π) (v : EuclideanSpace ℝ (Fin n)),
      ContinuousAt (fun q => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) q v) y := fun γ v =>
    (contDiffAt_rightLogDeriv 𝓘(ℝ, E) (hρ y hy γ)).continuousAt.clm_apply continuousAt_const
  have hm : ∀ i j : Fin n, ContinuousAt (fun q => cupSum Bc (ρ q) c
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) q (EuclideanSpace.single i 1))
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) q (EuclideanSpace.single j 1))) y := by
    intro i j
    simp only [cupSum]
    exact tendsto_finsetSum _ fun ab _ => continuousAt_const.mul
      ((continuousAt_const.clm_apply (hd ab.1 _)).clm_apply
        ((contDiffAt_chartAd 𝓘(ℝ, E) (hρ y hy ab.1)).continuousAt.clm_apply (hd ab.2 _)))
  exact (Real.continuous_sqrt.continuousAt.comp (continuous_abs.continuousAt.comp
    ((continuous_id.matrix_det).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hm i j)))).continuousWithinAt

variable {g : ℕ} (e : π ≃* SurfaceGroup g)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)

variable [CompactSpace G] [T2Space G] [ConnectedSpace G]

include hBc e hB hcyc in
/-- **The mass from free compact pieces.** For countably many measurable pieces of families with
minimal infinitesimal centralisers, a bound for the finitely many compact parts with non-zero
density and stabiliser the centre bounds the sum of the integrals of the density. -/
theorem tsum_setLIntegral_pairingDensity_le (hg : 2 ≤ g) (hpos : ∀ a, a ≠ 0 → 0 < Bc a a)
    {ι : Type*} {D A : ι → Set (EuclideanSpace ℝ (Fin n))}
    {σ : ι → EuclideanSpace ℝ (Fin n) → (π →* G)} (hD : ∀ i, IsOpen (D i))
    (hσ : ∀ i, ∀ y ∈ D i, ∀ γ,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => σ i w γ) y)
    (hW : ∀ i, ∀ y ∈ D i, σ i y ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (hn : ∀ i, ∀ y ∈ D i, Module.finrank ℝ
      (H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp (σ i y)))) = n)
    (hAD : ∀ i, A i ⊆ D i) (hA : ∀ i, MeasurableSet (A i)) {C : ℝ≥0∞}
    (hbound : ∀ (t : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsCompact (K i) ∧ K i ⊆ A i ∧ ∀ y ∈ K i,
        pairingDensity 𝓘(ℝ, E) B c (σ i) y ≠ 0 ∧
          ∀ k, conjHom k (σ i y) = σ i y → k ∈ Subgroup.center G) →
      ∑ i ∈ t, ∫⁻ y in K i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) ≤ C) :
    ∑' i, ∫⁻ y in A i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) ≤ C := by
  let O : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    D i ∩ pairingDensity 𝓘(ℝ, E) B c (σ i) ⁻¹' {0}ᶜ
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (continuousOn_pairingDensity hBc (hσ i)).isOpen_inter_preimage (hD i) isOpen_compl_singleton
  let S : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    {y ∈ O i | ∃ k ∉ Subgroup.center G, conjHom k (σ i y) = σ i y}
  have hS : ∀ i, volume (S i) = 0 := fun i =>
    measure_mono_null (t := {y ∈ D i | pairingDensity 𝓘(ℝ, E) B c (σ i) y ≠ 0 ∧
        ∃ k ∉ Subgroup.center G, conjHom k (σ i y) = σ i y}) (fun y ⟨hy, hk⟩ => ⟨hy.1, hy.2, hk⟩)
      (volume_setOf_pairingDensity_ne_zero_fixed_eq_zero e B Bc hBc c hB hcyc hpos hg (hD i)
        (fun γ y hy => (hσ i y hy γ).contMDiffWithinAt) (hW i) (hn i))
  let A' : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    A i ∩ (O i \ toMeasurable volume (S i))
  have hA' : ∀ i, MeasurableSet (A' i) := fun i =>
    (hA i).inter ((hO i).measurableSet.diff (measurableSet_toMeasurable _ _))
  have he : ∀ i, ∫⁻ y in A i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) =
      ∫⁻ y in A' i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) := fun i => by
    have hT : volume (toMeasurable volume (S i)) = 0 := by rw [measure_toMeasurable, hS]
    have h1 : ∫⁻ y in A i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) =
        ∫⁻ y in A i \ toMeasurable volume (S i),
          ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) :=
      setLIntegral_congr (sdiff_null_ae_eq_self hT).symm
    have h2 : ∫⁻ y in (A i \ toMeasurable volume (S i)) \ O i,
        ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) = 0 := by
      refine (setLIntegral_congr_fun (((hA i).diff (measurableSet_toMeasurable _ _)).diff
        (hO i).measurableSet) fun y hy => ?_).trans lintegral_zero
      have h0 : pairingDensity 𝓘(ℝ, E) B c (σ i) y = 0 :=
        by_contra fun h => hy.2 ⟨hAD i hy.1.1, h⟩
      rw [h0, ENNReal.ofReal_zero]
    rw [h1, ← lintegral_inter_add_sdiff _ _ (hO i).measurableSet, h2, add_zero]
    congr 2
    ext y
    simp only [A', mem_inter_iff, Set.mem_sdiff]
    tauto
  simp only [he]
  refine tsum_setLIntegral_le_of_isCompact hA' _ fun t K hK => hbound t K fun i =>
    ⟨(hK i).1, (hK i).2.trans inter_subset_left, fun y hy => ?_⟩
  obtain ⟨-, hyO, hyS⟩ := (hK i).2 hy
  exact ⟨hyO.2, fun k hk => by_contra fun hkc =>
    hyS (subset_toMeasurable _ _ ⟨hyO, k, hkc, hk⟩)⟩

include hBc e hB hcyc in
/-- **The total mass.** A bound for finitely many compact free parts of slices with pairwise
different classes bounds the total mass of the Liouville measure of the classes with minimal
infinitesimal centralisers. -/
theorem IsLiouvilleMeasure.measure_univ_le (hg : 2 ≤ g) (hsym : ∀ a b : E, Bc a b = Bc b a)
    (hpos : ∀ a, a ≠ 0 → 0 < Bc a a)
    {ν : letI := homConjTopology π G; @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) ν)
    {C : ℝ≥0∞}
    (hbound : ∀ (t : Finset ℕ)
      (D K : ℕ → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : ℕ → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      (∀ i, IsSliceChart E (D i) (σ i) ∧ IsCompact (K i) ∧ K i ⊆ D i ∧
        InjOn (fun y => HomConj.mk (σ i y)) (K i) ∧ ∀ y ∈ K i,
          pairingDensity 𝓘(ℝ, E) B c (σ i) y ≠ 0 ∧
            ∀ k, conjHom k (σ i y) = σ i y → k ∈ Subgroup.center G) →
      Pairwise (Disjoint on fun i => (fun y => HomConj.mk (σ i y)) '' K i) →
      ∑ i ∈ t, ∫⁻ y in K i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) ≤ C) :
    ν Set.univ ≤ C := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0 := fun a ha =>
    by_contra fun h => (hpos a h).ne' (ha a)
  obtain ⟨D, A, σ, hS, hA, hdisj, hcov⟩ := exists_slicePieces hBc hB hsym hcyc e hnd subset_rfl
    (isOpen_minimalInfinitesimalCentralizer e Bc hB hsym hnd)
  have hn : ∀ i, ∀ y ∈ D i, Module.finrank ℝ
      (H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp (σ i y)))) = orbitSpaceDim ℝ E G g :=
    fun i y hy => finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd ((hS i).1.mem_minimal y hy)
  have hval : ∀ i, ν ((fun y => HomConj.mk (σ i y)) '' A i) =
      ∫⁻ y in A i, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ i) y) := fun i =>
    hν.2.2.1 _ (D i) (σ i) (hS i).1.isOpen
      (fun γ y hy => ((hS i).1.contMDiffAt y hy γ).contMDiffWithinAt)
      (fun y hy => ⟨(hS i).1.mem_minimal y hy, hn i y hy⟩) (A i) (hA i).1 (hA i).2.1 (hA i).2.2.1
  calc ν Set.univ ≤ ν (⋃ i, (fun y => HomConj.mk (σ i y)) '' A i) +
        ν (HomConj.mk '' minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)ᶜ := by
        rw [hcov]
        exact (measure_mono (union_compl_self _).ge).trans (measure_union_le _ _)
    _ = ∑' i, ν ((fun y => HomConj.mk (σ i y)) '' A i) := by
        rw [hν.2.1, add_zero, measure_iUnion hdisj fun i => (hA i).2.2.2]
    _ ≤ C := by
        simp only [hval]
        refine tsum_setLIntegral_pairingDensity_le hBc e hB hcyc hg hpos (fun i => (hS i).1.isOpen)
          (fun i => (hS i).1.contMDiffAt) (fun i => (hS i).1.mem_minimal) hn (fun i => (hA i).1)
          (fun i => (hA i).2.1) fun t K hK => hbound t D K σ (fun i =>
            ⟨(hS i).1, (hK i).1, (hK i).2.1.trans (hA i).1, (hA i).2.2.1.mono (hK i).2.1,
              (hK i).2.2⟩) fun i j hij => ?_
        exact (hdisj hij).mono (image_mono (hK i).2.1) (image_mono (hK j).2.1)

end Goldman
