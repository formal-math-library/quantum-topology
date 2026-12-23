/-
Borel pieces of slices on which the classes are pairwise different.
-/
import Canon.Lemmas.Goldman.Ergodicity.SliceTransfer
import Canon.Lemmas.WittenVolume.GroupOrbits
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Pieces of slices

A point of a slice is isolated among the points of the slice with its class, and the coincidences
of classes in a slice lie on countably many changes of parameter.  So an open set of
representations with minimal infinitesimal centralisers has as classes the disjoint union of
countably many Borel pieces, each the image of a measurable part of a slice on which the classes
are pairwise different.  The orbit space is second countable and Hausdorff.

## Main results

* `Goldman.t2Space_homConj`, `Goldman.secondCountableTopology_homConj`: the classes.
* `Goldman.IsSliceChart.restrict`: open parts of slices.
* `Goldman.exists_slicePieces`: the pieces.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type u}
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g d : ℕ}

omit [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] in
variable (E G) in
include E in
/-- A compact Lie group is second countable. -/
theorem secondCountableTopology_of_compact : SecondCountableTopology G := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ChartedSpace.secondCountable_of_sigmaCompact E G

omit [FiniteDimensional ℝ E] in
variable (E) in
include E in
/-- The classes of representations form a Hausdorff space. -/
theorem t2Space_homConj (e : π ≃* SurfaceGroup g) :
    @T2Space (HomConj π G) (homConjTopology π G) := by
  let _ := homConjTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact (isClosedEmbedding_toOrbit (G := G) e).isEmbedding.t2Space

variable (E) in
include E in
/-- The classes of representations form a second countable space. -/
theorem secondCountableTopology_homConj (e : π ≃* SurfaceGroup g) :
    @SecondCountableTopology (HomConj π G) (homConjTopology π G) := by
  let _ := homConjTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  have := WittenVolume.secondCountableTopology_conjOrbits (G := G) (Fin g × Fin 2)
  exact (isClosedEmbedding_toOrbit (G := G) e).isEmbedding.secondCountableTopology

variable {D : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → (π →* G)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The empty slice. -/
theorem isSliceChart_empty (σ : EuclideanSpace ℝ (Fin d) → (π →* G)) :
    IsSliceChart E (∅ : Set (EuclideanSpace ℝ (Fin d))) σ :=
  ⟨isOpen_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ _ h => h.elim,
    ⟨univ, univ_mem, fun _ _ _ h => h.elim⟩, fun O hO _ => by
      let _ := homTopology π G
      convert isOpen_empty
      exact eq_empty_of_forall_notMem fun ρ ⟨_, _, hq, _⟩ => hO hq⟩

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- An open part of a slice is a slice. -/
theorem IsSliceChart.restrict (hS : IsSliceChart E D σ) {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : IsOpen O) (hOD : O ⊆ D) : IsSliceChart E O σ where
  isOpen := hO
  mem_minimal q hq := hS.mem_minimal q (hOD hq)
  contMDiffAt q hq := hS.contMDiffAt q (hOD hq)
  lift ρ y hρ q hq k hk := by
    obtain ⟨s, κ, hs, hsy, hκ, hκ1, hev⟩ := hS.lift ρ y hρ q (hOD hq) k hk
    refine ⟨s, κ, hs, hsy, hκ, hκ1, ?_⟩
    filter_upwards [hev, hs.continuousAt.preimage_mem_nhds (hO.mem_nhds (hsy.symm ▸ hq))]
      with w hw hwO
    exact ⟨hwO, hw.2⟩
  unique := by
    obtain ⟨N, hN, h⟩ := hS.unique
    exact ⟨N, hN, fun k hk q hq q' hq' => h k hk q (hOD hq) q' (hOD hq')⟩
  isOpen_classes P hP := hS.isOpen_classes P (hP.trans hOD)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The classes of a slice depend continuously on the parameter. -/
theorem IsSliceChart.continuousOn (hS : IsSliceChart E D σ) :
    @ContinuousOn _ _ _ (homTopology π G) σ D ∧
      @ContinuousOn _ _ _ (homConjTopology π G) (fun q => HomConj.mk (σ q)) D := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  have h : ContinuousOn σ D := fun q hq => ContinuousAt.continuousWithinAt <| by
    rw [(Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuousAt_iff]
    exact continuousAt_pi.2 fun γ => (hS.contMDiffAt q hq γ).continuousAt
  exact ⟨h, continuous_coinduced_rng.comp_continuousOn h⟩

omit [FiniteDimensional ℝ E] in
/-- A point of a slice is isolated among the points of the slice with its class. -/
theorem IsSliceChart.eventually_eq_of_mk_eq (hS : IsSliceChart E D σ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ D) :
    ∀ᶠ q' in 𝓝 q, q' ∈ D → HomConj.mk (σ q) = HomConj.mk (σ q') → q' = q := by
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, hN, huniq⟩ := hS.unique
  have key : ∀ᶠ q' in 𝓝 q, ∀ k ∈ (univ : Set G),
      q' ∈ D → conjHom k (σ q) = σ q' → q' = q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
    by_cases hk : conjHom k (σ q) = σ q
    · have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) × G => z.2 * k⁻¹) (q, k) :=
        continuousAt_snd.mul continuousAt_const
      filter_upwards [hc.preimage_mem_nhds (by simpa using hN)] with z hz hzD h
      refine (huniq _ hz q hq z.1 hzD ?_).1.symm
      have hk' : conjHom k⁻¹ (σ q) = σ q :=
        calc conjHom k⁻¹ (σ q) = conjHom k⁻¹ (conjHom k (σ q)) := by rw [hk]
          _ = σ q := by rw [← conjHom_mul, inv_mul_cancel, conjHom_one]
      rw [conjHom_mul, hk']
      exact h
    · obtain ⟨γ, hγ⟩ : ∃ γ, k * σ q γ * k⁻¹ ≠ σ q γ := by
        by_contra h
        exact hk (MonoidHom.ext fun γ => not_not.1 fun hne => h ⟨γ, hne⟩)
      have h1 : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin d) × G => z.2 * σ q γ * z.2⁻¹) (q, k) :=
        (continuousAt_snd.mul continuousAt_const).mul continuousAt_snd.inv
      have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) × G => σ z.1 γ) (q, k) :=
        (hS.contMDiffAt q hq γ).continuousAt.comp (f := Prod.fst) (x := (q, k)) continuousAt_fst
      filter_upwards [(h1.prodMk h2).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds hγ)] with z hz _ h
      exact absurd (DFunLike.congr_fun h γ) hz
  filter_upwards [key] with q' hq' hD h
  obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 h
  exact hq' k (mem_univ k) hD hk

variable {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)

omit [FiniteDimensional ℝ E] in
include hBc hB hsym hcyc in
/-- A slice is covered by countably many measurable parts on each of which the classes are
pairwise different. -/
theorem IsSliceChart.exists_injective_cover [SecondCountableTopology G]
    (hS : IsSliceChart E D σ) :
    ∃ (ι : Type) (_ : Countable ι) (A : ι → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, A i ⊆ D ∧ MeasurableSet (A i) ∧ InjOn (fun q => HomConj.mk (σ q)) (A i)) ∧
      D ⊆ ⋃ i, A i := by
  obtain ⟨κ, _, s, O, hO, hloc, hcov⟩ :=
    hS.exists_countable_lifts hBc hB hsym hcyc hS.isOpen hS.contMDiffAt
  obtain ⟨b, hbc, -, hbb⟩ := TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin d))
  have : Countable b := hbc.to_subtype
  let M : Set (EuclideanSpace ℝ (Fin d)) → κ → Set (EuclideanSpace ℝ (Fin d)) := fun v j =>
    O j ∩ s j ⁻¹' v ∩ {q | s j q ≠ q}
  have hM : ∀ v, IsOpen v → ∀ j, IsOpen (M v j) := fun v hv j => by
    have hc : ContinuousOn (fun q => (s j q, q)) (O j) := fun q hq =>
      ((hloc j q hq).1.continuousAt.prodMk continuousAt_id).continuousWithinAt
    have h := hc.isOpen_inter_preimage (hO j).1
      ((hv.preimage continuous_fst).inter isClosed_diagonal.isOpen_compl)
    convert h using 1
    ext q
    simp [M, and_assoc]
  refine ⟨b, inferInstance, fun v => (D ∩ (v : Set (EuclideanSpace ℝ (Fin d)))) \ ⋃ j, M v j,
    fun v => ⟨fun q hq => hq.1.1, ?_, fun q hq q' hq' h => ?_⟩, fun q hq => ?_⟩
  · exact ((hS.isOpen.inter (hbb.isOpen v.2)).measurableSet).diff
      (isOpen_iUnion fun j => hM v (hbb.isOpen v.2) j).measurableSet
  · obtain ⟨j, hj, hjq⟩ := hcov q hq.1.1 q' hq'.1.1 h
    by_contra hne
    exact hq.2 (mem_iUnion.2 ⟨j, ⟨hj, show s j q ∈ (v : Set _) by rw [hjq]; exact hq'.1.2⟩,
      show s j q ≠ q by rw [hjq]; exact fun he => hne he.symm⟩)
  · obtain ⟨v, hv, hqv, hvsub⟩ := hbb.mem_nhds_iff.1
      ((hS.eventually_eq_of_mk_eq hq).and (hS.isOpen.eventually_mem hq))
    refine mem_iUnion.2 ⟨⟨v, hv⟩, ⟨hq, hqv⟩, fun hM' => ?_⟩
    obtain ⟨j, ⟨hj, hjv⟩, hjne⟩ := mem_iUnion.1 hM'
    exact hjne ((hvsub hjv).1 (hloc j q hj).2.1 (hloc j q hj).2.2.1)

variable [ConnectedSpace G] (e : π ≃* SurfaceGroup g) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)

include e hBc hB hsym hcyc hnd hUW hUo in
/-- **The pieces.** The classes of an open set of representations with minimal
infinitesimal centralisers are the disjoint union of the classes of countably many measurable
parts of slices in the set, on each of which the classes are pairwise different. -/
theorem exists_slicePieces :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∃ (D A : ℕ → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : ℕ → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      (∀ n, IsSliceChart E (D n) (σ n) ∧ (∀ q ∈ D n, σ n q ∈ U)) ∧
      (∀ n, A n ⊆ D n ∧ MeasurableSet (A n) ∧ InjOn (fun q => HomConj.mk (σ n q)) (A n) ∧
        MeasurableSet ((fun q => HomConj.mk (σ n q)) '' A n)) ∧
      Pairwise (Disjoint on fun n => (fun q => HomConj.mk (σ n q)) '' A n) ∧
      ⋃ n, (fun q => HomConj.mk (σ n q)) '' A n = HomConj.mk '' U := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  have := t2Space_homConj E (G := G) e
  have := secondCountableTopology_homConj E (G := G) e
  have : SecondCountableTopology (π →* G) :=
    (isInducing_genValues (G := G) e).secondCountableTopology
  choose D σ hS h0 hσ0 using fun φ : U =>
    exists_isSliceChart e Bc hB hsym hnd (hUW φ.2)
  -- the part of a slice in the set
  let DU : U → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) := fun φ => D φ ∩ σ φ ⁻¹' U
  have hDU : ∀ φ, IsOpen (DU φ) := fun φ =>
    (hS φ).continuousOn.1.isOpen_inter_preimage (hS φ).isOpen hUo
  have hSU : ∀ φ, IsSliceChart E (DU φ) (σ φ) := fun φ =>
    (hS φ).restrict (hDU φ) inter_subset_left
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun φ : U => {ρ : π →* G | ∃ k, ∃ q ∈ DU φ, conjHom k (σ φ q) = ρ})
    fun φ => (hSU φ).isOpen_classes _ subset_rfl (hDU φ)
  choose ι hι Ac hAc hAcov using fun φ : U =>
    (hSU φ).exists_injective_cover hBc hB hsym hcyc
  have : Countable T := hTc.to_subtype
  -- one enumeration, padded by the empty slice
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (Σ φ : T, ι φ.1))
  let D' : Option (Σ φ : T, ι φ.1) → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) :=
    fun o => o.elim ∅ fun i => DU i.1.1
  let σ' : Option (Σ φ : T, ι φ.1) → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G) :=
    fun o => o.elim (fun _ => 1) fun i => σ i.1.1
  let A' : Option (Σ φ : T, ι φ.1) → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) :=
    fun o => o.elim ∅ fun i => Ac i.1.1 i.2
  have hS' : ∀ o, IsSliceChart E (D' o) (σ' o) ∧ ∀ q ∈ D' o, σ' o q ∈ U := by
    rintro (_ | i)
    · exact ⟨isSliceChart_empty _, fun _ h => h.elim⟩
    · exact ⟨hSU _, fun q hq => hq.2⟩
  have hA' : ∀ o, A' o ⊆ D' o ∧ MeasurableSet (A' o) ∧
      InjOn (fun q => HomConj.mk (σ' o q)) (A' o) := by
    rintro (_ | i)
    · exact ⟨empty_subset _, MeasurableSet.empty, injOn_empty _⟩
    · exact hAc _ i.2
  have himg : ∀ o, ∀ A ⊆ A' o, MeasurableSet A →
      MeasurableSet ((fun q => HomConj.mk (σ' o q)) '' A) := fun o A hA hAm =>
    hAm.image_of_continuousOn_injOn
      ((hS' o).1.continuousOn.2.mono (hA.trans (hA' o).1)) ((hA' o).2.2.mono hA)
  set F : ℕ → Set (HomConj π G) := fun n => (fun q => HomConj.mk (σ' (f n) q)) '' A' (f n) with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => himg _ _ subset_rfl (hA' _).2.1
  set A : ℕ → Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) := fun n =>
    A' (f n) ∩ (fun q => HomConj.mk (σ' (f n) q)) ⁻¹' disjointed F n with hA
  have hAimg : ∀ n, (fun q => HomConj.mk (σ' (f n) q)) '' A n = disjointed F n := fun n => by
    rw [hA, image_inter_preimage, inter_eq_right]
    exact disjointed_le F n
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    have hc := ((hS' (f n)).1.continuousOn.2.mono (hA' (f n)).1).domRestrict.measurable
      (MeasurableSet.disjointed hFm n)
    convert (hA' (f n)).2.1.subtype_image hc using 1
    ext q
    simp [hA, domRestrict_apply, and_comm]
  refine ⟨fun n => D' (f n), A, fun n => σ' (f n), fun n => hS' _, fun n => ⟨?_, hAm n, ?_, ?_⟩,
    ?_, ?_⟩
  · exact inter_subset_left.trans (hA' _).1
  · exact (hA' _).2.2.mono inter_subset_left
  · rw [hAimg]
    exact MeasurableSet.disjointed hFm n
  · intro n m hnm
    show Disjoint (_ '' A n) (_ '' A m)
    rw [hAimg, hAimg]
    exact disjoint_disjointed F hnm
  · simp only [hAimg, iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, (hS' _).2 q ((hA' _).1 hq), rfl⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      have hmem : φ ∈ ⋃ ψ : U, {ρ : π →* G | ∃ k, ∃ q ∈ DU ψ, conjHom k (σ ψ q) = ρ} :=
        mem_iUnion.2 ⟨⟨φ, hφ⟩, 1, 0, ⟨h0 _, show σ _ 0 ∈ U by rw [hσ0]; exact hφ⟩,
          by rw [conjHom_one, hσ0]⟩
      rw [← hT] at hmem
      obtain ⟨ψ, hψ, k, q, hq, hk⟩ := mem_iUnion₂.1 hmem
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hAcov ψ hq)
      obtain ⟨n, hn⟩ := hf (some ⟨⟨ψ, hψ⟩, i⟩)
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [hF]
      simp only [hn]
      exact ⟨q, hi, homConj_mk_eq_iff.2 ⟨k, hk⟩⟩

end Goldman
