/-
The volume forms of the total space along discs with a pole.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.RegularDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleOrders
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetVolume

/-!
# Poles of the volume forms

A disc with a pole meets the hypersurface of the target once, and there the volume forms of the
fibre and the planes have a simple pole along it.  So a regular disc with a pole has the index by
the gradings of the fibre and two more.

## Main results

* `SymplecticKhovanov.IsPoleTarget.hasPoles`: the poles on the product with the planes.
* `SymplecticKhovanov.IsPoleTarget.hasPoles_suspension`: those on its suspension.
* `SymplecticKhovanov.IsPoleTarget.exists_hasPoles_suspension`: those along any holomorphic disc.
* `SymplecticKhovanov.exists_isRegularOfIndex_image`: the index.
* `SymplecticKhovanov.mem_range_of_index_le`: discs of small index have no pole.
* `SeidelSmith.IsStraightPair.pos_of_isRegularOfIndex`: non-constant discs have positive index.
-/

open EmbeddedKahler Function Set SeidelSmith HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold (IsChartExtension)
open Metric (closedBall)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Target

variable {n : ℕ} {M Z X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X}
  (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {O : Set X} (hOi : O ⊆ range i)
  (hOj : (range j)ᶜ ⊆ O)

include h hn hY hZ hOi hOj in
/-- The hypersurface of the suspension is the set of the zeros of the function `f`. -/
theorem IsPoleTarget.compl_range_suspension (N : ℕ) :
    (range (Prod.map (Prod.map j (id : (Fin N → ℂ) → _)) (id : PlanePair → _)))ᶜ =
      {p | p.1.1 ∈ O ∧ extend i (fun z => poleFunction n (κ z)) 0 p.1.1 = 0} := by
  ext p
  exact (not_congr (by simp)).trans (h.mem_and_eq_zero_iff hn hY hZ hOi hOj p.1.1).symm

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] (hι : IsKahlerEmbedding (d := 2 * n) ι)
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) (hμ : Injective μ) {s : ℝ} (hs : 0 < s) {N : ℕ}
  (hO : IsOpen O) {a r : ℂ}

include h hn hκ hμ hY hZ hOi hOj hO in
/-- **Poles of the volume forms** on the product with the planes. -/
theorem IsPoleTarget.hasPoles {u : ℝ × ℝ → X × (Fin N → ℂ)}
    (hu : ContinuousAt u (Complex.equivRealProdCLM a)) (hr : HasResidue (Prod.fst ⁻¹' O)
      (extend i (fun z => poleFunction n (κ z)) 0 ∘ Prod.fst) u a r) :
    StripIndex.HasPoles (range (Prod.map j (id : (Fin N → ℂ) → _)))ᶜ
      (extend (Prod.map j id) (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
        (planeVolume N (fibreVolume n))) 0) u {Complex.equivRealProdCLM a} := by
  obtain ⟨ν', hν'⟩ := h.exists_planeVolume hn hι hκ hμ hY hZ hs N
  have ha := ((hr.eq_zero_iff a (Ioo_subset_Icc_self hr.re_mem)).2 rfl).1
  have h1 := hr.hasPoles (hO.preimage continuous_fst) hu (hν' _ (hOi ha)).1 (hν' _ (hOi ha)).2.1
    fun p hp hp' => (hν' p (hOi hp)).2.2.2 hp'
  convert h1 using 1
  ext p
  exact (not_congr (by simp)).trans (h.mem_and_eq_zero_iff hn hY hZ hOi hOj p.1).symm

include h hn hκ hμ hY hZ hOi hOj in
/-- Along the hypersurface the volume forms of the suspension have a simple pole. -/
theorem IsPoleTarget.exists_suspendedVolume :
    ∃ ν' : (X × (Fin N → ℂ)) × PlanePair → (Fin (2 * n + N + (1 + 1)) → ℂ)
        [⋀^Fin (2 * n + N + (1 + 1))]→ₗ[ℂ] ℂ,
      ∀ p, p.1.1 ∈ O → StripIndex.IsContinuousVolumeAt ν' p ∧ ν' p ≠ 0 ∧
        (extend i (fun z => poleFunction n (κ z)) 0 p.1.1 ≠ 0 →
          extend (Prod.map (Prod.map j id) id) (fun p => suspendedVolume
            (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
              (planeVolume N (fibreVolume n)) p.1)) 0 p =
            (extend i (fun z => poleFunction n (κ z)) 0 p.1.1)⁻¹ • ν' p) := by
  obtain ⟨ν', hν'⟩ := h.exists_planeVolume hn hι hκ hμ hY hZ hs N
  refine ⟨fun p => suspendedVolume (ν' p.1), fun p hp => ⟨(hν' _ (hOi hp)).2.2.1 _,
    suspendedVolume_ne_zero (hν' _ (hOi hp)).2.1, fun hp' => ?_⟩⟩
  obtain ⟨⟨x, ζ⟩, b⟩ := p
  obtain ⟨x, rfl⟩ := not_not.1 fun hx => hp' ((h.mem_and_eq_zero_iff hn hY hZ hOi hOj x).2 hx).2
  have hj : Injective (Prod.map j (id : (Fin N → ℂ) → _)) :=
    h.isChartExtension.isOpenEmbedding.injective.prodMap injective_id
  have h3 := (hν' (j x, ζ) (hOi hp)).2.2.2 hp'
  rw [show (j x, ζ) = Prod.map j id (x, ζ) from rfl, hj.extend_apply] at h3
  refine ((hj.prodMap injective_id).extend_apply _ _ ((x, ζ), b)).trans
    ((congrArg suspendedVolume h3).trans ?_)
  rw [suspendedVolume, AlternatingMap.smul_apply, smul_assoc]
  rfl

include h hn hκ hμ hY hZ hOi hOj hO in
/-- **Poles of the volume forms** on the suspension. -/
theorem IsPoleTarget.hasPoles_suspension {u : ℝ × ℝ → (X × (Fin N → ℂ)) × PlanePair}
    (hu : ContinuousAt u (Complex.equivRealProdCLM a)) (hr : HasResidue {p | p.1.1 ∈ O}
      (fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) u a r) :
    StripIndex.HasPoles (range (Prod.map (Prod.map j (id : (Fin N → ℂ) → _))
      (id : PlanePair → _)))ᶜ (extend (Prod.map (Prod.map j id) id) (fun p => suspendedVolume
        (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
          (planeVolume N (fibreVolume n)) p.1)) 0) u {Complex.equivRealProdCLM a} := by
  obtain ⟨ν', hν'⟩ := h.exists_suspendedVolume hn hY hZ hOi hOj hι hκ hμ hs (N := N)
  have ha := ((hr.eq_zero_iff a (Ioo_subset_Icc_self hr.re_mem)).2 rfl).1
  rw [h.compl_range_suspension hn hY hZ hOi hOj N]
  exact hr.hasPoles (hO.preimage (continuous_fst.comp continuous_fst)) hu (hν' _ ha).1
    (hν' _ ha).2.1 fun p hp => (hν' p hp).2.2

include h hn hκ hμ hY hZ hOi hOj in
/-- **The poles of the volume forms** along a holomorphic disc of the suspension. -/
theorem IsPoleTarget.exists_hasPoles_suspension
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) A)
    (hf : IsPoleFunction A {p | p.1.1 ∈ O}
      fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1)
    {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) A u)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (u z).1.1 ∈ range j) :
    ∃ P, StripIndex.HasPoles (range (Prod.map (Prod.map j (id : (Fin N → ℂ) → _))
      (id : PlanePair → _)))ᶜ (extend (Prod.map (Prod.map j id) id) (fun p => suspendedVolume
        (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
          (planeVolume N (fibreVolume n)) p.1)) 0) (stripForm u) P := by
  obtain ⟨ν', hν'⟩ := h.exists_suspendedVolume hn hY hZ hOi hOj hι hκ hμ hs (N := N)
  rw [h.compl_range_suspension hn hY hZ hOi hOj N]
  exact hf.exists_hasPoles hA hu (fun z hz hzD =>
    (h.mem_and_eq_zero_iff hn hY hZ hOi hOj _).1 hzD (hb z hz))
      (fun p hp _ => ⟨(hν' p hp).1, (hν' p hp).2.1⟩) fun p hp => (hν' p hp).2.2

end Target

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} (hj : IsChartExtension (Fin d → ℂ) j)
  {Tα Tβ : Set M} (hT : IsStraightPair (d := d) Tα Tβ) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ : IsTamedPath (j '' Tα) (j '' Tβ) J)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : M → ℝ}
  (hν : StripIndex.IsPhasedPair ν Tα Tβ gα gβ) {deg : M → ℤ}
  (hdeg : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)
  {x y : M} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {u : C(closedBall (0 : ℂ) 1, X)}
  {P : Multiset (ℝ × ℝ)} (hP : StripIndex.HasPoles (range j)ᶜ (extend j ν 0) (stripForm u) P)

include hj hdeg in
/-- The degrees in an extension. -/
theorem exists_isEndBasis_image : ∀ z ∈ j '' Tα ∩ j '' Tβ,
    ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      StripIndex.IsEndBasis (j '' Tα) (j '' Tβ) z B θ ∧
        StripIndex.degree (extend j gα 0) (extend j gβ 0) θ z = extend j deg 0 z := by
  have hinj := hj.isOpenEmbedding.injective
  rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
  obtain ⟨B, θ, h2, h3⟩ := hdeg z ⟨hz, hinj.mem_set_image.1 hz'⟩
  refine ⟨B, θ, ⟨h2.isUnit, h2.commute, h2.isGeneric, fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · exact (hj.tangentVectors_image Tβ z).symm ▸ h2.snd v hv
  · exact (hj.tangentVectors_image Tα z).symm ▸ h2.fst v hv
  · simpa only [StripIndex.degree, hinj.extend_apply] using h3

include hj hT hJ hI hν hdeg hx hy hP

/-- **The index in an extension.**  A regular disc between points of `M` has the index by the
gradings of `M`, and two more for each pole. -/
theorem exists_isRegularOfIndex_image {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween (j '' Tα) (j '' Tβ) J (j x) (j y) u)
    (h : TR.IsRegularDisc p J (j '' Tα) (j '' Tβ) (j x) (j y) u) : ∃ n : ℕ,
      (n : ℤ) = deg x - deg y + 2 * P.card ∧
        IsRegularOfIndex p (j '' Tα) (j '' Tβ) J (j x) (j y) u n := by
  simpa only [hj.isOpenEmbedding.injective.extend_apply] using
    (hj.isStraightPair_image hT).exists_isRegularOfIndex_of_hasPoles hJ hI
      (hν.isPhasedPairOff_image hj) (exists_isEndBasis_image hj hdeg) ⟨mem_image_of_mem j hx.1,
        mem_image_of_mem j hx.2⟩ ⟨mem_image_of_mem j hy.1, mem_image_of_mem j hy.2⟩ hP hp hp' hu h

/-- **Discs of small index** have no pole: they stay in `M`. -/
theorem mem_range_of_index_le {φ : WhitneyClass (j '' Tα) (j '' Tβ) (j x) (j y)} {n : ℕ}
    (hu : IsWhitneyDisk (j '' Tα) (j '' Tβ) (j x) (j y) u) (h : IsCutOutWithIndex J φ u n)
    (hn : (n : ℤ) ≤ deg x - deg y + 1) (z : closedBall (0 : ℂ) 1) : u z ∈ range j := by
  have h1 := (hj.isStraightPair_image hT).index_eq_of_hasPoles hJ hI
    (hν.isPhasedPairOff_image hj) (exists_isEndBasis_image hj hdeg) ⟨mem_image_of_mem j hx.1,
      mem_image_of_mem j hx.2⟩ ⟨mem_image_of_mem j hy.1, mem_image_of_mem j hy.2⟩ hP h
  rw [hj.isOpenEmbedding.injective.extend_apply, hj.isOpenEmbedding.injective.extend_apply] at h1
  have h0 : P = 0 := Multiset.card_eq_zero.1 (by omega)
  rcases StripPath.eq_or_mem_range z with h2 | h2 | ⟨q, rfl⟩
  · rw [h2, hu.1 _ rfl]
    exact mem_range_self x
  · rw [h2, hu.2.1 _ rfl]
    exact mem_range_self y
  · refine not_not.1 fun hz => ?_
    have h3 := hP.mem_of_mem (q.2, q.1) ⟨q.2.2, mem_univ _⟩
      ((StripPath.stripArc_eq_stripForm u q.1 q.2) ▸ hz)
    simp [h0] at h3

end SymplecticKhovanov

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Non-constant discs have positive index.** -/
theorem IsStraightPair.pos_of_isRegularOfIndex [T2Space X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {n : ℕ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    (hreg : IsRegularOfIndex p Tα Tβ J x y u n) (hne : ∃ z z', u z ≠ u z') : 0 < n := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  obtain ⟨e, he⟩ := hT.exists_chart_of_regular hJ hp hp' hfred ⟨u, hu⟩ hreg
  exact not_isolated_of_comp_diskShift_mem (fun τ v hv => hv.translate hJ.1 τ) hu hne
    (TR.isolated_of_chart e he)

end SeidelSmith
