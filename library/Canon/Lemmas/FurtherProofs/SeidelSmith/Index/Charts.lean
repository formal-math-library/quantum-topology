/-
Indices of discs between two straight subsets.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCounts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fredholm

/-!
# Discs between two straight subsets

Let two subsets of a manifold with a smooth complex structure be straight, and isotropic for forms
that tame a path of almost complex structures.  Then the operator of every strip between common
points is realised by a Fredholm operator.  So a disc is regular in a chart family exactly when it
is cut out transversally in a frame, with the same index, which gradings determine.

## Main results

* `SeidelSmith.IsStraightPair.isCutOutWithIndex_iff`: transversality in frames and in charts.
* `SeidelSmith.IsStraightPair.isRegularOfIndex`: discs that are cut out are regular in chart
  families.
* `SeidelSmith.IsStraightPair.exists_isCutOutWithIndex`: regular discs are cut out.
* `SeidelSmith.IsStraightPair.hasIndices`: the indices by gradings.
* `SeidelSmith.IsStraightPair.isCutOutWithIndex_of_independent`: discs with small kernel are cut
  out.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory Module HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open EmbeddedKahler (IsCutOutWithIndex)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If the operator of a linearisation along a strip is onto in one frame, it is in every other. -/
theorem surjOn_operator_of_frame (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ) (hm : ∀ q ∈ strip, r'.map q = r.map q) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J) (h : SurjOn (r.operator J) (stripSections d) (stripTargets d)) :
    SurjOn (r'.operator J) (stripSections d) (stripTargets d) := by
  have hs := isSmoothlyOver_of_isOver hr
  have hs' := isSmoothlyOver_of_isOver hr'
  have hm0 : ∀ q ∈ strip, r'.map q = r.map (q.1, q.2 - 0) := fun q hq => by simpa using hm q hq
  intro g hg
  obtain ⟨η, hη, hηg⟩ := h (reframe_mem_stripTargets hs' hs (c := 0)
    (fun q hq => by simpa using (hm q hq).symm) hg)
  refine ⟨r.reframe r' 0 η, reframe_mem_stripSections hs hs' hm0 hη, funext fun q => ?_⟩
  by_cases hq : q ∈ strip
  · have h := reframe_reframe (r := r') (r' := r) (c := 0) hr' hr hg.1
    rw [neg_zero] at h
    rw [operator_reframe hs hs' hm0 hJ hl hl' hη q hq, hηg, h]
  · rw [hg.1 q hq]
    simp [StripRep.operator, hq]

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
include hT hJ

/-- The representative of the section of a disc is the linearisation along this disc. -/
theorem isLinearization_section (hp : 2 < p) (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J x y u) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) :
    (∀ q ∈ strip, (Transverse.chartRep Φ J (CR.rep ξ)).map q =
        diskExtension u (HeegaardFloer.stripPoint q)) ∧
      (Transverse.chartRep Φ J (CR.rep ξ)).IsLinearization J := by
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨ρ', hρ', hle⟩ := hξ.1
  obtain ⟨hb, -, -, -, -⟩ := Transverse.exists_bounds_section h hsm hends hξ
  have hzero := IsDiscBetween.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (c := 0) h hJ.1 hu hξ
  refine ⟨fun q hq => ?_, Transverse.isLinearization_chartRep h hJ.1 ((hb.1 ()).of_le le_rfl)
      (fun q _ => (hle q).trans_lt hρ') fun q hq => (TR.contDiffOn_rep_of_stripMap_eq_zero hp hp'
        (hT.isStripCoeff_const hJ h (EuclideanSpace ℝ (Fin 0))) ⟨mem_univ _, ρ', hρ', hle⟩
        hzero).2 q hq.1⟩
  rw [Transverse.diskExtension_stripPoint, Transverse.map_chartRep, hξ.2 q hq]

variable (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
include hI

/-- **The operator of a strip** between common points is realised by a Fredholm operator. -/
theorem realises_isFredholm (hp : 2 < p) (hp' : p ≠ ⊤) (hr : r.IsOver φ) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) :
    (stripRealisation (d := d) hp hp').Realises (r.operator J)
        (TR.linOperator (lead r J) r.potential) ∧
      (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm := by
  have hI' : IsTamedPath Tα Tβ (complexStructurePath (d := d) X) := ⟨hI, fun z => by
    obtain ⟨β, hβ, -, hα, hβ'⟩ := hJ.2 z
    exact ⟨β, hβ, fun s _ v hv => hβ.pos v hv, hα, hβ'⟩⟩
  obtain ⟨Bm, θm, hm⟩ := hT.exists_isEndBasis hJ hx
  obtain ⟨Bp, θp, hp₀⟩ := hT.exists_isEndBasis hJ hy
  obtain ⟨G, B, θ, hG, hB, -⟩ :=
    StripIndex.exists_stripGauge hT.flattened_fst hT.flattened_snd hI' hr hm hp₀
  exact ⟨hG.realises hp hp' hI hJ hr hm hB, (hG.isFredholm_index hp hp' hI hJ hr hm hB).1⟩

/-- **Two readings of transversality.** In any chart family a disc is cut out with index `n` in the
sense of frames exactly when the linearised equation is onto with kernel of dimension `n`. -/
theorem isCutOutWithIndex_iff (hp : 2 < p) (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J x y u) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) (n : ℕ) :
    IsCutOutWithIndex J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) u n ↔
      Function.Surjective (linearisation Φ J ξ) ∧ finrank ℝ (linearisation Φ J ξ).ker = n := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨hr', hlin⟩ := hT.linearisation_eq hJ hp hp' hu h hξ
  obtain ⟨hm', hl'⟩ := hT.isLinearization_section hJ hp hp' hu h hξ
  set r' := Transverse.chartRep Φ J (CR.rep ξ)
  obtain ⟨hR', hF'⟩ := hT.realises_isFredholm hJ hI hp hp' hr' hu.left_mem hu.right_mem
  rw [hlin]
  constructor
  · rintro ⟨r, b, hr, hm, hl, hb⟩
    obtain ⟨hR, hF⟩ := hT.realises_isFredholm hJ hI hp hp' hr hu.left_mem hu.right_mem
    obtain ⟨hs, hn⟩ := (StripIndex.exists_isFraming_iff _ hR hF n).1 ⟨b, hb⟩
    have hmm : ∀ q ∈ strip, r'.map q = r.map q := fun q hq => (hm' q hq).trans (hm q hq).symm
    have hs' := (StripIndex.surjective_iff _ hR' hF').2
      (surjOn_operator_of_frame hJ.1 hr hr' hmm hl hl' ((StripIndex.surjective_iff _ hR hF).1 hs))
    refine ⟨hs', ?_⟩
    have hi := (isFredholm_lead_of_frame hp hp' hr' hr hJ.1 hmm hF).2
    rw [LinearMap.index_of_surjective hs', LinearMap.index_of_surjective hs] at hi
    exact (Nat.cast_inj.1 hi).trans hn
  · intro hn
    obtain ⟨b, hb⟩ := (StripIndex.exists_isFraming_iff _ hR' hF' n).2 hn
    exact ⟨r', b, hr', hm', hl', hb⟩

variable (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {u : C(closedBall (0 : ℂ) 1, X)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
include hx hy hu

/-- **Discs that are cut out are regular** in every chart family, with the same index. -/
theorem isRegularOfIndex (hp : 2 < p) (hp' : p ≠ ⊤) {n : ℕ} (h : IsCutOutWithIndex J φ u n) :
    IsRegularOfIndex p Tα Tβ J x y u n := by
  obtain ⟨-, hw, rfl, hh⟩ := hu
  intro Φ Ψ V W ρ R hΦ ξ hξ
  obtain ⟨hs, hn⟩ := (hT.isCutOutWithIndex_iff hJ hI hp hp' ⟨hx, hy, hw, hh⟩ hΦ hξ n).1 h
  have hF := hT.hasFredholmDiscs hJ hp hp' hI (fun z hz => hT.exists_isEndBasis hJ hz) x y u
    ⟨hx, hy, hw, hh⟩ Φ Ψ V W ρ R hΦ ξ hξ
  exact ⟨hs, hF.finite_ker, hn⟩

/-- **Regular discs are cut out.** -/
theorem exists_isCutOutWithIndex (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsRegularDisc p J Tα Tβ x y u) : ∃ n : ℕ, IsCutOutWithIndex J φ u n := by
  obtain ⟨-, hw, rfl, hh⟩ := hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, -, hs⟩ := h
  exact ⟨_, (hT.isCutOutWithIndex_iff hJ hI hp hp' ⟨hx, hy, hw, hh⟩ hΦ hξ _).2 ⟨hs, rfl⟩⟩

omit hx hy hu

variable {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}
  (hν : StripIndex.IsPhasedPair ν Tα Tβ gα gβ) {deg : X → ℤ}
  (hdeg : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)
include hν hdeg

/-- **The indices by gradings.** When every disc is cut out, the indices are the differences of the
degrees of the common points. -/
theorem hasIndices (hreg : IsRegularFor J Tα Tβ) : HasIndices J Tα Tβ deg := by
  intro x hx y hy φ u hu
  refine ⟨hreg x hx y hy φ u hu, ?_⟩
  rintro n ⟨r, b, hr, -, -, hb⟩
  obtain ⟨Bm, θm, hm, hdx⟩ := hdeg x hx
  obtain ⟨Bp, θp, hp, hdy⟩ := hdeg y hy
  have h := ((StripIndex.exists_isFraming_operator_iff hT.flattened_fst hT.flattened_snd hI hJ hν hr
    hm hp n).1 ⟨b, hb⟩).2
  rw [hdx, hdy] at h
  exact_mod_cast h

/-- **Discs with small kernel are cut out.** If the operator of a linearisation along a disc does
not kill more independent sections than the difference of the degrees of its ends, the disc is cut
out. -/
theorem isCutOutWithIndex_of_independent (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q))
    (hl : r.IsLinearization J) {n : ℕ} (hn : (n : ℤ) = deg x - deg y)
    (hker : ∀ ξ : Fin (n + 1) → ℝ × ℝ → Fin d → ℂ,
      (∀ i, ξ i ∈ stripSections d ∧ r.operator J (ξ i) = 0) → ¬ LinearIndependent ℝ ξ) :
    IsCutOutWithIndex J φ u n := by
  obtain ⟨Bm, θm, hm', hdx⟩ := hdeg x hx
  obtain ⟨Bp, θp, hp', hdy⟩ := hdeg y hy
  have hn' : (n : ℝ) = StripIndex.degree gα gβ θm x - StripIndex.degree gα gβ θp y := by
    rw [hdx, hdy]
    exact_mod_cast hn
  obtain ⟨b, hb⟩ := (StripIndex.exists_isFraming_operator_iff hT.flattened_fst hT.flattened_snd hI
    hJ hν hr hm' hp' n).2 ⟨StripIndex.surjective_operator_of_independent hT.flattened_fst
      hT.flattened_snd hI hJ hν hr hm' hp' hn' hker, hn'⟩
  exact ⟨r, b, hr, hm, hl, hb⟩

end IsStraightPair

end SeidelSmith
