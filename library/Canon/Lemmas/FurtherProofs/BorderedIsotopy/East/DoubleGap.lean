/-
The gap of two merged sheets of a twisted curve, read from the tautological map.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoublePair
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic

/-!
# The gap of merged sheets of a twisted curve

The tuple of the tautological map of an embedded twisted curve has a repeat exactly over the branch
values and holds the puncture at the heights of its punctures at east infinity.  So a twisted curve
glued from two merging sheets has the gap `2 √(p q)`.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_eventually_fibre_full`: the deformed projection is
  unbranched near the edge.
* `BorderedFloer.Isotopy.East.DoublePair.IsGlued.stripGap_eq`: the gap of a glued curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **The heights of a curve** are those of its punctures at east infinity. -/
theorem mem_eastHeights_iff (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {t : ℝ} :
    t ∈ eastHeights H.1 w ↔ ∃ q ∈ E, v q = 1 + t * Complex.I := by
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  rw [hw.unique hw', eastHeights, mem_ofPred_eq, hpts (1, t) (by norm_num)]
  simp only [hc.eq_puncture_iff, Complex.ofReal_one]
  exact ⟨fun ⟨q, _, hv, hq⟩ => ⟨q, hq, hv⟩,
    fun ⟨q, hq, hv⟩ => ⟨q, fun h => disjoint_left.1 hc.punctures.2.2.2 h hq, hv, hq⟩⟩

/-- **The tuple of an embedded curve has no repeat exactly over the points with full fibre.** -/
theorem nodup_points_iff (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {c : ℝ × ℝ} (h1 : c.1 ∈ Ioo (0 : ℝ) 1) :
    (SymmetricProductSpace.points (stripForm w c)).Nodup ↔
      {q | q ∉ Pm ∪ Pp ∧ v q = c.1 + c.2 * Complex.I}.ncard = H.genus := by
  classical
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  rw [hw.unique hw']
  set F := {q | q ∉ Pm ∪ Pp ∧ v q = c.1 + c.2 * Complex.I}
  set m := SymmetricProductSpace.points (stripForm w' c)
  have hset : (m.toFinset : Set H.Surface) = u '' F := by
    ext a
    simp [m, F, hpts c (Ioo_subset_Icc_self h1), and_assoc]
  have hE : ∀ q ∈ F, q ∈ (Pm ∪ Pp ∪ E)ᶜ := fun q hq h => h.elim hq.1 fun hqE => by
    obtain ⟨t, lab, -, -, hl⟩ := hc.chords
    have := congrArg Complex.re (((hl ⟨q, hqE⟩).1).symm.trans hq.2)
    simp at this
    linarith [h1.2]
  have hinj : InjOn u F := fun q hq q' hq' he =>
    hc.embedded (hE q hq) (hE q' hq') (Prod.ext he (hq.2.trans hq'.2.symm))
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, SymmetricProductSpace.card_points,
    ← Set.ncard_coe_finset, hset, hinj.ncard_image]

/-- **The gap of a curve**: where the nearest repeat is. -/
theorem stripGap_eq (hc : H.IsCurve J x y ρs Pm Pp E u v) (hw : IsTautological H.1 Pm Pp u v w)
    {d t : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hlow : {q | q ∉ Pm ∪ Pp ∧ v q = (1 - d : ℝ) + t * Complex.I}.ncard ≠ H.genus)
    (hfull : ∀ c : ℂ, c.re ∈ Ioo (1 - d) 1 → {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard = H.genus) :
    stripGap H.1 w = d := by
  refine IsLeast.csInf_eq ⟨⟨(1 - d, t), ⟨?_, ?_⟩, sub_sub_cancel 1 d⟩, ?_⟩
  · exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  · rw [nodup_points_iff hc hw ⟨by linarith [hd.2], by linarith [hd.1]⟩]
    exact hlow
  · rintro _ ⟨c, ⟨h1, hn⟩, rfl⟩
    by_contra hlt
    refine hn ((nodup_points_iff hc hw h1).2 (hfull _ ?_))
    simp only [not_le] at hlt
    simp [h1.2]
    linarith

/-- **Unbranched near the edge.**  For small parameters the deformed projection of a curve has
full fibres in a fixed collar of the edge. -/
theorem IsSimpleCurve.exists_eventually_fibre_full (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {ι κ : Type*} [Finite ι] [Fintype κ] (D : DeformationData v ι κ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ c : ℂ, c.re ∈ Ioc (1 - r) 1 →
      {q | q ∉ Pm ∪ Pp ∧ D.deform b q = c}.ncard = H.genus := by
  have := h.source.2
  obtain ⟨-, hline, hbad⟩ := h.fibre_bounds
  set bad := {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧ {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard ≠ H.genus}
  -- the cores and the branch values stay off a collar
  have hcore : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ D.core i, (v q).re ≤ 1 - r := fun i => by
    have hcont : ContinuousOn (fun q => (v q).re) (D.core i) :=
      Complex.continuous_re.comp_continuousOn (h.continuous.2.mono fun q hq hP =>
        D.inside i q (D.core_subset i hq) (h.punctures.2.1 (.inl hP)))
    rcases (D.core i).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun r q hq => by simp [he] at hq
    obtain ⟨q₀, hq₀, hmax⟩ := (D.isCompact_core i).exists_isMaxOn hne hcont
    have h1 := (h.isStripMap.re_mem_Ioo (D.inside i q₀ (D.core_subset i hq₀))).2
    filter_upwards [((ge_mem_nhds (sub_pos.2 h1)).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 - (v q₀).re)] with r hr q hq
    linarith [show (v q).re ≤ (v q₀).re from hmax hq]
  have hbadr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c ∈ bad, c.re ≤ 1 - r := by
    refine (Filter.eventually_all_finite hbad).2 fun c hc => ?_
    have h1 : c.re < 1 := hc.1.2.lt_of_ne fun h1 => hc.2 (hline c (.inr h1))
    exact ((ge_mem_nhds (sub_pos.2 h1)).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 - c.re).mono fun r hr => by linarith
  obtain ⟨r, hr, hr1, hC, hB⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1).and ((eventually_all.2 hcore).and hbadr))).exists
  have hr0 : (0 : ℝ) < r := hr
  refine ⟨r / 2, ⟨half_pos hr0, by linarith⟩, ?_⟩
  have : Fintype ι := Fintype.ofFinite ι
  filter_upwards [(continuous_snd.tendsto' (0 : D.Parameter) 0 rfl).eventually
    (eventually_isHomeomorph_heightShift D.bump), D.eventually_dist_deform_le
    (show (0 : ℝ) < r / 2 by linarith)] with b hhom hdist c hc
  obtain ⟨c', hc'⟩ := hhom.surjective c
  have hre : c'.re = c.re := by rw [← hc', re_heightShift]
  have hmem : ∀ q, D.deform b q = c ↔ v q = c' := fun q => by
    have hoff : D.deform b q = c ∨ v q = c' → ∀ i, q ∉ D.core i := fun hor i hi => by
      have h2 := hC i q hi
      rcases hor with he | he
      · have h3 : |(c - v q).re| ≤ r / 2 := (Complex.abs_re_le_norm _).trans (by
          rw [← dist_eq_norm, ← he]; exact hdist q)
        rw [Complex.sub_re, abs_le] at h3
        linarith [hc.1]
      · rw [he, hre] at h2
        linarith [hc.1]
    constructor <;> intro he
    · rw [D.deform_of_notMem_core b (hoff (.inl he)), ← hc'] at he
      exact hhom.injective he
    · rw [D.deform_of_notMem_core b (hoff (.inr he)), he, hc']
  simp only [hmem]
  have hc01 : c'.re ∈ Icc (0 : ℝ) 1 := by
    rw [hre]; exact ⟨by linarith [hc.1], hc.2⟩
  by_contra hne
  linarith [hB c' ⟨hc01, hne⟩, hc.1]

namespace East.DoublePair.IsGlued

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}
  (h : D.IsGlued b β s f i j)
include h

/-- **The gap of a glued curve** is `2 √(p q)`, where the old projection is unbranched in a wider
collar. -/
theorem stripGap_eq {r : ℝ} (hr : r ≤ 1)
    (hold : ∀ c : ℂ, c.re ∈ Ioc (1 - r) 1 →
      {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}.ncard = H.genus)
    (hd : 2 * √(s.1 * s.2) < r) (hg : 0 < H.genus) {E' : Set X'} {U : X' → H.Surface}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.IsCurve J x y ρ' (i '' Pm) (i '' Pp) E' U (DoublePair.gluedProj f))
    (hw : IsTautological H.1 (i '' Pm) (i '' Pp) U (DoublePair.gluedProj f) w) :
    stripGap H.1 w = 2 * √(s.1 * s.2) := by
  set d := 2 * √(s.1 * s.2)
  have hd0 : 0 < d := mul_pos two_pos (Real.sqrt_pos.2 (mul_pos h.small.1 h.small.2.1))
  have hpt : ((1 - d : ℝ) : ℂ) + (t₀ + β + (s.2 - s.1) : ℝ) * Complex.I =
      eastPoint (t₀ + β) ⟨s.2 - s.1, d⟩ := by
    apply Complex.ext <;> simp [d]
  refine Isotopy.stripGap_eq hc hw ⟨hd0, hd.trans_le hr⟩
    (t := t₀ + β + (s.2 - s.1)) ?_ fun c hc' => ?_
  · rw [← image_union, hpt]
    exact fun h' => (h.ncard_fibre (hold _ ⟨by simp; linarith, by simp; linarith⟩) hg).1 h' rfl
  · rw [← image_union]
    refine (h.ncard_fibre (hold c ⟨by linarith [hc'.1], hc'.2.le⟩) hg).2 fun e => ?_
    rw [e, eastPoint_re] at hc'
    exact lt_irrefl _ hc'.1

end East.DoublePair.IsGlued

end BorderedFloer.Isotopy
