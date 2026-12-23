/-
Flat framed links in an open part of a manifold.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.FlatCrossing.StandardPlaces
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Flat framed links in an open part of a manifold

Tubes in an open subset of a manifold are tubes of this subset.  A framed link in the subset is flat
in the tubes there if and only if it is flat in the manifold.

## Main results

* `FurtherNotions.FlatCrossing.IsTubes.exists_opens`: the tubes.
* `FurtherNotions.FlatCrossing.IsTubes.isCompact_preimage`: compact parts of tubes.
* `FurtherNotions.FlatCrossing.IsFlat.exists_opens`, `FurtherNotions.FlatCrossing.IsFlat.of_opens`: the
  framed links.
-/

open scoped Manifold ContDiff
open Function Set Skein TopologicalSpace

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {U : Opens M} {e : ι → ℂ × ℝ → M}

/-- Tubes in an open subset are tubes of this subset. -/
theorem IsTubes.exists_opens {O : Set (ℂ × ℝ)} (he : IsTubes I O e) (hO : IsOpen O)
    (hn : O.Nonempty) (hU : ∀ i, ∀ q ∈ O, e i q ∈ U) :
    ∃ e' : ι → ℂ × ℝ → U, IsTubes I O e' ∧ ∀ i, ∀ q ∈ O, (e' i q : M) = e i q := by
  classical
  obtain ⟨q₀, hq₀⟩ := hn
  let e' : ι → ℂ × ℝ → U := fun i q =>
    if h : e i q ∈ U then ⟨e i q, h⟩ else ⟨e i q₀, hU i q₀ hq₀⟩
  have he' : ∀ i, ∀ q ∈ O, (e' i q : M) = e i q := fun i q hq => by simp [e', hU i q hq]
  refine ⟨e', ⟨fun i q hq => ?_, fun i j q hq q' hq' h => he.eq_of_eq i j q hq q' hq' ?_⟩, he'⟩
  · have : Nonempty U := ⟨e' i q⟩
    have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) U (e' i q))
      ((Diffeomorph.refl I U ∞).isLocalDiffeomorph (e' i q))
      (Filter.Eventually.of_forall fun u => leftInverse_invFun Subtype.val_injective u)
    rw [he' i q hq] at h1
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((he.isLocalDiffeomorphAt i q hq).comp _ _ h1) ?_
    filter_upwards [hO.mem_nhds hq] with q' hq'
    exact (congrArg (invFun _) (he' i q' hq').symm).trans
      (leftInverse_invFun Subtype.val_injective _)
  · rw [← he' i q hq, ← he' j q' hq', h]

/-- Read in the tubes, a compact subset of their union is compact. -/
theorem IsTubes.isCompact_preimage {O : Set (ℂ × ℝ)} (he : IsTubes I O e) (hO : IsOpen O)
    {K : Set M} (hK : IsCompact K) (hKe : K ⊆ ⋃ i, e i '' O) (i : ι) :
    IsCompact {q ∈ O | e i q ∈ K} := by
  have ho : ∀ j, ∀ W ⊆ O, IsOpen W → IsOpen (e j '' W) := fun j W hW hWo =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hWo fun q hq =>
      he.isLocalDiffeomorphAt j q (hW hq)
  have hf : Topology.IsOpenEmbedding (e i ∘ (Subtype.val : O → ℂ × ℝ)) :=
    .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun q =>
        (he.isLocalDiffeomorphAt i q q.2).contMDiffAt.continuousAt.comp continuousAt_subtype_val)
      (fun q q' h => Subtype.ext (he.eq_of_eq i i q q.2 q' q'.2 h).2) fun W hW => by
        rw [image_comp]
        exact ho i _ (Subtype.coe_image_subset O W) (hO.isOpenMap_subtype_val W hW)
  have h := (hf.isInducing.isCompact_preimage' (K := K \ ⋃ j ≠ i, e j '' O)
    (hK.diff (isOpen_biUnion fun j _ => ho j O subset_rfl hO)) ?_).image continuous_subtype_val
  · convert h using 1
    ext q
    constructor
    · rintro ⟨hq, hqK⟩
      refine ⟨⟨q, hq⟩, ⟨hqK, fun hj => ?_⟩, rfl⟩
      obtain ⟨j, hj, q', hq', h⟩ := mem_iUnion₂.1 hj
      exact hj (he.eq_of_eq j i q' hq' q hq h).1
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq.1⟩
  · rintro y ⟨hy, hyj⟩
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 (hKe hy)
    obtain rfl : j = i := by_contra fun h => hyj (mem_iUnion₂.2 ⟨j, h, mem_image_of_mem _ hq⟩)
    exact ⟨⟨q, hq⟩, rfl⟩

/-- A segment of the real line between `0` and `1` lies in the annulus. -/
theorem ofReal_mem_annulus {p q : ℝ} (hp : 0 < p) (hq : q < 1) {u : ℝ} (hu : u ∈ Icc p q) :
    (u : ℂ) ∈ annulus := by
  rw [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (hp.le.trans hu.1)]
  exact ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩

variable {D : Set ℂ} {e' : ι → ℂ × ℝ → U} {a m r : ℝ} {N : ι → ℕ} (hr : 0 < r)
  (hmD : ∀ u ∈ Icc (m - r) (m + r), (u : ℂ) ∈ D)

include hr hmD in
/-- The strips of a cable in a segment of the region `D` are over `D`. -/
theorem cableStrand_mem {n : ℕ} (k : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ((m + r * cableStrand n k t : ℝ) : ℂ) ∈ D := by
  obtain ⟨h1, h2⟩ := cablePlace_mem (m := m) hr k
  have h3 : 0 ≤ r / (2 * n) := by positivity
  have h4 : m + r * cableStrand n k t = m + r * cableCentre n k + r / (2 * n) * t := by
    rw [cableStrand]
    ring
  rw [h4]
  exact hmD _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

include hr hmD
variable (he : ∀ i, ∀ v ∈ D, ∀ z ∈ Icc (-a) a, (e' i (v, z) : M) = e i (v, z))
include he

/-- **A framed link in an open subset** that is flat in tubes of the manifold is flat in the tubes
of the subset. -/
theorem IsFlat.exists_opens {J : FramedLink I M} (hJ : IsFlat D e a m r N J)
    (hU : (J : Set M) ⊆ U) :
    ∃ J' : FramedLink I U, Subtype.val '' (J' : Set U) = J ∧ IsFlat D e' a m r N J' := by
  obtain ⟨n, b, hb, hJb, h⟩ := hJ.exists_bands
  obtain ⟨b', hb', hbb⟩ := hb.exists_opens fun i s t ht => hU (hJb.ge ⟨i, s, t, ht, rfl⟩)
  have := J.isManifold
  have := J.t2Space
  have hJ' : Subtype.val '' bandSet b' = (J : Set M) := (image_val_bandSet hbb).trans hJb.symm
  refine ⟨⟨bandSet b', n, b', hb', rfl⟩, hJ', fun i v hv z hz => ?_, n, b', hb', rfl,
    fun i k => ?_⟩
  · rw [← hJ.mem_iff i v hv z hz, ← hJ', ← he i v hv z hz]
    exact (Subtype.val_injective.mem_set_image).symm
  · obtain ⟨j, τ, κ, σ, h1, h2, h3⟩ := h i k
    refine ⟨j, τ, κ, σ, h1, h2, fun z hz t ht => Subtype.ext ?_⟩
    rw [hbb _ _ _ (by rw [abs_mul, h2, one_mul]; exact abs_le.2 ht), h3 z hz t ht,
      he i _ (cableStrand_mem hr hmD k ht) z hz]

/-- A framed link of an open subset that is flat in the tubes there is flat in the manifold. -/
theorem IsFlat.of_opens {J' : FramedLink I U} (hJ' : IsFlat D e' a m r N J') {J : FramedLink I M}
    (h : Subtype.val '' (J' : Set U) = J) : IsFlat D e a m r N J := by
  obtain ⟨n, b, hb, hJb, h'⟩ := hJ'.exists_bands
  refine ⟨fun i v hv z hz => ?_, n, _, hb.subtype_val, ?_, fun i k => ?_⟩
  · rw [← hJ'.mem_iff i v hv z hz, ← h, ← he i v hv z hz]
    exact Subtype.val_injective.mem_set_image
  · rw [← h, hJb]
    exact image_val_bandSet fun _ _ _ _ => rfl
  · obtain ⟨j, τ, κ, σ, h1, h2, h3⟩ := h' i k
    refine ⟨j, τ, κ, σ, h1, h2, fun z hz t ht => ?_⟩
    rw [h3 z hz t ht, he i _ (cableStrand_mem hr hmD k ht) z hz]

end FurtherNotions.FlatCrossing
