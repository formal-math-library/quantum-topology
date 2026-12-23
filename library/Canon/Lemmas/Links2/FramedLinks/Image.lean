/-
Images of framed links under maps that are embeddings near them.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Images of framed links

A map that is smooth near a framed link, injective on it, immersive at its points and sends them
to interior points carries the link to a framed link.  The bands of the link can be pushed forward
only near the strips that they are made from, so they are first squeezed into a neighbourhood of
these strips.  Maps that are smooth, injective and immersive everywhere respect isotopy.

## Main results

* `Published2.FramedLinks.exists_squeeze`: a smooth map of the line into a neighbourhood of
  `[-1, 1]` that is the identity near `[-1, 1]`.
* `Published2.FramedLinks.exists_bands_image_of_eventually`: the image is swept out by bands.
* `Published2.FramedLinks.bandIsotopic_image`, `Published2.FramedLinks.isotopicB_image`: a global
  embedding carries isotopies of bands and isotopic links to such.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Published2.FramedLinks

open Skein

/-- The line is mapped smoothly into a neighbourhood of the segment `[-1, 1]`, by a map that is
the identity near the segment. -/
theorem exists_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |t| ≤ 1 → φ =ᶠ[𝓝 t] id) ∧ ∀ t, |φ t| < 1 + ε := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 + ε / 2, 1 + ε, by linarith, by linarith⟩
  refine ⟨fun t => χ t * t, χ.contDiff.mul contDiff_id, fun t ht => ?_, fun t => ?_⟩
  · have h : ∀ᶠ s in 𝓝 t, |s| < 1 + ε / 2 :=
      (continuous_abs.tendsto t).eventually_lt_const (by linarith)
    filter_upwards [h] with s hs
    have h1 : χ s = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hs.le)
    simp [h1]
  · rw [abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge |t| (1 + ε) with h | h
    · exact (mul_le_of_le_one_left (abs_nonneg t) χ.le_one).trans_lt h
    · have h1 : χ t = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact h)
      rw [h1, zero_mul]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A continuous band of period `1` whose strip is sent into an open set sends a wider strip into
it. -/
theorem exists_wider_strip {b : ℝ × ℝ → M} (hb : Continuous b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t)) {U : Set M} (hU : IsOpen U)
    (h : ∀ s t, |t| ≤ 1 → b (s, t) ∈ U) :
    ∃ ε > 0, ∀ s t, |t| < 1 + ε → b (s, t) ∈ U := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open (hU.preimage hb)
    fun p hp => h p.1 p.2 (abs_le.2 hp.2)
  refine ⟨ε, hε, fun s t ht => ?_⟩
  have hs : b (s - ⌊s⌋, t) = b (s, t) := by
    simpa using (show Function.Periodic (fun s => b (s, t)) 1 from
      fun s => hper s t).sub_int_mul_eq (x := s) ⌊s⌋
  rw [← hs]
  refine hεU (mem_thickening_iff.2 ⟨(s - ⌊s⌋, max (-1) (min 1 t)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩)
  · linarith [Int.floor_le s]
  · linarith [Int.lt_floor_add_one s]
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    rw [Real.dist_eq, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor
    · have : max (-1) (min 1 t) < t + ε := max_lt (by linarith) (by
        rcases le_total 1 t with h3 | h3
        · rw [min_eq_left h3]; linarith
        · rw [min_eq_right h3]; linarith)
      linarith
    · rcases le_total 1 t with h3 | h3
      · have : min 1 t ≤ max (-1) (min 1 t) := le_max_right _ _
        rw [min_eq_left h3] at this ⊢
        linarith
      · have : min 1 t ≤ max (-1) (min 1 t) := le_max_right _ _
        rw [min_eq_right h3] at this ⊢
        linarith

/-- **The image of a framed link** under a map that is smooth near the link, injective on it,
immersive at its points and sends them to interior points is swept out by a family of bands. -/
theorem exists_bands_image_of_eventually
    (L : FramedLink I M) {f : M → N} (hf : ∀ᶠ x in 𝓝ˢ (L : Set M), ContMDiffAt I J ∞ f x)
    (hinj : InjOn f L) (hd : ∀ x ∈ L, Function.Injective (mfderiv I J f x))
    (hint : ∀ x ∈ L, J.IsInteriorPoint (f x)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily J b ∧ f '' (L : Set M) = bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  obtain ⟨U, hU, hLU, hfU⟩ := eventually_nhdsSet_iff_exists.1 hf
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ L := fun i s t ht => by
    rw [← SetLike.mem_coe, hL']
    exact ⟨i, s, t, ht, rfl⟩
  choose ε hε hεU using fun i => exists_wider_strip (hb.1 i).continuous (hb.2.1 i) hU
    fun s t ht => hLU (hmem i s t ht)
  choose φ hφ hφ1 hφε using fun i => exists_squeeze (hε i)
  have hφt : ∀ i t, |t| ≤ 1 → φ i t = t := fun i t ht => (hφ1 i t ht).self_of_nhds
  have hsq : ∀ i s t, |t| ≤ 1 →
      (fun p : ℝ × ℝ => f (b i (p.1, φ i p.2))) =ᶠ[𝓝 (s, t)] fun p => f (b i p) :=
    fun i s t ht => by
      have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), φ i p.2 = p.2 :=
        (continuous_snd.tendsto (s, t)).eventually (hφ1 i t ht)
      filter_upwards [h] with p hp
      rw [hp]
  refine ⟨n, fun i p => f (b i (p.1, φ i p.2)), ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩, ?_⟩
  · refine fun p => ContMDiffAt.comp (I' := I) p (hfU _ (hεU i _ _ (hφε i _))) ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, φ i p.2) :=
      contDiff_fst.prodMk ((hφ i).comp contDiff_snd)
    exact ((hb.1 i).comp h1.contMDiff) p
  · simp only
    rw [hb.2.1]
  · rw [(hsq i s t ht).mfderiv_eq]
    have h1 : MDifferentiableAt I J f (b i (s, t)) :=
      (hfU _ (hLU (hmem i s t ht))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t) :=
      (hb.1 i).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => f (b i p)) (s, t) =
        (mfderiv I J f (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) :=
      mfderiv_comp (s, t) h1 h2
    rw [h3]
    exact (hd _ (hmem i s t ht)).comp (hb.2.2.1 i s t ht)
  · simp only [hφt i t ht, hφt j t' ht'] at h
    exact hb.2.2.2.1 i j s t s' t' ht ht' (hinj (hmem i s t ht) (hmem j s' t' ht') h)
  · simp only [hφt i t ht]
    exact hint _ (hmem i s t ht)
  · rw [hL']
    ext y
    constructor
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, by simp only [hφt i t ht]⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, by simp only [hφt i t ht]⟩

/-- **Isotopies and embeddings.**  A map that is smooth, injective and immersive and sends interior
points to interior points carries an isotopy of bands to an isotopy of bands. -/
theorem bandIsotopic_image {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I J f x))
    (hint : ∀ x, I.IsInteriorPoint x → J.IsInteriorPoint (f x)) {L L' : FramedLink I M}
    (h : L.BandIsotopic L') {K K' : FramedLink J N} (hK : (K : Set N) = f '' L)
    (hK' : (K' : Set N) = f '' L') : K.BandIsotopic K' := by
  obtain ⟨n, F, hF, hFu, h0, h1⟩ := h
  refine ⟨n, fun u i p => f (F u i p), fun i => hf.comp (hF i), fun u hu => ?_, ?_, ?_⟩
  · refine (hFu u hu).comp_of_injOn hf hinj.injOn (fun x _ => hd x) ?_
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact hint _ ((hFu u hu).2.2.2.2 i s t ht)
  · rw [hK, h0, bandSet_comp]
  · rw [hK', h1, bandSet_comp]

/-- The points of a framed link are interior points of the manifold. -/
theorem isInteriorPoint_of_mem {L : FramedLink I M} {x : M} (hx : x ∈ L) :
    I.IsInteriorPoint x := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨i, s, t, ht, rfl⟩ : x ∈ bandSet b := hL ▸ hx
  exact hb.2.2.2.2 i s t ht

/-- **Isotopy and embeddings.**  The images of isotopic framed links under a map that is smooth,
injective and immersive and sends interior points to interior points are isotopic. -/
theorem isotopicB_image [IsManifold J ∞ N] [T2Space N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I J f x))
    (hint : ∀ x, I.IsInteriorPoint x → J.IsInteriorPoint (f x)) {L L' : FramedLink I M}
    (h : L.IsotopicB L') {K K' : FramedLink J N} (hK : (K : Set N) = f '' L)
    (hK' : (K' : Set N) = f '' L') : K.IsotopicB K' := by
  have himg : ∀ L₀ : FramedLink I M, ∃ K₀ : FramedLink J N, (K₀ : Set N) = f '' L₀ := fun L₀ =>
    ⟨⟨f '' L₀, exists_bands_image_of_eventually L₀ (.of_forall hf) hinj.injOn (fun x _ => hd x)
      fun x hx => hint x (isInteriorPoint_of_mem hx)⟩, rfl⟩
  induction h generalizing K K' with
  | rel L L' h => exact (bandIsotopic_image hf hinj hd hint h hK hK').isotopic
  | refl L =>
    rw [FramedLink.ext (hK.trans hK'.symm)]
    exact .refl _
  | symm L L' _ ih => exact (ih hK' hK).symm
  | trans L L' L'' _ _ ih₁ ih₂ =>
    obtain ⟨K₀, hK₀⟩ := himg L'
    exact (ih₁ hK hK₀).trans _ _ _ (ih₂ hK₀ hK')

end Published2.FramedLinks
