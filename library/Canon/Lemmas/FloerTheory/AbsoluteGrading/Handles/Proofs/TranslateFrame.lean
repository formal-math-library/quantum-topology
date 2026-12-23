/-
The translates of a diagram after a one-handle with a circle across the band.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PointedHandle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Translate
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.BandCoordinate
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.CancellingShift
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.HandleFamilies
import Canon.Lemmas.FloerAnalysis.HS.BandCrossing

/-!
# The frame of the translates after a handle

In the band `G` of the two new circles a circle `c` is one fibre.  The other upper circles are
cores of bands in which the other lower circles are fibres, and a system `c'` consists of `c` and
the graphs of a small sine.  Then the three systems are a triple of a two-handle on one component.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsTranslateFrame`: the frame.
* `FloerTheory.AbsoluteGrading.halfBand G`: the band of half the width.

## Main results

* `FloerTheory.AbsoluteGrading.IsTranslateFrame.isTwoHandleTriple`: the triple.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsDiagramFamily bandCurve wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The band of half the width. -/
def halfBand {S : Type} (G : ℝ × ℝ → S) (p : ℝ × ℝ) : S :=
  G (p.1, p.2 / 2)

/-- The half of a band is a band. -/
theorem isBand_halfBand {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) : IsBand (halfBand G) := by
  let M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ)⁻¹ (by norm_num)))
  have hM : halfBand G = G ∘ M := funext fun p => by
    show G (p.1, p.2 / 2) = G (p.1, (2 : ℝ)⁻¹ * p.2)
    rw [div_eq_inv_mul]
  have hlt : ∀ p : ℝ × ℝ, |p.2| < 1 → |p.2 / 2| < 1 := fun p hp => by
    rw [abs_div, abs_two]
    linarith [abs_nonneg p.2]
  exact
    { contMDiff := hM ▸ hG.contMDiff.comp M.contDiff.contMDiff
      periodic := fun s t => hG.periodic s _
      isLocalDiffeomorphAt := fun p hp => hM ▸
        (M.toDiffeomorph.isLocalDiffeomorph p).comp 𝓘(ℝ, ℂ) S
          (hG.isLocalDiffeomorphAt (M p) (by
            show |(2 : ℝ)⁻¹ * p.2| < 1
            rw [← div_eq_inv_mul]
            exact hlt p hp))
      injective := fun p q hp hq h => by
        obtain ⟨h2, h1⟩ := hG.injective (p.1, _) (q.1, _) (hlt p hp) (hlt q hq) h
        exact ⟨by simp only at h2; linarith, h1⟩ }

/-- The middle of a band is closed. -/
theorem isClosed_middle {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} :
    IsClosed (G '' {p | |p.2| ≤ r}) := by
  have h : G '' {p | |p.2| ≤ r} = G '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => abs_le.2 hp.2)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs, he⟩ := (show Periodic (fun s => G (s, p.2)) (2 * π) from fun s =>
      hG.periodic s p.2).exists_mem_Ico₀ Real.two_pi_pos p.1
    exact ⟨(s, p.2), ⟨Ico_subset_Icc_self hs, abs_le.1 hp⟩, he.symm⟩
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed

/-- The new circles are the core and the wave of the band `G`, `c` is a fibre of it; the other
upper circles are cores of bands `B`, in which the other lower circles are the fibres at the levels
`L`; `c'` consists of `c` and the graphs of `η sin (s - φ)`. -/
structure IsTranslateFrame (E : PointedDiagram) (a b : Fin E.d) (G : ℝ × ℝ → E.Surface)
    (c : Circle → E.Surface) {m : ℕ} (κ ι : Option (Fin m) ≃ Fin E.d)
    (B : Fin m → ℝ × ℝ → E.Surface) (L : Fin m → Fin m → Set ℝ) (φ η : ℝ)
    (c' : Fin E.d → Circle → E.Surface) : Prop where
  /-- There is one basepoint. -/
  k_eq : E.k = 1
  /-- The band of the new circles. -/
  band : IsTranslateBand E a b G
  /-- The numbering of the lower circles. -/
  lower_none : κ none = a
  /-- The numbering of the upper circles. -/
  upper_none : ι none = b
  /-- It misses the other circles and the basepoint. -/
  disjoint :
    Disjoint (range c) (range E.w ∪ (otherCircles E.lower ∅ a ∪ otherCircles E.upper ∅ b))
  /-- In the middle of the band it is one fibre. -/
  fibre : range c ∩ G '' {p | |p.2| ≤ 1 / 2} = G '' ({π / 2} ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  /-- The other bands miss the band, the circle and the basepoint. -/
  bands : IsBandFamily (G '' {p | |p.2| ≤ 1 / 2} ∪ range c ∪ range E.w) B
  /-- The other upper circles are their cores. -/
  core : ∀ j, range (E.upper (ι (some j))) = range fun s => B j (s, 0)
  /-- The other lower circles are fibres. -/
  radial : ∀ j i (p : ℝ × ℝ), |p.2| < 1 → (B j p ∈ range (E.lower (κ (some i))) ↔ p.1 ∈ L j i)
  /-- The levels are isolated. -/
  discrete : ∀ j i, ∀ x ∈ L j i, ∀ᶠ y in 𝓝 x, y ∈ L j i → y = x
  /-- The sine is not zero at the levels. -/
  phase : ∀ j i, ∀ s ∈ L j i, Real.sin (s - φ) ≠ 0
  /-- The amplitude is small. -/
  amplitude : η ∈ Ioo (0 : ℝ) (1 / 2)
  /-- The translated circles are embedded. -/
  isSmoothEmbedding_translate : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i)
  /-- It contains the circle. -/
  range_last : range (c' b) = range c
  /-- Its other circles are graphs. -/
  graph : ∀ j, range (c' (ι (some j))) = range fun s => B j (s, η * Real.sin (s - φ))

namespace IsTranslateFrame

variable {E : PointedDiagram} {a b : Fin E.d} {G : ℝ × ℝ → E.Surface} {c : Circle → E.Surface}
  {m : ℕ} {κ ι : Option (Fin m) ≃ Fin E.d} {B : Fin m → ℝ × ℝ → E.Surface}
  {L : Fin m → Fin m → Set ℝ} {φ η : ℝ} {c' : Fin E.d → Circle → E.Surface}
  (h : IsTranslateFrame E a b G c κ ι B L φ η c')

include h

/-- The height of the graphs is small. -/
theorem abs_height_le (s : ℝ) : |η * Real.sin (s - φ)| ≤ η := by
  rw [abs_mul, abs_of_pos h.amplitude.1]
  exact mul_le_of_le_one_right h.amplitude.1.le (Real.abs_sin_le_one _)

/-- The height of the graphs is below one. -/
theorem abs_height_lt (s : ℝ) : |η * Real.sin (s - φ)| < 1 :=
  (h.abs_height_le s).trans_lt (by linarith [h.amplitude.2])

/-- The new circles lie in the middle of the band. -/
theorem subset_middle :
    range (E.lower a) ⊆ G '' {p | |p.2| ≤ 1 / 2} ∧
      range (E.upper b) ⊆ G '' {p | |p.2| ≤ 1 / 2} := by
  rw [h.band.range_core, h.band.range_wave]
  refine ⟨range_subset_iff.2 fun s => mem_image_of_mem G (by simp),
    range_subset_iff.2 fun s => mem_image_of_mem G ?_⟩
  show |wave (1 / 4, 0) s| ≤ 1 / 2
  exact (Isotopy.abs_wave_le _ s).trans (by norm_num)

/-- In one of the other bands only the other lower circles are met, at their levels. -/
theorem exists_level {j : Fin m} {p : ℝ × ℝ} (hp : |p.2| < 1) {k : Fin E.d}
    (hk : B j p ∈ range (E.lower k)) : ∃ i, k = κ (some i) ∧ p.1 ∈ L j i := by
  obtain ⟨(- | i), rfl⟩ := κ.surjective k
  · exact (h.bands.notMem j p hp (Or.inl (Or.inl (h.subset_middle.1 (h.lower_none ▸ hk))))).elim
  · exact ⟨i, rfl, (h.radial j i p hp).1 hk⟩

/-- In one of the other bands only its core is an upper circle. -/
theorem eq_of_mem_upper {j : Fin m} {p : ℝ × ℝ} (hp : |p.2| < 1) {k : Fin E.d}
    (hk : B j p ∈ range (E.upper k)) : k = ι (some j) ∧ p.2 = 0 := by
  obtain ⟨(- | i), rfl⟩ := ι.surjective k
  · exact (h.bands.notMem j p hp (Or.inl (Or.inl (h.subset_middle.2 (h.upper_none ▸ hk))))).elim
  · rw [h.core] at hk
    obtain ⟨s, hs⟩ := hk
    obtain rfl := h.bands.eq_of_apply_eq i j (s, 0) p (by simp) hp hs
    exact ⟨rfl, ((h.bands.isBand i).injective (s, 0) p (by simp) hp hs).1.symm⟩

/-- In one of the other bands only its graph is a translated circle. -/
theorem eq_of_mem_translate {j : Fin m} {p : ℝ × ℝ} (hp : |p.2| < 1) {k : Fin E.d}
    (hk : B j p ∈ range (c' k)) : k = ι (some j) ∧ p.2 = η * Real.sin (p.1 - φ) := by
  obtain ⟨(- | i), rfl⟩ := ι.surjective k
  · rw [h.upper_none, h.range_last] at hk
    exact (h.bands.notMem j p hp (Or.inl (Or.inr hk))).elim
  · rw [h.graph] at hk
    obtain ⟨s, hs⟩ := hk
    obtain rfl := h.bands.eq_of_apply_eq i j (s, _) p (h.abs_height_lt s) hp hs
    exact ⟨rfl, HS.eq_apply_of_band_eq (h.bands.isBand i)
      (h := fun t => η * Real.sin (t - φ))
      (fun t => by simp [add_sub_right_comm, Real.sin_add_two_pi]) hp (h.abs_height_lt s) hs.symm⟩

/-- A lower circle runs vertically in the other bands. -/
theorem runsInBand_lower {j : Fin m} {p : ℝ × ℝ} (hp : |p.2| < 1) {k : Fin E.d}
    (hk : B j p ∈ range (E.lower k)) : RunsInBand (B j) (E.lower k) p (0, 1) := by
  obtain ⟨i, rfl, hi⟩ := h.exists_level hp hk
  refine runsInBand_of_fibre (h.bands.isBand j) (E.lower_isSmoothEmbedding _) hp hk ?_
  filter_upwards [continuous_fst.continuousAt.eventually (h.discrete j i p.1 hi),
    (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)]
    with q h1 h2 hq
  exact h1 ((h.radial j i q h2).1 hq)

/-- An upper circle runs along the core of its band. -/
theorem runsInBand_upper (j : Fin m) (s : ℝ) :
    RunsInBand (B j) (E.upper (ι (some j))) (s, 0) (1, 0) := by
  refine runsInBand_of_graph (h.bands.isBand j) (E.upper_isSmoothEmbedding _) (w := fun _ => 0)
    (by simp) (h.core j ▸ mem_range_self s) ?_ (hasDerivAt_const _ _)
  filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))] with q hq hm
  exact (h.eq_of_mem_upper hq hm).2

/-- A translated circle runs along its graph. -/
theorem runsInBand_translate (j : Fin m) (s : ℝ) :
    RunsInBand (B j) (c' (ι (some j))) (s, η * Real.sin (s - φ)) (1, η * Real.cos (s - φ)) := by
  refine runsInBand_of_graph (h.bands.isBand j) (h.isSmoothEmbedding_translate _)
    (w := fun t => η * Real.sin (t - φ)) (h.abs_height_lt s) (h.graph j ▸ mem_range_self s) ?_ ?_
  · filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |((s, η * Real.sin (s - φ)) : ℝ × ℝ).2| < 1 from h.abs_height_lt s))]
      with q hq hm
    exact (h.eq_of_mem_translate hq hm).2
  · simpa using (((hasDerivAt_id s).sub_const φ).sin).const_mul η

/-- The band of half the width reads the circle as the fibre at a quarter turn. -/
theorem mem_circle_iff {p : ℝ × ℝ} (hp : |p.2| < 1) :
    halfBand G p ∈ range c ↔ ∃ k : ℤ, p.1 = π / 2 + k * (2 * π) := by
  have hp' : |p.2 / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    linarith
  constructor
  · intro hc
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := h.fibre.subset ⟨hc, mem_image_of_mem G hp'⟩
    obtain ⟨-, k, hk⟩ := h.band.isBand.injective (p.1, p.2 / 2) q
      (lt_of_le_of_lt hp' (by norm_num)) (lt_of_le_of_lt (abs_le.2 hq2) (by norm_num)) hq.symm
    simp only [mem_singleton_iff] at hq1
    exact ⟨k, by simp only at hk; linarith⟩
  · rintro ⟨k, hk⟩
    rw [halfBand, hk, h.band.isBand.periodic_int]
    exact (h.fibre.superset (mem_image_of_mem G ⟨mem_singleton _, abs_le.1 hp'⟩)).1

/-- The last translated circle runs vertically in the band of half the width, at a quarter
turn. -/
theorem runsInBand_last {t : ℝ} (ht : |t| < 1) :
    RunsInBand (halfBand G) (c' (ι none)) (π / 2, t) (0, 1) := by
  have hk : halfBand G (π / 2, t) ∈ range c := (h.mem_circle_iff ht).2 ⟨0, by simp⟩
  refine runsInBand_of_fibre (isBand_halfBand h.band.isBand) (h.isSmoothEmbedding_translate _) ht
    (by rwa [h.upper_none, h.range_last]) ?_
  filter_upwards [continuous_fst.continuousAt.eventually
      (eventually_abs_sub_lt (π / 2) Real.two_pi_pos),
    (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)]
    with q h1 h2 hq
  rw [h.upper_none, h.range_last] at hq
  obtain ⟨l, hl⟩ := (h.mem_circle_iff h2).1 hq
  have h3 : |(l : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [hl, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    linarith
  have h0 : |l| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
  rw [hl, Int.abs_lt_one_iff.1 h0]
  simp

/-- The new lower circle runs along the core of the band of half the width. -/
theorem runsInBand_core (s : ℝ) :
    RunsInBand (halfBand G) (E.lower a) (s, 0) (1, 0) := by
  refine runsInBand_of_graph (isBand_halfBand h.band.isBand) (E.lower_isSmoothEmbedding _)
    (w := fun _ => 0) (by simp) ?_ ?_ (hasDerivAt_const _ _)
  · rw [h.band.range_core]
    exact ⟨s, by simp [halfBand]⟩
  filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))] with q hq hm
  rw [h.band.range_core] at hm
  obtain ⟨u, hu⟩ := hm
  exact ((isBand_halfBand h.band.isBand).injective (u, 0) q (by simp) hq
    (by simpa [halfBand] using hu)).1.symm

/-- The new upper circle runs along the wave in the band of half the width. -/
theorem runsInBand_wave (s : ℝ) :
    RunsInBand (halfBand G) (E.upper b) (s, 1 / 2 * Real.sin (s - 0))
      (1, 1 / 2 * Real.cos (s - 0)) := by
  have hlt : ∀ u : ℝ, |1 / 2 * Real.sin (u - 0)| < 1 := fun u => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_sin_le_one (u - 0)]
  have hwave : ∀ u, halfBand G (u, 1 / 2 * Real.sin (u - 0)) = G (u, wave (1 / 4, 0) u) :=
    fun u => by simp only [halfBand, wave, sub_zero]; congr 2; ring
  refine runsInBand_of_graph (isBand_halfBand h.band.isBand) (E.upper_isSmoothEmbedding _)
    (w := fun u => 1 / 2 * Real.sin (u - 0)) (hlt s) ?_ ?_ ?_
  · rw [h.band.range_wave, hwave]
    exact mem_range_self s
  · filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |((s, 1 / 2 * Real.sin (s - 0)) : ℝ × ℝ).2| < 1 from hlt s))]
      with q hq hm
    rw [h.band.range_wave] at hm
    obtain ⟨u, hu⟩ := hm
    simp only at hu
    rw [← hwave] at hu
    exact HS.eq_apply_of_band_eq (isBand_halfBand h.band.isBand)
      (h := fun u => 1 / 2 * Real.sin (u - 0)) (fun t => by simp [Real.sin_add_two_pi]) hq
      (hlt u) hu.symm
  · simpa only [id_eq, mul_one] using (((hasDerivAt_id s).sub_const 0).sin).const_mul (1 / 2)

/-- The circle meets of the lower circles the new one alone, at the quarter turn of the core. -/
theorem lower_of_mem_circle {k : Fin E.d} {x : E.Surface} (hx : x ∈ range (E.lower k))
    (hc : x ∈ range c) : k = a ∧ x = halfBand G (π / 2, 0) := by
  have hk : k = a := by
    by_contra hne
    exact disjoint_left.1 h.disjoint hc (Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hne, hx⟩))))
  subst hk
  rw [h.band.range_core] at hx
  obtain ⟨s, rfl⟩ := hx
  have hs : halfBand G (s, 0) = G (s, 0) := by simp [halfBand]
  obtain ⟨l, hl⟩ := (h.mem_circle_iff (p := (s, 0)) (by simp)).1 (hs.symm ▸ hc)
  simp only at hl
  refine ⟨rfl, ?_⟩
  show G (s, 0) = _
  rw [← hs, hl, (isBand_halfBand h.band.isBand).periodic_int]

/-- The circle meets of the upper circles the new one alone, at the crest of the wave. -/
theorem upper_of_mem_circle {k : Fin E.d} {x : E.Surface} (hx : x ∈ range (E.upper k))
    (hc : x ∈ range c) : k = b ∧ x = halfBand G (π / 2, 1 / 2) := by
  have hk : k = b := by
    by_contra hne
    exact disjoint_left.1 h.disjoint hc (Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨k, hne, hx⟩))))
  subst hk
  rw [h.band.range_wave] at hx
  obtain ⟨s, rfl⟩ := hx
  have hs : halfBand G (s, 2 * wave (1 / 4, 0) s) = G (s, wave (1 / 4, 0) s) := by
    simp only [halfBand]; congr 2; ring
  obtain ⟨l, hl⟩ := (h.mem_circle_iff (p := (s, 2 * wave (1 / 4, 0) s)) (by
    simp only [wave, zero_mul, add_zero, abs_mul, abs_two]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [Real.abs_sin_le_one s])).1 (hs.symm ▸ hc)
  simp only at hl
  refine ⟨rfl, ?_⟩
  show G (s, wave (1 / 4, 0) s) = _
  rw [← hs, hl, (isBand_halfBand h.band.isBand).periodic_int]
  congr 2
  simp [wave, Real.sin_add_int_mul_two_pi]
  norm_num

/-- The lower circles cross the translated ones transversally. -/
theorem isTransversePair_lower : IsTransversePair E.lower c' := by
  intro i k s t hst
  obtain ⟨(- | j), rfl⟩ := ι.surjective k
  · have hc : E.lower i s ∈ range c :=
      h.range_last ▸ h.upper_none ▸ hst ▸ mem_range_self t
    obtain ⟨rfl, hx⟩ := h.lower_of_mem_circle (mem_range_self s) hc
    have hp : |((π / 2, (0 : ℝ)) : ℝ × ℝ).2| < 1 := by simp
    exact (h.runsInBand_core _).crossingSign_ne_zero (isBand_halfBand h.band.isBand) hp
      (h.runsInBand_last hp) (by norm_num) hx (hst.symm.trans hx)
  · obtain ⟨u, hu⟩ : c' (ι (some j)) t ∈ range fun u => B j (u, η * Real.sin (u - φ)) :=
      h.graph j ▸ mem_range_self t
    have hp := h.abs_height_lt u
    exact (h.runsInBand_lower (p := (u, _)) hp ⟨s, hst.trans hu.symm⟩).crossingSign_ne_zero
      (h.bands.isBand j) hp (h.runsInBand_translate j u) (by simp) (hst.trans hu.symm) hu.symm

/-- The upper circles cross the translated ones transversally. -/
theorem isTransversePair_upper : IsTransversePair E.upper c' := by
  intro i k s t hst
  obtain ⟨(- | j), rfl⟩ := ι.surjective k
  · have hc : E.upper i s ∈ range c :=
      h.range_last ▸ h.upper_none ▸ hst ▸ mem_range_self t
    obtain ⟨rfl, hx⟩ := h.upper_of_mem_circle (mem_range_self s) hc
    have hp : |((π / 2, (1 / 2 : ℝ)) : ℝ × ℝ).2| < 1 := by norm_num
    have hw := h.runsInBand_wave (π / 2)
    simp only [sub_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero] at hw
    exact hw.crossingSign_ne_zero (isBand_halfBand h.band.isBand) hp (h.runsInBand_last hp)
      (by norm_num) hx (hst.symm.trans hx)
  · obtain ⟨u, hu⟩ : c' (ι (some j)) t ∈ range fun u => B j (u, η * Real.sin (u - φ)) :=
      h.graph j ▸ mem_range_self t
    have hp := h.abs_height_lt u
    obtain ⟨rfl, h0⟩ := h.eq_of_mem_upper (p := (u, _)) hp ⟨s, hst.trans hu.symm⟩
    have hup := h.runsInBand_upper j u
    have hcos : η * Real.cos (u - φ) ≠ 0 := by
      refine mul_ne_zero h.amplitude.1.ne' fun hc => ?_
      have h1 := Real.sin_sq_add_cos_sq (u - φ)
      rw [hc, (mul_eq_zero.1 h0).resolve_left h.amplitude.1.ne'] at h1
      simp at h1
    simp only at h0
    refine hup.crossingSign_ne_zero (h.bands.isBand j) (by simp)
      (w := (1, η * Real.cos (u - φ))) ?_ (by simpa using hcos) ?_ ?_
    · have := h.runsInBand_translate j u
      rwa [h0] at this
    · rw [← h0]; exact hst.trans hu.symm
    · rw [← h0]; exact hu.symm

/-- No point lies on circles of all three systems. -/
theorem inter_eq_empty :
    Manifold3.circleSet E.lower ∩ Manifold3.circleSet E.upper ∩ Manifold3.circleSet c' = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hxa, hxb⟩, hxc⟩ => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxa
  obtain ⟨j, hj⟩ := mem_iUnion.1 hxb
  obtain ⟨k, hk⟩ := mem_iUnion.1 hxc
  obtain ⟨(- | n), rfl⟩ := ι.surjective k
  · rw [h.upper_none, h.range_last] at hk
    have h1 := (h.lower_of_mem_circle hi hk).2
    rw [(h.upper_of_mem_circle hj hk).2] at h1
    have := ((isBand_halfBand h.band.isBand).injective (π / 2, 1 / 2) (π / 2, 0) (by norm_num)
      (by simp) h1).1
    norm_num at this
  · rw [h.graph] at hk
    obtain ⟨u, rfl⟩ := hk
    obtain ⟨-, h0⟩ := h.eq_of_mem_upper (p := (u, _)) (h.abs_height_lt u) hj
    obtain ⟨l, -, hl⟩ := h.exists_level (p := (u, _)) (h.abs_height_lt u) hi
    exact h.phase n l u hl ((mul_eq_zero.1 h0).resolve_left h.amplitude.1.ne')

/-- The upper circles and their translates meet only in partners. -/
theorem disjoint_translate {i k : Fin E.d} (hki : k ≠ i) :
    Disjoint (range (E.upper i)) (range (c' k)) := by
  refine disjoint_left.2 fun x hx hk => ?_
  obtain ⟨(- | j), rfl⟩ := ι.surjective k
  · rw [h.upper_none, h.range_last] at hk
    exact hki (h.upper_none.trans (h.upper_of_mem_circle hx hk).1.symm)
  · rw [h.graph] at hk
    obtain ⟨u, rfl⟩ := hk
    exact hki (h.eq_of_mem_upper (p := (u, _)) (h.abs_height_lt u) hx).1.symm

/-- The crest of the wave lies on the new upper circle and on the circle across the band. -/
theorem crest_mem : halfBand G (π / 2, 1 / 2) ∈ range (E.upper b) ∩ range (c' b) := by
  refine ⟨?_, ?_⟩
  · rw [h.band.range_wave]
    exact ⟨π / 2, by simp [halfBand, wave]; norm_num⟩
  · rw [h.range_last]
    exact (h.mem_circle_iff (by norm_num)).2 ⟨0, by simp⟩

/-- The small shift as a wave. -/
theorem range_bandCurve_shift (j : Fin m) :
    range (bandCurve B (SmallTranslate.shift η φ) j) = range (c' (ι (some j))) := by
  rw [h.bands.range_bandCurve, h.graph]
  simp only [SmallTranslate.wave_shift]

/-- **The subordinate position**: one framing and translates. -/
theorem hasSubordinatePosition (l : Fin E.k) :
    HasSubordinatePosition E.upper c' (E.w l) 1 := by
  refine ⟨Equiv.refl _, {b}, Finset.card_singleton b, fun i k hik => h.disjoint_translate hik,
    fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hi
    refine ncard_eq_one.2 ⟨halfBand G (π / 2, 1 / 2), Subset.antisymm (fun x hx => ?_)
      (singleton_subset_iff.2 h.crest_mem)⟩
    exact (h.upper_of_mem_circle hx.1 (h.range_last ▸ hx.2)).2
  · obtain ⟨(- | j), rfl⟩ := ι.surjective i
    · exact absurd (Finset.mem_singleton.2 h.upper_none) hi
    have hw : |(SmallTranslate.shift η φ).1| + |(SmallTranslate.shift η φ).2| < 1 :=
      (SmallTranslate.abs_shift_le h.amplitude.1.le φ).trans_lt (by linarith [h.amplitude.2])
    have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
    have hcore : range (bandCurve B 0 j) = range (E.upper (ι (some j))) := by
      rw [h.bands.range_bandCurve_zero, h.core]
    have hT := isTranslatePair_bandCurve h.bands h0 hw
      (SmallTranslate.shift_ne_zero h.amplitude.1 φ).symm
    refine ⟨?_, ?_⟩
    · rw [Equiv.refl_apply, ← h.range_bandCurve_shift, ← hcore]
      exact hT.meetTwice j
    obtain ⟨F, hF, hF0, hF1, hFQ⟩ := hT.homotopic j
    -- the change of parameter from the core to the circle
    let e₁ := ((h.bands.isCircleSystem_waveGraph h0).isSmoothEmbedding_circleDescent j).isEmbedding
    let e₂ := (E.upper_isSmoothEmbedding (ι (some j))).isEmbedding
    set τ : Circle ≃ₜ Circle :=
      (e₂.toHomeomorph.trans (Homeomorph.setCongr hcore.symm)).trans e₁.toHomeomorph.symm
    have hτ : ∀ u, bandCurve B 0 j (τ u) = E.upper (ι (some j)) u := fun u =>
      congrArg Subtype.val (e₁.toHomeomorph.apply_symm_apply
        ((e₂.toHomeomorph.trans (Homeomorph.setCongr hcore.symm)) u))
    refine ⟨fun p => F (p.1, τ p.2),
      hF.comp (continuous_fst.prodMk (τ.continuous.comp continuous_snd)),
      fun u => (hF0 _).trans (hτ u), fun u v e => ?_, ?_, fun p hp => ?_⟩
    · simp only [hF1] at e
      exact τ.injective (((h.bands.isCircleSystem_waveGraph hw).isSmoothEmbedding_circleDescent
        j).isEmbedding.injective e)
    · simp only [hF1, Equiv.refl_apply, ← h.range_bandCurve_shift]
      exact τ.surjective.range_comp (bandCurve B (SmallTranslate.shift η φ) j)
    · rcases hp with hp | hp | hp
      · exact hFQ (p.1, τ p.2) (Or.inl (Or.inl (Or.inr ⟨l, hp.symm⟩)))
      · obtain hp | hp := hp
        · exact hp
        obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
        obtain ⟨(- | i), rfl⟩ := ι.surjective k
        · exact hFQ (p.1, τ p.2)
            (Or.inl (Or.inl (Or.inl (Or.inl (h.subset_middle.2 (h.upper_none ▸ hp))))))
        · refine hFQ (p.1, τ p.2) (Or.inl (Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, ?_, ?_⟩))))
          · exact fun e : i = j => hk (by rw [e])
          · rw [h.bands.range_bandCurve_zero, ← h.core]
            exact hp
      · obtain hp | hp := hp
        · exact hp
        obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
        obtain ⟨(- | i), rfl⟩ := ι.surjective k
        · rw [h.upper_none, h.range_last] at hp
          exact hFQ (p.1, τ p.2) (Or.inl (Or.inl (Or.inl (Or.inr hp))))
        · refine hFQ (p.1, τ p.2) (Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, ?_, ?_⟩)))
          · exact fun e : i = j => hk (by rw [e]; rfl)
          · rwa [h.range_bandCurve_shift]

/-- **The triple of a two-handle** on one component. -/
theorem isTwoHandleTriple (hs : IsDiagramFamily E c') (l : Fin E.k) :
    IsTwoHandleTriple E.lower E.upper c' (E.w l) 1 := by
  have hd : E.genus = E.d := by
    have := E.d_add_one
    rw [h.k_eq] at this
    omega
  refine ⟨⟨hd ▸ E.isOfType,
    isAttachingFamily_of_isDiagramFamily h.k_eq (Isotopy.isDiagramFamily_lower E) l,
    isAttachingFamily_of_isDiagramFamily h.k_eq (Isotopy.isDiagramFamily_upper E) l,
    isAttachingFamily_of_isDiagramFamily h.k_eq hs l, fun i j s t hst => ?_,
    h.isTransversePair_lower, h.isTransversePair_upper, h.inter_eq_empty⟩,
    h.hasSubordinatePosition l⟩
  exact SmallTranslate.crossingSign_ne_zero (E.transverse i j s t hst)

/-- The new lower circle meets the translated system once, on the circle across the band. -/
theorem ncard_inter_lower : (range (E.lower a) ∩ range (c' b)).ncard = 1 := by
  refine ncard_eq_one.2 ⟨halfBand G (π / 2, 0), Subset.antisymm (fun x hx => ?_)
    (singleton_subset_iff.2 ⟨?_, ?_⟩)⟩
  · exact (h.lower_of_mem_circle hx.1 (h.range_last ▸ hx.2)).2
  · rw [h.band.range_core]
    exact ⟨π / 2, by simp [halfBand]⟩
  · rw [h.range_last]
    exact (h.mem_circle_iff (by simp)).2 ⟨0, by simp⟩

/-- **The number of the translates**: a class of triangles at a corner with torsion has the number
`-1/2`. -/
theorem hasTriangleShift_neg_half (hs : IsDiagramFamily E c') {x : E.Generator}
    (hx : IsTorsionAt E x) (l : Fin E.k)
    {θ v₀ : SymmetricProductSpace E.Surface E.d}
    (hθ : θ ∈ torus (range ∘ E.upper) ∩ torus (range ∘ c'))
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c'))
      x.1 θ v₀) :
    HasTriangleShift (E.w l) 1 ψ (-1 / 2) := by
  classical
  have hidx : ∀ i : {j // j ≠ b}, ∃ n, ι (some n) = i.1 := fun i => by
    obtain ⟨(- | n), hn⟩ := ι.surjective i.1
    · exact absurd (hn.symm.trans h.upper_none) i.2
    · exact ⟨n, hn⟩
  choose e he using hidx
  have hH : IsBandFamily (G '' {p | |p.2| ≤ 1 / 2} ∪ range c ∪ range E.w) fun i => B (e i) :=
    ⟨fun i => h.bands.isBand _, fun i j p q hp hq hpq => Subtype.ext (by
      rw [← he i, ← he j, h.bands.eq_of_apply_eq _ _ p q hp hq hpq]),
      fun i => h.bands.notMem _⟩
  have hw : |(SmallTranslate.shift η φ).1| + |(SmallTranslate.shift η φ).2| < 1 :=
    (SmallTranslate.abs_shift_le h.amplitude.1.le φ).trans_lt (by linarith [h.amplitude.2])
  refine h.band.hasTriangleShift_neg_half h.k_eq (h.isTwoHandleTriple hs l) h.ncard_inter_lower
    (fun j hj => disjoint_left.2 fun x hx hx' => ?_) hx hH (Or.inr ⟨l, rfl⟩) (v := 0)
    (v' := SmallTranslate.shift η φ) (by simp) hw
    (SmallTranslate.shift_ne_zero h.amplitude.1 φ).symm (fun i => ?_) (fun i => ?_)
    (fun i q hq hq' => ?_) hθ ψ
  · obtain ⟨(- | n), rfl⟩ := ι.surjective j
    · exact hj h.upper_none
    rw [h.graph] at hx'
    obtain ⟨u, rfl⟩ := hx'
    exact h.bands.notMem n (u, _) (h.abs_height_lt u) (Or.inl (Or.inl (h.subset_middle.1 hx)))
  · rw [← he i, h.core]
    exact ((hH.range_bandCurve 0 i).trans (by simp [wave])).symm
  · rw [← he i, h.graph, hH.range_bandCurve]
    simp only [SmallTranslate.wave_shift]
  · rcases hq' with hq' | hq'
    · exact h.bands.notMem _ q hq (Or.inl (Or.inl (h.subset_middle.2 hq')))
    · exact h.bands.notMem _ q hq (Or.inl (Or.inr (h.range_last ▸ hq')))

end IsTranslateFrame

end FloerTheory.AbsoluteGrading

end
