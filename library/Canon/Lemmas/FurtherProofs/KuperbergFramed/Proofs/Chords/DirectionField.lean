/-
Fields between the directions of two charts.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.ChordVelocity
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.ChordField

/-!
# Fields between the directions of two charts

Two charts with the same source on a compact manifold have the same direction of coordinates up to
homotopy: points which move in this direction of the second chart, and which are pushed away from
some planes, have chords in the first chart, and these are fields without zeros.

## Main results

* `exists_directionField`: the fields. Near the boundary of the source of the charts they are sums
  of non-negative multiples of the two directions and of the velocity of the pushed points.
-/

open Set Metric Filter Function Topology Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {w w' : OpenPartialHomeomorph M VecThree} {u : VecThree} {Y : M → M → M}

/-- **Fields between the directions of two charts.** The points `q` of the common source of two
charts move in the direction `u` of the second chart and are pushed by the map `Y q`. Their chords
in the first chart give fields without zeros between the direction `u` of the first chart and that
of the second one, if near the boundary of the source they never point against `u`. -/
theorem exists_directionField [T2Space M] [CompactSpace M]
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hs : w'.source = w.source) (hu : u ≠ 0)
    (hH : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hY : ∀ q₀, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ κ D, IsPush ψ κ D ∧
      ∀ᶠ q in 𝓝 q₀, ∀ z, Y q z = pushPoint ψ κ D q z)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source)
    (hend : ∀ q ∈ w.source, 0 < inner ℝ u (w (Y q (liftPoint w' u (2, q))) - w q))
    (hloop : ∀ p ∉ w.source, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ l : ℝ, 0 < l →
      ¬ Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0)
        (𝓝 (-(l • u))) ∧
      ∀ s ∈ Ioc (0 : ℝ) 2, w (Y q (liftPoint w' u (s, q))) - w q ≠ -(l • u)) :
    ∃ V : ℝ × M → VecThree, ContinuousOn V (Icc 0 1 ×ˢ w.source) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ w.source, V (t, q) ≠ 0) ∧ (∀ q ∈ w.source, V (0, q) = u) ∧
      (∀ q ∈ w.source, V (1, q) = fderiv ℝ (w ∘ w'.symm) (w' q) u) ∧
      (∀ q ∈ w.source, (∀ s ∈ Ioc (0 : ℝ) 2, Y q (liftPoint w' u (s, q)) = liftPoint w' u (s, q) ∧
        w (liftPoint w' u (s, q)) = w q + s • u) → ∀ t ∈ Icc (0 : ℝ) 1, V (t, q) = u) ∧
      ∀ p ∉ w.source, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∃ Z,
        Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, V (t, q) ∈ segment ℝ Z u ∪
            segment ℝ Z (fderiv ℝ (w ∘ w'.symm) (w' q) u) := by
  have hlift : ContinuousOn (liftPoint w' u) (Ici 0 ×ˢ w.source) := by
    refine w'.continuousOn_symm.comp ?_ fun x hx => hH _ (w'.map_source (hs ▸ hx.2)) _ hx.1
    exact ((w'.continuousOn.mono hs.ge).comp continuousOn_snd fun x hx => hx.2).add
      (continuousOn_fst.smul continuousOn_const)
  have hliftU : ∀ s : ℝ, 0 ≤ s → ∀ q ∈ w.source, liftPoint w' u (s, q) ∈ w.source :=
    fun s h0 q hq => hs ▸ w'.map_target (hH _ (w'.map_source (hs ▸ hq)) s h0)
  have hlift0 : ∀ s : ℝ, 0 ≤ s → ∀ q ∈ w.source, w' (liftPoint w' u (s, q)) = w' q + s • u :=
    fun s h0 q hq => w'.right_inv (hH _ (w'.map_source (hs ▸ hq)) s h0)
  have hvel : ∀ q ∈ w.source, ∃ Z, Tendsto (fun x : ℝ × M =>
      x.1⁻¹ • (w (Y x.2 (liftPoint w' u x)) - w x.2)) (𝓝[Ioc 0 2 ×ˢ w.source] (0, q)) (𝓝 Z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • fderiv ℝ (w ∘ w'.symm) (w' q) u + t • Z ≠ 0 := fun q hq => by
    obtain ⟨ψ, hψ, κ, D, hp, hev⟩ := hY q
    have hne : (𝓝[Ioc 0 2 ×ˢ w.source] ((0 : ℝ), q)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioc (by norm_num)]
      exact ⟨⟨le_rfl, zero_le_two⟩, subset_closure hq⟩
    obtain ⟨Z, hZ, hZt⟩ := hp.exists_chordVelocity hψ hw hw' hq (hs ▸ hq) hu
      (l := 𝓝[Ioc 0 2 ×ˢ w.source] (0, q)) nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun x hx => hx.1.1)
    refine ⟨Z, hZ.congr' ?_, hZt⟩
    filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.eventually hev)] with x hx
    rw [hx]
  choose! Z hZ hZt using hvel
  have hZ' : ∀ q ∈ w.source, Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q))
      (𝓝[>] 0) (𝓝 (Z q)) := fun q hq => by
    refine (hZ q hq).comp (f := fun s : ℝ => (s, q)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((Continuous.prodMk_left q).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT two_pos] with s hs using ⟨hs, hq⟩
  have hy : ContinuousOn (fun x : ℝ × M => Y x.2 (liftPoint w' u x)) (Ioc 0 2 ×ˢ w.source) :=
      fun x hx => by
    obtain ⟨ψ, hψ, κ, D, hp, hev⟩ := hY x.2
    have h1 := hp.continuous_pushPoint.continuousAt.comp_continuousWithinAt (f := fun x : ℝ × M =>
      (x.2, liftPoint w' u x)) (continuousWithinAt_snd.prodMk ((hlift x ⟨hx.1.1.le, hx.2⟩).mono
        (prod_mono_left fun s (hs : s ∈ Ioc (0 : ℝ) 2) => hs.1.le)))
    refine h1.congr_of_eventuallyEq ?_ (hev.self_of_nhds _)
    filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.eventually hev)] with x hx using hx _
  have hne : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ q ∈ w.source, w (Y q (liftPoint w' u (s, q))) ≠ w q :=
      fun s hs q hq h0 => by
    have h1 := w.injOn (hYU q hq _ (hliftU s hs.1.le q hq)) hq h0
    obtain ⟨ψ, hψ, κ, D, hp, hev⟩ := hY q
    rw [hev.self_of_nhds] at h1
    have h2 := hlift0 s hs.1.le q hq
    rw [hp.eq_of_pushPoint_eq h1, left_eq_add] at h2
    exact smul_ne_zero hs.1.ne' hu h2
  have hZ0 : ∀ q ∈ w.source, Z q ≠ 0 := fun q hq => by
    simpa using hZt q hq 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨V, hV, hV0, hVZ, hVu, hVs, hVb⟩ := exists_chordField w.open_source w.continuousOn hy
    (fun s hs q hq => hYU q hq _ (hliftU s hs.1.le q hq)) hne hZ hZ0 hend fun p hp => by
      filter_upwards [hloop p hp] with q hq hqU l hl
      rcases hl.eq_or_lt with rfl | hl
      · rw [zero_smul, neg_zero]
        exact ⟨hZ0 q hqU, fun s hs => sub_ne_zero.2 (hne s hs q hqU)⟩
      · exact ⟨fun h0 => (hq hqU l hl).1 (h0 ▸ hZ' q hqU), (hq hqU l hl).2⟩
  have hat : ∀ q ∈ w.source, ContMDiffAt (𝓡 3) (𝓡 3) ∞ w q := fun q hq =>
    (contMDiffOn_of_mem_maximalAtlas hw).contMDiffAt (w.open_source.mem_nhds hq)
  have hW : ContinuousOn (fun q => fderiv ℝ (w ∘ w'.symm) (w' q) u) w.source := by
    have h1 : ContDiffOn ℝ ∞ (w ∘ w'.symm) w'.target := contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas hw).comp (contMDiffOn_symm_of_mem_maximalAtlas hw')
        fun x hx => hs ▸ w'.map_target hx)
    exact ((h1.continuousOn_fderiv_of_isOpen w'.open_target (by simp)).clm_apply
      continuousOn_const).comp (w'.continuousOn.mono hs.ge) fun q hq => w'.map_source (hs ▸ hq)
  have hk1 : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (1 - 2 * t) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.1])⟩
  have hk2 : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (2 * t - 1) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ w.source,
      (V (max 0 (1 - 2 * t), q) + max 0 (2 * t - 1) • (fderiv ℝ (w ∘ w'.symm) (w' q) u - V (0, q)) =
        V (max 0 (1 - 2 * t), q)) ∨
      V (max 0 (1 - 2 * t), q) + max 0 (2 * t - 1) • (fderiv ℝ (w ∘ w'.symm) (w' q) u - V (0, q)) =
        (1 - max 0 (2 * t - 1)) • Z q + max 0 (2 * t - 1) • fderiv ℝ (w ∘ w'.symm) (w' q) u :=
    fun t ht q hq => by
      rcases le_total (2 * t) 1 with h1 | h1
      · rw [max_eq_left (b := 2 * t - 1) (by linarith), zero_smul, add_zero]
        exact Or.inl rfl
      · rw [max_eq_left (b := 1 - 2 * t) (by linarith), hVZ q hq]
        exact Or.inr (by module)
  refine ⟨fun x => V (max 0 (1 - 2 * x.1), x.2) + max 0 (2 * x.1 - 1) •
    (fderiv ℝ (w ∘ w'.symm) (w' x.2) u - V (0, x.2)), ?_, fun t ht q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq hqs t ht => ?_, fun p hp => ?_⟩
  · have h1 := hV.comp (f := fun x : ℝ × M => (max 0 (1 - 2 * x.1), x.2)) (by fun_prop)
      fun x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ w.source) => ⟨hk1 x.1 hx.1, hx.2⟩
    have h2 := hV.comp (f := fun x : ℝ × M => ((0 : ℝ), x.2)) (by fun_prop)
      fun x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ w.source) => ⟨⟨le_rfl, zero_le_one⟩, hx.2⟩
    have h3 := hW.comp (f := fun x : ℝ × M => x.2) (by fun_prop)
      fun x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ w.source) => hx.2
    have h4 : Continuous fun x : ℝ × M => max 0 (2 * x.1 - 1) := by fun_prop
    exact h1.add (h4.continuousOn.smul (h3.sub h2))
  · rcases hcases t ht q hq with h1 | h1
    · exact h1.trans_ne (hV0 _ (hk1 t ht) q hq)
    · have h2 := hZt q hq (1 - max 0 (2 * t - 1)) ⟨by linarith [(hk2 t ht).2],
        by linarith [(hk2 t ht).1]⟩
      rw [sub_sub_cancel, add_comm, ← h1] at h2
      exact h2
  · have h1 : max 0 (1 - 2 * (0 : ℝ)) = 1 := by norm_num
    have h2 : max 0 (2 * (0 : ℝ) - 1) = 0 := by norm_num
    simp only [h1, h2, zero_smul, add_zero, hVu q hq]
  · have h1 : max 0 (1 - 2 * (1 : ℝ)) = 0 := by norm_num
    have h2 : max 0 (2 * (1 : ℝ) - 1) = 1 := by norm_num
    simp only [h1, h2, one_smul, add_sub_cancel]
  · have h1 : ∀ t ∈ Icc (0 : ℝ) 1, V (t, q) = u := hVs q hq fun s hs => by
      rw [(hqs s hs).1, (hqs s hs).2, add_sub_cancel_left]
    have h2 : fderiv ℝ (w ∘ w'.symm) (w' q) u = u := by
      have h3 : Tendsto (fun s : ℝ => (s, q)) (𝓝[>] 0) (𝓝 (0, q)) :=
        ((Continuous.prodMk_left q).tendsto 0).mono_left nhdsWithin_le_nhds
      have hq' : q ∈ w'.source := hs ▸ hq
      refine tendsto_nhds_unique (tendsto_slope_of_chart hw' hq' ((hat q hq).of_le (by simp))
        ((tendsto_liftPoint hq' u le_rfl).comp h3) (tendsto_const_nhds (x := q))
        ((tendsto_slope_liftPoint hq' u nhdsWithin_le_nhds (l := 𝓝[Ioi 0 ×ˢ univ] (0, q))
          (eventually_mem_nhdsWithin.mono fun x hx => hx.1)).comp (tendsto_nhdsWithin_iff.2
            ⟨h3, eventually_mem_nhdsWithin.mono fun s hs => ⟨hs, trivial⟩⟩)))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioc_mem_nhdsGT two_pos] with s hs
      show u = s⁻¹ • (w (liftPoint w' u (s, q)) - w q)
      rw [(hqs s hs).2, add_sub_cancel_left, inv_smul_smul₀ hs.1.ne']
    simp only [h1 _ (hk1 t ht), h1 0 ⟨le_rfl, zero_le_one⟩, h2, sub_self, smul_zero, add_zero]
  · filter_upwards [hVb p hp] with q hq hqU
    refine ⟨Z q, hZ' q hqU, fun t ht => ?_⟩
    rcases hcases t ht q hqU with h1 | h1
    · obtain ⟨m, hm, h2⟩ := hq hqU _ (hk1 t ht)
      exact Or.inl ⟨1 - m, m, by linarith [hm.2], hm.1, by ring, (h1.trans h2).symm⟩
    · exact Or.inr ⟨1 - max 0 (2 * t - 1), max 0 (2 * t - 1), by linarith [(hk2 t ht).2],
        (hk2 t ht).1, by ring, h1.symm⟩

end FurtherProofs.KuperbergFramed
