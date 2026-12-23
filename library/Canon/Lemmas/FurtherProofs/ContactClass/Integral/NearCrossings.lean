/-
Crossings with waves and with thin slid families are near those with their cores.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates

/-!
# Crossings near those of the cores

A closed set meets small waves in bands, and thin slid families whose arc it misses, only near the
points in which it meets the cores.

## Main results

* `FurtherProofs.ContactClass.eventually_inter_bandCurve_subset`: waves.
* `FurtherProofs.ContactClass.eventually_inter_thinFamily_subset`: thin families.
-/

open Set Function Filter Topology Manifold3 FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- Curves that depend continuously on a parameter stay in an open set for a short time. -/
private theorem eventually_forall_mem {E T X : Type*} [TopologicalSpace E] [TopologicalSpace T]
    [CompactSpace T] [TopologicalSpace X] {f : E × T → X} {e : E}
    (hf : ∀ t, ContinuousAt f (e, t)) {O : Set X} (hO : IsOpen O) (h : ∀ t, f (e, t) ∈ O) :
    ∀ᶠ x in 𝓝 e, ∀ t, f (x, t) ∈ O := by
  simpa using isCompact_univ.eventually_forall_of_forall_eventually
    fun t _ => (hf t).eventually_mem (hO.mem_nhds (h t))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {K A U : Set S}

/-- **Small waves** meet a closed set near its points on the cores. -/
theorem eventually_inter_bandCurve_subset {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily K G)
    (hA : IsClosed A) (hU : IsOpen U) (h : A ∩ circleSet (bandCurve G 0) ⊆ U) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), A ∩ circleSet (bandCurve G v) ⊆ U := by
  have key : ∀ i, ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ t : Icc (0 : ℝ) (2 * π),
      G i (t, wave v t) ∈ U ∪ Aᶜ := fun i => by
    refine eventually_forall_mem (f := fun p : (ℝ × ℝ) × Icc (0 : ℝ) (2 * π) =>
      G i (p.2, wave p.1 p.2)) (fun t => ?_) (hU.union hA.isOpen_compl) fun t => ?_
    · refine ((hG.isBand i).contMDiff.continuous.comp ?_).continuousAt
      unfold wave
      fun_prop
    · by_cases hp : G i (t, wave 0 t) ∈ A
      · refine Or.inl (h ⟨hp, mem_iUnion.2 ⟨i, ?_⟩⟩)
        rw [hG.range_bandCurve]
        exact ⟨t, rfl⟩
      · exact Or.inr hp
  filter_upwards [eventually_all.2 key] with v hv
  rintro p ⟨hpA, hp⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  rw [hG.range_bandCurve] at hi
  obtain ⟨t, rfl⟩ := hi
  have hper : Periodic (waveGraph G v i) (2 * π) := fun t => by
    show G i (t + 2 * π, wave v (t + 2 * π)) = _
    rw [periodic_wave, (hG.isBand i).periodic]
    rfl
  obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  change waveGraph G v i t ∈ A at hpA
  show waveGraph G v i t ∈ U
  rw [e] at hpA ⊢
  exact (hv i ⟨t', Ico_subset_Icc_self ht'⟩).resolve_right fun h => h hpA

omit [ChartedSpace ℂ S] in
/-- The image of a round circle depends continuously on the diameter. -/
private theorem eventually_image_roundCircle_subset {ψ : ℂ → S} {O : Set ℂ} (hO : IsOpen O)
    (hψ : ContinuousOn ψ O) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hab : a 0 < b 0) (h0 : roundCircle (a 0) (b 0) ⊆ O) (hU : IsOpen U)
    (h : ψ '' roundCircle (a 0) (b 0) ⊆ U) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ψ '' roundCircle (a η) (b η) ⊆ U := by
  rw [← range_roundCurve hab] at h0 h
  have hc : Continuous fun p : ℝ × Circle => roundCurve (a p.1) (b p.1) p.2 := by
    unfold roundCurve
    fun_prop
  filter_upwards [eventually_forall_mem (f := fun p : ℝ × Circle =>
      ψ (roundCurve (a p.1) (b p.1) p.2)) (e := 0) (fun u => ContinuousAt.comp
        (f := fun p : ℝ × Circle => roundCurve (a p.1) (b p.1) p.2)
        (hψ.continuousAt (hO.mem_nhds (h0 ⟨u, rfl⟩))) hc.continuousAt) hU
        fun u => h ⟨_, ⟨u, rfl⟩, rfl⟩, ha.continuousAt.eventually_lt hb.continuousAt hab]
    with η hη hlt
  rw [← range_roundCurve hlt]
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact hη u

variable [RiemannSurface S] [CompactSpace S]

/-- **Thin slid families** meet a closed set off the arc near its points on the cores. -/
theorem eventually_inter_thinFamily_subset (B : SlideFrame S d K) (hA : IsClosed A)
    (hseg : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) A)
    (hU : IsOpen U) (h : A ∩ circleSet B.coreCurve ⊆ U) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), A ∩ circleSet (thinFamily B ν η) ⊆ U := by
  have hV : IsOpen (U ∪ Aᶜ) := hU.union hA.isOpen_compl
  have hcore : ∀ l, range (B.coreCurve l) ⊆ U ∪ Aᶜ := fun l p hp => by
    by_cases hpA : p ∈ A
    exacts [Or.inl (h ⟨hpA, mem_iUnion.2 ⟨l, hp⟩⟩), Or.inr hpA]
  have hc : ContinuousOn B.chart B.window :=
    B.isDisc.contMDiffOn.continuousOn.mono B.window_subset
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_thinZone (B := B) (hc.isOpen_inter_preimage B.isOpen_window
    hA.isOpen_compl) fun z hz => ⟨segment_subset_window B hz,
      fun hzA => disjoint_left.1 hseg (mem_image_of_mem _ hz) hzA⟩
  have hband : A ∩ circleSet (bandCurve B.shell 0) ⊆ U := by
    refine (inter_subset_inter_right A (iUnion_mono fun l => ?_)).trans h
    rw [B.isBandFamily_shell.range_bandCurve_zero, B.range_coreCurve]
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have ho : roundCircle B.shape.oldLeft B.shape.oldRight ⊆ B.window := by
    rw [← range_roundCurve B.shape.old_lt]
    exact B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith, le_add_of_nonneg_right (mul_nonneg (by norm_num) hδ.le)⟩))
          (Or.inl (Or.inr
          ⟨sub_le_self _ (mul_nonneg (by norm_num) hδ.le), by linarith⟩))
  have hk : roundCircle B.shape.keptLeft B.shape.keptRight ⊆ B.window := by
    rw [← range_roundCurve B.shape.kept_lt]
    exact B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, le_add_of_nonneg_right (mul_nonneg (by norm_num) hδ.le)⟩))
          (Or.inr
          ⟨sub_le_self _ (mul_nonneg (by norm_num) hδ.le), by linarith⟩)
  have hmove : ∀ {a b : ℝ} (a' b' : ℝ), a < b → roundCircle a b ⊆ B.window →
      B.chart '' roundCircle a b ⊆ U ∪ Aᶜ →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), B.chart '' roundCircle (a + a' * η) (b + b' * η) ⊆ U ∪ Aᶜ :=
    fun {a b} a' b' hab hw hc' => nhdsWithin_le_nhds (eventually_image_roundCircle_subset
      B.isOpen_window hc (a := fun η => a + a' * η) (b := fun η => b + b' * η) (by fun_prop)
      (by fun_prop) (by simpa using hab) (by simpa using hw) hV (by simpa using hc'))
  have ho' := (range_coreCurve_round (B := B)).1 ▸ hcore B.slid
  have hk' := (range_coreCurve_round (B := B)).2 ▸ hcore B.kept
  have hwave : ∀ᶠ η in 𝓝[>] (0 : ℝ), A ∩ circleSet (bandCurve B.shell (η, 0)) ⊆ U :=
    nhdsWithin_le_nhds ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl
      |>.eventually (eventually_inter_bandCurve_subset B.isBandFamily_shell hA hU hband))
  filter_upwards [Ioo_mem_nhdsGT hν₀] with ν hν
  filter_upwards [hzone ν hν, hwave, hmove 1 ν B.shape.old_lt ho ho',
    hmove (-1) 1 B.shape.kept_lt hk hk', hmove (1 / 2) (1 / 2) B.shape.kept_lt hk hk']
    with η ⟨P, hz⟩ h₁ h₂ h₃ h₄
  rintro p ⟨hpA, hp⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hp
  by_cases hs : l = B.slid
  · subst hs
    rw [thinFamily_slid] at hl
    obtain ⟨u, rfl⟩ := hl
    have hoff : thinCurve B ν η u ∉ B.window ∩ B.chart ⁻¹' Aᶜ := fun h => h.2 hpA
    rcases (hz _ hoff).1.1 ⟨u, rfl⟩ with h | h
    · exact (h₂ ⟨_, by simpa using h, rfl⟩).resolve_right fun h => h hpA
    · exact (h₃ ⟨_, by simpa [sub_eq_add_neg] using h, rfl⟩).resolve_right fun h => h hpA
  by_cases hk : l = B.kept
  · subst hk
    rw [thinFamily_kept, range_comp, range_roundCurve (by linarith [B.shape.kept_lt])] at hl
    refine (h₄ ?_).resolve_right fun h => h hpA
    convert hl using 3 <;> ring
  · rw [thinFamily_other B _ _ hs hk] at hl
    exact h₁ ⟨hpA, mem_iUnion.2 ⟨l, hl⟩⟩

end FurtherProofs.ContactClass

end
