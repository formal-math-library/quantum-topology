/-
A motion of the ring from the reflected crossing of two sheets to the sheets which are joined.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPath
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ZeroMotion

/-!
# Motions of the ring

A family of diffeomorphisms with compact support in the ring carries the zeros of one function to
those of another one.  The zeros near the boundary do not move.

## Main definition

* `FurtherProofs.PropertyP.IsRingMotion f g Θ`: the motion `Θ` carries the zeros of `g` to those
  of `f`.

## Main results

* `FurtherProofs.PropertyP.IsRingMotion.exists_symm`: the motion back.
* `FurtherProofs.PropertyP.exists_isRingMotion`: the reflected crossing and the holes which are
  joined.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smaller closed ring is compact. -/
theorem isCompact_ring (r : ℝ) : IsCompact {q | q.1 ≠ 0 ∧ ringHeight q ≤ r ^ 2} := by
  let S : Set (ℂ × ℂ) := ({u | Real.exp (-|r|) ≤ ‖u‖} ∩ Metric.closedBall 0 (Real.exp |r|)) ×ˢ
    Metric.closedBall 0 |r|
  have hS : IsCompact S := (((isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)).prod (isCompact_closedBall _ _))
  have hS0 : S ⊆ {q | q.1 ≠ 0} := fun q hq => norm_ne_zero_iff.1
    ((Real.exp_pos _).trans_le hq.1.1).ne'
  convert hS.of_isClosed_subset ((contDiffOn_ringHeight.continuousOn.mono
    hS0).preimage_isClosed_of_isClosed hS.isClosed (isClosed_Iic (a := r ^ 2)))
    inter_subset_left using 1
  ext q
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun h => ⟨hS0 h.1, h.2⟩⟩
  rw [ringHeight] at h2
  have h3 : |Real.log ‖q.1‖| ≤ |r| := sq_le_sq.1 (by linarith [sq_nonneg ‖q.2‖])
  have h4 : ‖q.2‖ ≤ |r| := by
    rw [← abs_norm]
    exact sq_le_sq.1 (by linarith [sq_nonneg (Real.log ‖q.1‖)])
  have h5 := norm_pos_iff.2 h1
  exact ⟨⟨(Real.le_log_iff_exp_le h5).1 (abs_le.1 h3).1, mem_closedBall_zero_iff.2
    ((Real.log_le_iff_le_exp h5).1 (abs_le.1 h3).2)⟩, mem_closedBall_zero_iff.2 h4⟩

/-- **A motion of the ring** which carries the zeros of `g` to those of `f`. -/
structure IsRingMotion (f g : ℂ × ℂ → ℂ) (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) : Prop where
  isSupportedFamily : IsSupportedFamily (ring 2) Θ
  eq_zero_iff {t : ℝ} {q : ℂ × ℂ} : q ∈ ring 3 → 2 < ringHeight q → (f (Θ t q) = 0 ↔ f q = 0)
  apply_one_eq_zero_iff {q : ℂ × ℂ} : q ∈ ring 3 → (f (Θ 1 q) = 0 ↔ g q = 0)
  isSquareTimes : IsSquareTimes (ring 3 ∩ {q | g q ≠ 0}) g fun q => f (Θ 1 q)

theorem IsSquareTimes.comp {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {U : Set W}
    {V : Set W'} {F G : W → ℂ} {u : W' → W} (h : IsSquareTimes U F G) (hu : ContinuousOn u V)
    (hUV : MapsTo u V U) : IsSquareTimes V (fun w => F (u w)) fun w => G (u w) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨fun w => r (u w), hr.comp hu hUV, fun w hw => h _ (hUV hw)⟩

theorem ring_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : ring r ⊆ ring s := fun _ hq =>
  ⟨hq.1, hq.2.trans_le (pow_le_pow_left₀ hr h 2)⟩

/-- The motion back. -/
theorem IsRingMotion.exists_symm {f g : ℂ × ℂ → ℂ} {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (h : IsRingMotion f g Θ) : ∃ Θ', IsRingMotion g f Θ' := by
  have h23 : ring 2 ⊆ ring 3 := ring_mono zero_le_two (by norm_num)
  obtain ⟨Ω, hΩ, hΘΩ⟩ := h.isSupportedFamily.exists_inverse
  obtain ⟨hΘ, hΘ0, -, C, hC, hC2, hΘC⟩ := h.isSupportedFamily
  have hΩ3 := (hΩ.mono h23).mapsTo 1
  have hΘ3 := (h.isSupportedFamily.mono h23).mapsTo
  have h1 : ∀ q ∈ ring 3, g (Ω 1 q) = 0 ↔ f q = 0 := fun q hq => by
    rw [← h.apply_one_eq_zero_iff (hΩ3 hq), (hΘΩ 1 q).2]
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => 1 - p.1 := contDiff_const.sub contDiff_fst
  refine ⟨fun t q => Ω 1 (Θ (1 - t) q), ⟨(hΩ.contDiff 1).comp (hΘ.comp (h2.prodMk contDiff_snd)),
    fun q => ?_, ⟨fun t q => Ω (1 - t) (Θ 1 q), hΩ.1.comp (h2.prodMk
      ((h.isSupportedFamily.contDiff 1).comp contDiff_snd)), fun t q => ?_⟩, C, hC, hC2,
    fun t q hq => ?_⟩, fun {t q} hq h2 => ?_, fun {q} hq => ?_, ?_⟩
  · simp only [sub_zero, (hΘΩ 1 q).1]
  · simp only [(hΘΩ 1 _).2, (hΘΩ (1 - t) _).1, (hΘΩ (1 - t) _).2, (hΘΩ 1 _).1, and_self]
  · have h2 := (hΘΩ 1 q).1
    rw [hΘC 1 q hq] at h2
    simp only [hΘC _ q hq, h2]
  · rw [h1 _ (hΘ3 _ hq), h.eq_zero_iff hq h2, ← h.apply_one_eq_zero_iff hq, h.eq_zero_iff hq h2]
  · simp only [sub_self, hΘ0, h1 q hq]
  · have h2 := h.isSquareTimes.comp (V := ring 3 ∩ {q | f q ≠ 0}) (u := Ω 1)
      (hΩ.contDiff 1).continuous.continuousOn fun q hq => ⟨hΩ3 hq.1, (h1 q hq.1).not.2 hq.2⟩
    simp only [(hΘΩ 1 _).2] at h2
    simpa only [sub_self, hΘ0] using h2.symm

/-- **The motion from the crossing**, which is reflected, to the holes which are joined. -/
theorem exists_isRingMotion :
    ∃ Θ, IsRingMotion (fun q => crossingHole (ringFlip q)) smoothHole Θ := by
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ' : ∀ t, Real.smoothTransition t ∈ Ioo (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [(hσ t).1], by linarith [(hσ t).2]⟩
  have h23 : ring 2 ⊆ ring 3 := ring_mono zero_le_two (by norm_num)
  let G : ℝ × (ℂ × ℂ) → ℂ := fun p => ringPath (Real.smoothTransition p.1) p.2
  let L : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ringHeight q ≤ (3 / 2) ^ 2}
  have hL2 : L ⊆ ring 2 := fun q hq => ⟨hq.1, hq.2.trans_lt (by norm_num)⟩
  have htime : ∀ {f : ℝ × (ℂ × ℂ) → ℂ × ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℂ) => f (Real.smoothTransition p.1, p.2) := fun hf =>
    (contDiffOn_univ.1 (contMDiffOn_time_prod_iff.1 (contMDiffOn_univ.2 hf))).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφL, hφψ⟩ := exists_zeroMotion (I := 𝓘(ℝ, ℂ × ℂ)) (U := ring 3)
    (K := {q | q.1 ≠ 0 ∧ ringHeight q ≤ √2 ^ 2}) (L := L) (G := G)
    isLocalFrameOn_ringFrame (isOpen_ring 3) (contMDiffOn_time_prod_iff.2
      (contDiffOn_ringPath.mono fun p hp => ⟨hp.1, hp.2.1⟩)) (fun t q hq h => by
        rw [mfderiv_eq_fderiv]
        exact surjective_fderiv_ringPath hq.1 h) (isCompact_ring _).isClosed
    (fun q hq => interior_maximal (s := L) (t := ring (3 / 2)) (fun q hq => ⟨hq.1, hq.2.le⟩)
      (isOpen_ring _) ⟨hq.1, hq.2.trans_lt (by norm_num)⟩) (isCompact_ring _)
    (hL2.trans h23) fun s t q hq hqK h => by
      have h1 : 2 < ringHeight q := not_le.1 fun h1 =>
        hqK ⟨hq.1, h1.trans (Real.sq_sqrt zero_le_two).ge⟩
      have h2 := ringPath_eq_smoothHole h1 (hσ s) h
      exact (h2 _).trans ((h2 _).symm.trans h)
  have hS : IsSupportedFamily (ring 2) fun t q => ψ (Real.smoothTransition t, q) := by
    refine ⟨htime hψ, fun q => ?_, ⟨fun t q => φ (Real.smoothTransition t, q), htime hφ, fun t q =>
      ⟨(hφψ _ (hσ' t) q).2.1, (hφψ _ (hσ' t) q).1⟩⟩, L, isCompact_ring _, hL2, fun t q hq => ?_⟩
    · have h1 := (hφψ 0 (by norm_num) q).1
      rw [hφ0] at h1
      exact (congrArg (fun s => ψ (s, q)) Real.smoothTransition.zero).trans h1
    · have h1 := (hφψ _ (hσ' t) q).1
      rwa [hφL q (.inl hq) _ (hσ' t)] at h1
  have h1 : ∀ t, ∀ q ∈ ring 3, ringPath (Real.smoothTransition (Real.smoothTransition t)) q = 0 ↔
      ringPath 0 (ψ (Real.smoothTransition t, q)) = 0 := fun t q hq => by
    have h2 := ((hφψ _ (hσ' t) (ψ (Real.smoothTransition t, q))).2.2
      ((hS.mono h23).mapsTo t hq)).2
    rw [(hφψ _ (hσ' t) q).2.1] at h2
    simpa only [G, Real.smoothTransition.zero] using h2
  have h2 : ∀ q ∈ ring 3, smoothHole q = 0 ↔ ringPath 0 (ψ (Real.smoothTransition 1, q)) = 0 :=
    fun q hq => by
      rw [← ringPath_one, ← h1 1 q hq, Real.smoothTransition.one, Real.smoothTransition.one]
  refine ⟨_, hS, fun {t q} hq h3 => ?_, fun {q} hq => ?_, ?_⟩
  · rw [crossingHole_ringFlip_eq_zero, crossingHole_ringFlip_eq_zero, ← h1 t q hq]
    have h4 : ∀ {s t}, s ∈ Icc (0 : ℝ) 1 → ringPath s q = 0 → ringPath t q = 0 := fun hs h =>
      (ringPath_eq_smoothHole h3 hs h _).trans ((ringPath_eq_smoothHole h3 hs h _).symm.trans h)
    exact ⟨h4 (hσ _), h4 (left_mem_Icc.2 zero_le_one)⟩
  · rw [crossingHole_ringFlip_eq_zero, h2 q hq]
  · set σ := Real.smoothTransition
    have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one
    have hψ3 : ∀ q ∈ ring 3, ψ (σ 1, q) ∈ ring 3 := fun q hq => (hS.mono h23).mapsTo 1 hq
    have hψc : Continuous fun q => ψ (σ 1, q) := hψ.continuous.comp (Continuous.prodMk_right _)
    have h3 := IsSquareTimes.of_homotopy (U := ring 3 ∩ {q | smoothHole q ≠ 0})
      (K := fun p => G (σ p.1, φ (σ p.1, ψ (σ 1, p.2)))) (contDiffOn_ringPath.continuousOn.comp
        (((Real.smoothTransition.continuous.comp continuous_fst).prodMk (hφ.continuous.comp
          ((Real.smoothTransition.continuous.comp continuous_fst).prodMk
            (hψc.comp continuous_snd)))).continuousOn) fun p hp => ⟨mem_univ _,
              ((hφψ _ (hσ' p.1) _).2.2 (hψ3 _ hp.2.1)).1.1⟩) fun t _ q hq h => hq.2 ((h2 q hq.1).2
                ((congrArg (fun t => ringPath t (ψ (σ 1, q))) hσ0).symm.trans
                  (((hφψ _ (hσ' t) _).2.2 (hψ3 q hq.1)).2.1 h)))
    have h4 : ∀ q, G (σ 1, φ (σ 1, ψ (σ 1, q))) = smoothHole q := fun q => by
      rw [(hφψ _ (hσ' 1) q).2.1, ← ringPath_one, hσ1]
      exact congrArg (fun t => ringPath t q) hσ1
    have h5 : ∀ q, G (σ 0, φ (σ 0, ψ (σ 1, q))) = ringPath 0 (ψ (σ 1, q)) := fun q => by
      rw [hσ0, hφ0]
      exact congrArg (fun t => ringPath t (ψ (σ 1, q))) hσ0
    simp only [h4, h5] at h3
    exact h3.symm.trans (isSquareTimes_crossingHole.comp (u := fun q => ψ (σ 1, q))
      hψc.continuousOn fun q hq => ⟨(hψ3 q hq.1).1, fun h => hq.2 ((h2 q hq.1).2 h)⟩)

end FurtherProofs.PropertyP
