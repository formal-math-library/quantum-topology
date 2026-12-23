/-
Lemmas only: a frame of a slide with bands so narrow that they miss given points off the
circles before it.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinTop
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.SURG.BandScale

/-!
# Narrow frames

The unit of the round bands and the height of the other bands of the frame of a slide can be
lowered by one factor.  The new frame has the same pants, circles before the slide and corners,
and its bands miss any given closed set off these circles.  So points fixed before the parameters
of the thin family can be kept out of all small regions in the bands, as in the proof of
Ozsváth and Szabó's invariance under handleslides.

## Main results

* `FloerTheory.Slide.exists_narrowFrame`: the narrow frame.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

/-- Scaling the unit scales the height of a round band. -/
theorem roundBand_scale {S : Type*} (ψ : ℂ → S) (k R δ : ℝ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    roundBand ψ k R (τ * δ) p = roundBand ψ k R δ (p.1, τ * p.2) := by
  have h : |τ * p.2| ≤ 1 := by
    rw [abs_mul, abs_of_pos hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hp
  simp only [roundBand, roundPoint, roundRadius, heightClamp_of_abs_le hp, heightClamp_of_abs_le h]
  rw [show τ * δ * p.2 = δ * (τ * p.2) by ring]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S}

/-- **A narrow frame**: the same pants, circles before the slide, corners and avoided set, with
bands that miss a given closed set off the circles. -/
theorem exists_narrowFrame (B : SlideFrame S d K) {P : Set S} (hP : IsClosed P)
    (hPc : ∀ l, Disjoint (range (B.coreCurve l)) P) :
    ∃ B' : SlideFrame S d K, B'.kept = B.kept ∧ B'.slid = B.slid ∧ B'.shape = B.shape ∧
      B'.chart = B.chart ∧ B'.window = B.window ∧ B'.coreCurve = B.coreCurve ∧
      thinCorners B' = thinCorners B ∧
      ∀ l (p : ℝ × ℝ), |p.2| < 1 → B'.shell l p ∉ P := by
  classical
  have hcore : ∀ l (θ : ℝ), B.shell l (θ, 0) ∉ P := fun l θ =>
    disjoint_left.1 (hPc l) ((B.range_coreCurve l).ge ⟨θ, rfl⟩)
  choose σ hσ hσP using fun l => exists_pos_forall_notMem (B.isBandFamily_shell.isBand l) hP
    (hcore l)
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ l, τ ≤ σ l :=
    ((show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
      (eventually_all.2 fun l => nhdsWithin_le_nhds (eventually_le_nhds (hσ l)))).exists
  have hδ := B.δ_pos
  have hτδ : 0 < τ * B.δ := mul_pos hτ.1 hδ
  have hle : τ * B.δ ≤ B.δ := mul_le_of_le_one_left hδ.le hτ.2
  have hsmall : B.shape.IsSmall (8 * (τ * B.δ)) := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let sh : Fin d → ℝ × ℝ → S := fun l =>
    if l = B.kept then roundBand B.chart ((B.shape.keptLeft + B.shape.keptRight) / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) (τ * B.δ)
    else if l = B.slid then roundBand B.chart ((B.shape.oldLeft + B.shape.oldRight) / 2)
      ((B.shape.oldRight - B.shape.oldLeft) / 2) (τ * B.δ)
    else fun p => B.shell l (p.1, τ * p.2)
  have hsh : ∀ l (p : ℝ × ℝ), |p.2| ≤ 1 → sh l p = B.shell l (p.1, τ * p.2) := by
    intro l p hp
    simp only [sh]
    split_ifs with h h'
    · subst h
      rw [roundBand_scale _ _ _ _ hτ hp, B.shell_kept]
    · subst h'
      rw [roundBand_scale _ _ _ _ hτ hp, B.shell_slid]
    · rfl
  have hlt : ∀ {y : ℝ}, |y| < 1 → |τ * y| < τ := fun {y} hy => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_lt_of_lt_one_right hτ.1 hy
  have hlt1 : ∀ {y : ℝ}, |y| < 1 → |τ * y| < 1 := fun hy => (hlt hy).trans_le hτ.2
  have hmid : ∀ l (θ : ℝ), sh l (θ, 0) = B.shell l (θ, 0) := fun l θ => by
    simpa using hsh l (θ, 0) (by simp)
  have hband : ∀ l, IsBand (sh l) := fun l => by
    simp only [sh]
    split_ifs with h h'
    · refine isBand_roundBand B.isDisc (by linarith [B.shape.kept_lt]) hτδ fun θ y hy => ?_
      obtain ⟨y', hy', e⟩ : ∃ y', |y'| ≤ 2 ∧
          roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
            ((B.shape.keptRight - B.shape.keptLeft) / 2) (τ * B.δ) (θ, y) =
          roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
            ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (θ, y') := by
        refine ⟨τ * y, ?_, by simp only [roundPoint, roundRadius]; ring_nf⟩
        rw [abs_mul, abs_of_pos hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hy
      exact e ▸ B.window_subset (by
        simpa [coreRadius, B.kept_ne] using roundPoint_mem_window B (Or.inr rfl) θ hy')
    · refine isBand_roundBand B.isDisc (by linarith [B.shape.old_lt]) hτδ fun θ y hy => ?_
      obtain ⟨y', hy', e⟩ : ∃ y', |y'| ≤ 2 ∧
          roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2)
            ((B.shape.oldRight - B.shape.oldLeft) / 2) (τ * B.δ) (θ, y) =
          roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2)
            ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (θ, y') := by
        refine ⟨τ * y, ?_, by simp only [roundPoint, roundRadius]; ring_nf⟩
        rw [abs_mul, abs_of_pos hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hy
      exact e ▸ B.window_subset (by
        simpa [coreRadius] using roundPoint_mem_window B (Or.inl rfl) θ hy')
    · exact Surgery.isBand_scale (B.isBandFamily_shell.isBand l) hτ.1 hτ.2
  have hfam : IsBandFamily K sh :=
    ⟨hband, fun i j p q hp hq h => B.isBandFamily_shell.eq_of_apply_eq i j _ _ (hlt1 hp) (hlt1 hq)
        ((hsh i p hp.le).symm.trans (h.trans (hsh j q hq.le))),
      fun i p hp h => B.isBandFamily_shell.notMem i (p.1, τ * p.2) (hlt1 hp)
        (hsh i p hp.le ▸ h)⟩
  refine ⟨{ B with
    δ := τ * B.δ
    small := hsmall
    enlarge_subset := ?_
    shell := sh
    isBandFamily_shell := hfam
    shell_kept := if_pos rfl
    shell_slid := by simp [sh, B.kept_ne.symm]
    shell_window := fun l hk hs p hp => hsh l p hp.le ▸ B.shell_window l hk hs _ (hlt1 hp)
    range_coreCurve := fun l => by simp only [hmid, B.range_coreCurve l] },
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun l p hp h => ?_⟩
  · refine Subset.trans ?_ B.enlarge_subset
    intro z hz
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    obtain ⟨z1, z2, z3⟩ := hz
    simp only [PantsShape.enlarge] at z1 z2 z3
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PantsShape.enlarge, roundForm_eq] at * <;>
      nlinarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
        B.shape.keptRight_lt]
  · refine iUnion_congr fun l => ?_
    show (fun θ => sh l (θ, 0)) '' _ = (fun θ => B.shell l (θ, 0)) '' _
    simp only [hmid]
    rfl
  · change sh l p ∈ P at h
    rw [hsh l p hp.le] at h
    exact hσP l p.1 _ ((hlt hp).trans_le (hτσ l)) h

end FloerTheory.Slide
