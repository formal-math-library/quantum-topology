/-
General position of a framed link with respect to an annulus in a tube.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Shift
import Canon.Lemmas.Skein.Wall.WallSard

/-!
# General position with respect to the wall of a tube

The wall of a tube is the annulus between its core and a parallel circle.  A framed link which
misses these two circles is moved by a small ambient isotopy, which fixes the two circles, to one
whose cores cross the wall transversally.

## Main results

* `FurtherProofs.SkeinFloer.exists_wall_transverse`: the isotopy.
* `FurtherProofs.SkeinFloer.finite_wall_crossings`: there are finitely many crossings then.
-/

open Set Function Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {η : ℝ} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The cut-off function of the wall: it is positive over the inner points of the wall and vanishes
at its two boundary circles. -/
def wallBump (η : ℝ) (z : ℝ × ℝ) : ℝ :=
  hill (2 * z.1 / η - 1) * hill z.2

/-- The cut-off function is smooth. -/
theorem contDiff_wallBump (η : ℝ) : ContDiff ℝ ∞ (wallBump η) :=
  (contDiff_hill.comp (((contDiff_const.mul contDiff_fst).div_const η).sub contDiff_const)).mul
    (contDiff_hill.comp contDiff_snd)

/-- The cut-off function has compact support. -/
theorem hasCompactSupport_wallBump (hη : 0 < η) : HasCompactSupport (wallBump η) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (max η 1)) fun z hz => ?_
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |2 * z.1 / η - 1| < 1 := by
    by_contra h
    exact hz (by rw [wallBump, hill_of_one_le (not_lt.1 h), zero_mul])
  have h2 : |z.2| < 1 := by
    by_contra h
    exact hz (by rw [wallBump, hill_of_one_le (not_lt.1 h), mul_zero])
  refine max_le_max ?_ h2.le
  have h3 := abs_lt.1 h1
  have h4 : 0 < 2 * z.1 / η := by linarith
  have h5 : 2 * z.1 / η < 2 := by linarith
  rw [div_lt_iff₀ hη] at h5
  have h6 : 0 < 2 * z.1 := by
    by_contra h
    exact absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hη.le))
  rw [abs_le]
  constructor <;> linarith

/-- The cut-off function does not vanish at the inner points of the wall. -/
theorem wallBump_ne_zero (hη : 0 < η) {x : ℝ} (hx : x ∈ Ioo 0 η) : wallBump η (x, 0) ≠ 0 := by
  have h1 : |2 * x / η - 1| < 1 := by
    rw [abs_lt]
    constructor
    · have : 0 < 2 * x / η := div_pos (by linarith [hx.1]) hη
      linarith
    · have : 2 * x / η < 2 := by
        rw [div_lt_iff₀ hη]
        linarith [hx.2]
      linarith
  rw [wallBump, hill_zero, mul_one]
  exact (hill_pos_iff.2 h1).ne'

/-- The cut-off function vanishes at the boundary circles of the wall. -/
theorem wallBump_eq_zero (hη : 0 < η) {r : ℝ} (hr : r = 0 ∨ r = η) : wallBump η (r, 0) = 0 := by
  rw [wallBump, hill_of_one_le, zero_mul]
  rcases hr with rfl | rfl
  · simp
  · rw [mul_div_assoc, div_self hη.ne']
    norm_num

/-- **General position.**  A family of bands whose cores miss the two boundary circles of the wall
is moved, by a diffeotopy which fixes these circles, to a family whose cores cross the wall
transversally. -/
theorem exists_wall_transverse (hE : Module.finrank ℝ E = 3) (hπ : IsLatticeCover I π tubeLattice)
    (hη : 0 < η) (hb : IsBandFamily I b) (hb₀ : ∀ i s, b i (s, 0) ∉ tubeCircle π 0)
    (hb₁ : ∀ i s, b i (s, 0) ∉ tubeCircle π η) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ r, (r = 0 ∨ r = η) → ∀ x, Φ u x ∈ tubeCircle π r ↔
        x ∈ tubeCircle π r) ∧
      ∀ i s, Φ 1 (b i (s, 0)) ∈ tubeWall π η →
        deriv (fun r => (tubeNormal π (Φ 1 (b i (r, 0)))).2) s ≠ 0 := by
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  obtain ⟨ε, hε, hmove⟩ := exists_forall_isInteriorDiffeotopy_tubeMove hE hπ
    (contDiff_wallBump η) (hasCompactSupport_wallBump hη)
  -- the normal coordinates along the cores
  have hcore : ∀ i s, b i (s, 0) ∈ range π →
      DifferentiableAt ℝ (fun r => tubeNormal π (b i (r, 0))) s := by
    rintro i s ⟨p, hp⟩
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (tubeNormal π) (b i (s, 0)) :=
      hp ▸ contMDiffAt_tubeNormal hfib hloc p
    have h2 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun r : ℝ => b i (r, 0) :=
      (hb.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => tubeNormal π (b i (r, 0))) s :=
      ContMDiffAt.comp s h1 h2.contMDiffAt
    exact h3.contDiffAt.differentiableAt (by simp)
  have hae : ∀ i, ∀ᵐ w ∂(volume : Measure ℝ), ∀ s ∈ {s | b i (s, 0) ∈ range π ∧
      wallBump η (tubeNormal π (b i (s, 0))) ≠ 0},
      (tubeNormal π (b i (s, 0))).2 + w * -wallBump η (tubeNormal π (b i (s, 0))) = 0 →
      deriv (fun r => (tubeNormal π (b i (r, 0))).2 +
        w * -wallBump η (tubeNormal π (b i (r, 0)))) s ≠ 0 := fun i =>
    KRel.ae_forall_deriv_add_mul_ne_zero (fun s hs => (hcore i s hs.1).snd)
      (fun s hs => ((contDiff_wallBump η).differentiable (by simp) _ |>.comp s
        (hcore i s hs.1)).neg) fun s hs => neg_ne_zero.2 hs.2
  obtain ⟨w, hw, hw0, hwε⟩ : ∃ w : ℝ, (∀ i, ∀ s ∈ {s | b i (s, 0) ∈ range π ∧
      wallBump η (tubeNormal π (b i (s, 0))) ≠ 0},
      (tubeNormal π (b i (s, 0))).2 + w * -wallBump η (tubeNormal π (b i (s, 0))) = 0 →
      deriv (fun r => (tubeNormal π (b i (r, 0))).2 +
        w * -wallBump η (tubeNormal π (b i (r, 0)))) s ≠ 0) ∧ 0 < w ∧ w < ε := by
    have h1 : volume (Ioo (0 : ℝ) ε) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨w, hwI, hw⟩ := exists_mem_of_measure_ne_zero_of_ae h1
      (ae_restrict_of_ae (ae_all_iff.2 hae))
    exact ⟨w, hw, hwI.1, hwI.2⟩
  obtain ⟨hΦ, -⟩ := hmove (0, w) (by rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs,
    abs_of_pos hw0, max_eq_right hw0.le]; exact hwε)
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨_, hΦ, fun u hu r hr x => ?_, fun i s hs => ?_⟩
  · -- the two circles are fixed
    have hfix : ∀ y ∈ tubeCircle π r, tubeMove π (wallBump η) (0, w) u y = y := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      rw [tubeMove_apply hfib, tubeShift_of_eq_zero]
      rw [hp1, hp2]
      exact wallBump_eq_zero hη hr
    refine ⟨fun h => ?_, fun h => (hfix x h).symm ▸ h⟩
    have h1 := hΦ.injective u hu (hfix _ h)
    rwa [h1] at h
  · -- the point is a moved point of the tube
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hs
    have hr : b i (s, 0) ∈ range π := (CoreComplement.coverImplant_mem_range_iff hfib
      (fun z _ hγ => tubeShift_add (wallBump η) (0, w) 1 z hγ)).1 ⟨q, hq⟩
    obtain ⟨p, hp⟩ := hr
    have hnorm : ∀ r, b i (r, 0) ∈ range π →
        tubeNormal π (tubeMove π (wallBump η) (0, w) 1 (b i (r, 0))) =
          ((tubeNormal π (b i (r, 0))).1, (tubeNormal π (b i (r, 0))).2 +
            w * -wallBump η (tubeNormal π (b i (r, 0)))) := by
      rintro r ⟨p', hp'⟩
      rw [← hp', tubeMove_apply hfib, tubeNormal_apply hfib, tubeNormal_apply hfib]
      ext
      · simp [tubeShift]
      · simp [tubeShift]
        ring
    have e1 := hnorm s ⟨p, hp⟩
    rw [← hq, tubeNormal_apply hfib, hq2] at e1
    have e2 : q 1 = (tubeNormal π (b i (s, 0))).1 := congrArg Prod.fst e1
    have e3 : 0 = (tubeNormal π (b i (s, 0))).2 +
      w * -wallBump η (tubeNormal π (b i (s, 0))) := congrArg Prod.snd e1
    have hne : wallBump η (tubeNormal π (b i (s, 0))) ≠ 0 := by
      intro h0
      rw [h0, neg_zero, mul_zero, add_zero] at e3
      have h1 : tubeNormal π (b i (s, 0)) = (q 1, 0) := Prod.ext e2.symm e3.symm
      rw [h1] at h0
      have h2 : q 1 = 0 ∨ q 1 = η := by
        by_contra hno
        rw [not_or] at hno
        exact wallBump_ne_zero hη ⟨lt_of_le_of_ne hq1.1 (Ne.symm hno.1),
          lt_of_le_of_ne hq1.2 hno.2⟩ h0
      rw [← hp, tubeNormal_apply hfib] at h1
      have h3 : b i (s, 0) ∈ tubeCircle π (q 1) :=
        ⟨p, ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩, hp⟩
      rcases h2 with h2 | h2
      · exact hb₀ i s (h2 ▸ h3)
      · exact hb₁ i s (h2 ▸ h3)
    have hev : (fun r => (tubeNormal π (tubeMove π (wallBump η) (0, w) 1 (b i (r, 0)))).2) =ᶠ[𝓝 s]
        fun r => (tubeNormal π (b i (r, 0))).2 +
          w * -wallBump η (tubeNormal π (b i (r, 0))) := by
      have hopen : IsOpen (range π) := IsLocalDiffeomorph.isOpen_range fun z => hloc z
      have hc : Continuous fun r : ℝ => b i (r, 0) :=
        (hb.1 i).continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨p, hp⟩)] with r hr
      rw [hnorm r hr]
    rw [hev.deriv_eq]
    exact hw i s ⟨⟨p, hp⟩, hne⟩ e3.symm

omit [IsManifold I ∞ M] [T2Space M] in
/-- The wall is compact. -/
theorem isCompact_tubeWall (hπ : IsLatticeCover I π tubeLattice) (η : ℝ) :
    IsCompact (tubeWall π η) := by
  have hset : tubeWall π η =
      (fun q : ℝ × ℝ => π !₂[q.1, q.2, 0]) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨(Int.fract (p 0), p 1), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp1⟩, ?_⟩
      refine (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊p 0⌋, ?_⟩)
      ext j
      fin_cases j
      · simp [← Int.self_sub_floor]
      · simp
      · simp [hp2]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨by simpa using hq.2, by simp⟩, rfl⟩
  rw [hset]
  refine (isCompact_Icc.prod isCompact_Icc).image (hπ.1.continuous.comp ?_)
  fun_prop

omit [IsManifold I ∞ M] in
/-- **Finitely many crossings.**  If the cores cross the wall transversally, they cross it finitely
often. -/
theorem finite_wall_crossings (hπ : IsLatticeCover I π tubeLattice)
    (hb : ∀ i, Continuous fun s => b i (s, 0))
    (htr : ∀ i s, b i (s, 0) ∈ tubeWall π η →
      deriv (fun r => (tubeNormal π (b i (r, 0))).2) s ≠ 0) :
    {q : Fin n × ℝ | q.2 ∈ Icc (0 : ℝ) 1 ∧ b q.1 (q.2, 0) ∈ tubeWall π η}.Finite := by
  have hzero : ∀ x ∈ tubeWall π η, (tubeNormal π x).2 = 0 := by
    rintro _ ⟨p, ⟨-, hp2⟩, rfl⟩
    rw [tubeNormal_apply hπ.2.2.2, hp2]
  have h1 : ∀ i, {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ tubeWall π η}.Finite := by
    intro i
    refine (isCompact_Icc.inter_right ((isCompact_tubeWall hπ η).isClosed.preimage (hb i))).finite
      (IsDiscrete.of_nhdsWithin fun s hs => le_pure_iff.2 (eventually_nhdsWithin_iff.2 ?_))
    have h2 := (differentiableAt_of_deriv_ne_zero (htr i s hs.2)).hasDerivAt.eventually_ne
      (c := 0) (htr i s hs.2)
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with r hr hrW
    by_contra hne
    exact hr hne (hzero _ hrW.2)
  refine (finite_iUnion fun i => (h1 i).image (Prod.mk i)).subset ?_
  rintro ⟨i, s⟩ hs
  exact mem_iUnion.2 ⟨i, s, hs, rfl⟩

end FurtherProofs.SkeinFloer
