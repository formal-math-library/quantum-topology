/-
A thin tube around a strip of an embedded annulus in four-space.
-/
import Canon.Lemmas.Analysis.NormalBand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A thin tube around a strip of an annulus in `ℝ³ × ℝ`

Let `F : ℝ × ℝ → ℝ³ × ℝ` be a smooth map, periodic in its first variable and injective modulo the
period, which is a product `(t, u) ↦ (k t, u)` for `u` near and below `0` and for `u` near and
above `1`, and let `N₁`, `N₂` be two smooth fields of vectors along the arc `u ↦ F (0, u)` that
complete the two partial derivatives of `F` to a basis and are constant and horizontal near the
two ends.  The tube map `Knot.SumConcordance.tubeMap F N₁ N₂` sends `((s, u), (y, z))` to
`F (s, u) + y • N₁ u + z • N₂ u`.  On a thin enough tube `|s| < δ`, `|y| < r`, `|z| < r` it is
injective with injective differential, it meets the image of `F` only in the strip `y = z = 0`,
and it stays between the heights `0` and `1` for `0 < u < 1`
(`Knot.SumConcordance.exists_tube`).

The proof is by compactness.  A continuously differentiable map which is an injective immersion
along a compact set is one on a neighbourhood of that set
(`NormalBand.exists_pos_injOn_thickening`); this is applied to the part `-1 ≤ u ≤ 2` of the core
arc `s = y = z = 0`.  Off the levels `0 < u < 1` the tube map is a product with the level, which
is then the height of the point, so two points of the tube with the same image have the same
level there and can be moved to the level `0` or `1`.  The part of the annulus away from the
arc is compact up to the same translations and misses the arc, hence misses a thin tube.
-/

open Set Filter Topology
open scoped ContDiff

namespace NormalBand

/-- **An injective immersion along a compact set is one near it.**  Let `Φ` be a continuously
differentiable map of a finite-dimensional space and `C` a compact set on which `Φ` is injective
and at the points of which the differential of `Φ` is injective.  Then `Φ` is injective, with
injective differential, on the set of the points at distance less than `r` from `C`, for some
`r > 0`. -/
theorem exists_pos_injOn_thickening {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : P → E}
    (hΦ : ContDiff ℝ 1 Φ) {C : Set P} (hC : IsCompact C) (hcore : InjOn Φ C)
    (hinj : ∀ p ∈ C, Function.Injective (fderiv ℝ Φ p)) :
    ∃ r > 0, InjOn Φ (Metric.thickening r C) ∧
      ∀ p ∈ Metric.thickening r C, Function.Injective (fderiv ℝ Φ p) := by
  obtain ⟨r₂, hr₂, h₂⟩ := hC.exists_thickening_subset_open
    (ContinuousLinearMap.isOpen_injective.preimage (hΦ.continuous_fderiv (by norm_num))) hinj
  rcases C.eq_empty_or_nonempty with hempty | hne
  · refine ⟨r₂, hr₂, ?_, fun p hp => h₂ hp⟩
    rw [hempty, Metric.thickening_empty]
    exact injOn_empty Φ
  have hRo : IsOpen {pq : P × P | ∃ V : Set P, IsOpen V ∧ InjOn Φ V ∧ pq.1 ∈ V ∧ pq.2 ∈ V} := by
    rw [isOpen_iff_forall_mem_open]
    rintro pq ⟨V, hV, hVinj, h1, h2⟩
    exact ⟨V ×ˢ V, fun pq' hpq' => ⟨V, hV, hVinj, hpq'.1, hpq'.2⟩, hV.prod hV, ⟨h1, h2⟩⟩
  have hS : IsClosed {pq : P × P | Φ pq.1 = Φ pq.2} :=
    isClosed_eq (hΦ.continuous.comp continuous_fst) (hΦ.continuous.comp continuous_snd)
  have hmem : ∀ p, Metric.infDist p C ≤ 0 → p ∈ C := fun p hp =>
    (hC.isClosed.mem_iff_infDist_zero hne).2 (le_antisymm hp Metric.infDist_nonneg)
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_mem_of_isCompact (hC.cthickening (r := 1))
    (h := fun p : P => Metric.infDist p C) (Metric.continuous_infDist_pt C) hS hRo (by
      intro p _ q _ heq hp hq
      have hpq : p = q := hcore (hmem p hp) (hmem q hq) heq
      subst hpq
      obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_of_hasStrictFDerivAt
        (hΦ.hasStrictFDerivAt (x := p) (by norm_num)) (hinj p (hmem p hp))
      exact ⟨interior U, isOpen_interior, hUinj.mono interior_subset,
        mem_interior_iff_mem_nhds.2 hU, mem_interior_iff_mem_nhds.2 hU⟩)
  refine ⟨min (min ε 1) r₂, lt_min (lt_min hε one_pos) hr₂, ?_, fun p hp =>
    h₂ (Metric.thickening_mono (min_le_right _ _) C hp)⟩
  intro p hp q hq heq
  obtain ⟨c, hc, hpc⟩ := Metric.mem_thickening_iff.1 hp
  obtain ⟨c', hc', hqc⟩ := Metric.mem_thickening_iff.1 hq
  have hp1 : dist p c < 1 := hpc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hq1 : dist q c' < 1 := hqc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hpε : dist p c < ε := hpc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hqε : dist q c' < ε := hqc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨V, -, hVinj, h1, h2⟩ := h p (Metric.mem_cthickening_of_dist_le p c 1 C hc hp1.le)
    q (Metric.mem_cthickening_of_dist_le q c' 1 C hc' hq1.le) heq
    ((Metric.infDist_le_dist_of_mem hc).trans hpε.le)
    ((Metric.infDist_le_dist_of_mem hc').trans hqε.le)
  exact hVinj h1 h2 heq

end NormalBand

namespace Knot

namespace SumConcordance

/-- The tube map of a map `F` of the plane into `ℝ³ × ℝ` and two fields of vectors `N₁`, `N₂`
along the second variable: `((s, u), (y, z)) ↦ F (s, u) + y • N₁ u + z • N₂ u`. -/
def tubeMap (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    (N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  F p.1 + p.2.1 • N₁ p.1.2 + p.2.2 • N₂ p.1.2

/-- The tube map at a point of the core strip `y = z = 0` is the value of `F`. -/
theorem tubeMap_zero (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
    (N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (q : ℝ × ℝ) :
    tubeMap F N₁ N₂ (q, (0, 0)) = F q := by
  simp [tubeMap]

/-- The tube map of smooth data is smooth. -/
theorem contDiff_tubeMap {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hF : ContDiff ℝ ∞ F) (hN₁ : ContDiff ℝ ∞ N₁)
    (hN₂ : ContDiff ℝ ∞ N₂) : ContDiff ℝ ∞ (tubeMap F N₁ N₂) := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × ℝ => p.1.2 := contDiff_snd.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × ℝ => F p.1 := hF.comp contDiff_fst
  exact (h4.add (h2.smul (hN₁.comp h1))).add (h3.smul (hN₂.comp h1))

/-- The differential of the tube map at a point of the core strip `y = z = 0`: it is the
differential of `F` on the first two variables and sends the last two coordinate vectors to the
two vectors of the frame. -/
theorem hasFDerivAt_tubeMap_zero {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hF : ContDiff ℝ ∞ F) (hN₁ : ContDiff ℝ ∞ N₁)
    (hN₂ : ContDiff ℝ ∞ N₂) (q : ℝ × ℝ) :
    HasFDerivAt (tubeMap F N₁ N₂)
      ((fderiv ℝ F q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight (N₁ q.2) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight (N₂ q.2)) (q, (0, 0)) := by
  have h1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => F p.1)
      ((fderiv ℝ F q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, (0, 0)) :=
    ((hF.differentiable (by simp)) q).hasFDerivAt.comp (q, ((0 : ℝ), (0 : ℝ))) hasFDerivAt_fst
  have hc1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      (q, (0, 0)) := hasFDerivAt_fst.comp (q, ((0 : ℝ), (0 : ℝ))) hasFDerivAt_snd
  have hc2 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      (q, (0, 0)) := hasFDerivAt_snd.comp (q, ((0 : ℝ), (0 : ℝ))) hasFDerivAt_snd
  have hu : Differentiable ℝ fun p : (ℝ × ℝ) × ℝ × ℝ => p.1.2 :=
    differentiable_snd.comp differentiable_fst
  have hf1 := (((hN₁.differentiable (by simp)).comp hu) (q, ((0 : ℝ), (0 : ℝ)))).hasFDerivAt
  have hf2 := (((hN₂.differentiable (by simp)).comp hu) (q, ((0 : ℝ), (0 : ℝ)))).hasFDerivAt
  have h2 := hc1.smul hf1
  have h3 := hc2.smul hf2
  simp only [zero_smul, zero_add] at h2 h3
  exact (h1.add h2).add h3

/-- At a point of the core strip over the arc `s = 0` the differential of the tube map is
injective, as soon as the two vectors of the frame complete the partial derivatives of `F` to a
basis there. -/
theorem injective_fderiv_tubeMap_zero {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hF : ContDiff ℝ ∞ F) (hN₁ : ContDiff ℝ ∞ N₁)
    (hN₂ : ContDiff ℝ ∞ N₂) {u : ℝ}
    (htr : ∀ x₁ x₂ x₃ x₄ : ℝ, x₁ • fderiv ℝ F (0, u) (1, 0) + x₂ • fderiv ℝ F (0, u) (0, 1) +
      x₃ • N₁ u + x₄ • N₂ u = 0 → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0) :
    Function.Injective (fderiv ℝ (tubeMap F N₁ N₂) ((0, u), (0, 0))) := by
  rw [(hasFDerivAt_tubeMap_zero hF hN₁ hN₂ (0, u)).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 : fderiv ℝ F (0, u) w.1 =
      w.1.1 • fderiv ℝ F (0, u) (1, 0) + w.1.2 • fderiv ℝ F (0, u) (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h2 : w.1.1 • fderiv ℝ F (0, u) (1, 0) + w.1.2 • fderiv ℝ F (0, u) (0, 1) +
      w.2.1 • N₁ u + w.2.2 • N₂ u = 0 := by
    rw [← h1]
    simpa using hw
  obtain ⟨a, b, c, d⟩ := htr _ _ _ _ h2
  ext <;> simpa

/-- Two points whose common height is read off in the same way from their levels `u`, `u'` (the
height is the level off the open interval `(0, 1)` and lies in `(0, 1)` for a level there) have
the same level off `(0, 1)`, or both levels in `(0, 1)`. -/
theorem eq_or_mem_Ioo_of_height {u u' h : ℝ} (h1 : u ≤ 0 → h = u) (h2 : 1 ≤ u → h = u)
    (h3 : 0 < u → u < 1 → 0 < h ∧ h < 1) (h1' : u' ≤ 0 → h = u') (h2' : 1 ≤ u' → h = u')
    (h3' : 0 < u' → u' < 1 → 0 < h ∧ h < 1) :
    (u = u' ∧ (u ≤ 0 ∨ 1 ≤ u)) ∨ ((0 < u ∧ u < 1) ∧ 0 < u' ∧ u' < 1) := by
  rcases le_or_gt u 0 with hu | hu
  · have e := h1 hu
    rcases le_or_gt u' 0 with hu' | hu'
    · exact Or.inl ⟨by linarith [h1' hu'], Or.inl hu⟩
    · rcases lt_or_ge u' 1 with hu1' | hu1'
      · linarith [(h3' hu' hu1').1]
      · linarith [h2' hu1']
  · rcases lt_or_ge u 1 with hu1 | hu1
    · have e := h3 hu hu1
      rcases le_or_gt u' 0 with hu' | hu'
      · linarith [h1' hu', e.1]
      · rcases lt_or_ge u' 1 with hu1' | hu1'
        · exact Or.inr ⟨⟨hu, hu1⟩, hu', hu1'⟩
        · linarith [h2' hu1', e.2]
    · have e := h2 hu1
      rcases le_or_gt u' 0 with hu' | hu'
      · linarith [h1' hu']
      · rcases lt_or_ge u' 1 with hu1' | hu1'
        · linarith [(h3' hu' hu1').2]
        · exact Or.inl ⟨by linarith [h2' hu1'], Or.inr hu1⟩

/-- **A thin tube around a strip of an embedded annulus.**  Let `F` be smooth, `2π`-periodic in
its first variable and injective modulo the period, a product `(t, u) ↦ (k t, u)` for `u < ε` and
for `u > 1 - ε`, with heights strictly between `0` and `1` for `0 < u < 1`, and let `N₁`, `N₂` be
smooth fields of vectors that are the constant horizontal vectors `((1, 0, 0), 0)`,
`((0, 0, 1), 0)` for `u < ε` and for `u > 1 - ε` and that complete the partial derivatives of
`F` along the arc `u ↦ F (0, u)` to a basis.  Then on a thin tube the tube map is injective, has
injective differential, meets the image of `F` only in its core strip, and keeps the heights of
the points with `0 < u < 1` strictly between `0` and `1`. -/
theorem exists_tube {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {k₀ k₁ : ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hF : ContDiff ℝ ∞ F) (hN₁ : ContDiff ℝ ∞ N₁) (hN₂ : ContDiff ℝ ∞ N₂)
    (hper : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (hinj : ∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi))
    (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hbot : ∀ t u, u < ε → F (t, u) = (k₀ t, u)) (htop : ∀ t u, 1 - ε < u → F (t, u) = (k₁ t, u))
    (hmid : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1)
    (hN : ∀ u, u < ε ∨ 1 - ε < u → N₁ u = (!₂[1, 0, 0], 0) ∧ N₂ u = (!₂[0, 0, 1], 0))
    (htr : ∀ u (x₁ x₂ x₃ x₄ : ℝ), x₁ • fderiv ℝ F (0, u) (1, 0) + x₂ • fderiv ℝ F (0, u) (0, 1) +
      x₃ • N₁ u + x₄ • N₂ u = 0 → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0) :
    ∃ δ > 0, ∃ r > 0,
      (∀ s u y z s' u' y' z', |s| < δ → |y| < r → |z| < r → |s'| < δ → |y'| < r → |z'| < r →
        tubeMap F N₁ N₂ ((s, u), (y, z)) = tubeMap F N₁ N₂ ((s', u'), (y', z')) →
          s = s' ∧ u = u' ∧ y = y' ∧ z = z') ∧
      (∀ s u y z t u', |s| < δ → |y| < r → |z| < r →
        tubeMap F N₁ N₂ ((s, u), (y, z)) = F (t, u') →
          y = 0 ∧ z = 0 ∧ u = u' ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧
      (∀ s u y z, |s| < δ → |y| < r → |z| < r →
        Function.Injective (fderiv ℝ (tubeMap F N₁ N₂) ((s, u), (y, z)))) ∧
      ∀ s u y z, |s| < δ → |y| < r → |z| < r → 0 < u → u < 1 →
        0 < (tubeMap F N₁ N₂ ((s, u), (y, z))).2 ∧ (tubeMap F N₁ N₂ ((s, u), (y, z))).2 < 1 := by
  set Ψ := tubeMap F N₁ N₂ with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_tubeMap hF hN₁ hN₂
  -- near the two ends the tube map is a product
  have hprod : ∀ s u y z c, (u < ε ∧ u - c < ε) ∨ (1 - ε < u ∧ 1 - ε < u - c) →
      Ψ ((s, u), (y, z)) = Ψ ((s, u - c), (y, z)) + (0, c) := by
    rintro s u y z c (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · show F (s, u) + y • N₁ u + z • N₂ u = F (s, u - c) + y • N₁ (u - c) + z • N₂ (u - c) + (0, c)
      rw [hbot s u h1, hbot s _ h2, (hN u (Or.inl h1)).1, (hN u (Or.inl h1)).2,
        (hN _ (Or.inl h2)).1, (hN _ (Or.inl h2)).2]
      exact Prod.ext (by simp) (by simp)
    · show F (s, u) + y • N₁ u + z • N₂ u = F (s, u - c) + y • N₁ (u - c) + z • N₂ (u - c) + (0, c)
      rw [htop s u h1, htop s _ h2, (hN u (Or.inr h1)).1, (hN u (Or.inr h1)).2,
        (hN _ (Or.inr h2)).1, (hN _ (Or.inr h2)).2]
      exact Prod.ext (by simp) (by simp)
  have hshift0 : ∀ s u y z, u ≤ 0 → Ψ ((s, u), (y, z)) = Ψ ((s, 0), (y, z)) + (0, u) := by
    intro s u y z hu
    have h := hprod s u y z u (Or.inl ⟨by linarith, by simpa using hε⟩)
    rwa [sub_self] at h
  have hshift1 : ∀ s u y z, 1 ≤ u → Ψ ((s, u), (y, z)) = Ψ ((s, 1), (y, z)) + (0, u - 1) := by
    intro s u y z hu
    have h := hprod s u y z (u - 1) (Or.inr ⟨by linarith, by linarith⟩)
    rwa [sub_sub_cancel] at h
  have hheight0 : ∀ s u y z, u < ε → (Ψ ((s, u), (y, z))).2 = u := by
    intro s u y z hu
    show (F (s, u) + y • N₁ u + z • N₂ u).2 = u
    rw [hbot s u hu, (hN u (Or.inl hu)).1, (hN u (Or.inl hu)).2]
    simp
  have hheight1 : ∀ s u y z, 1 - ε < u → (Ψ ((s, u), (y, z))).2 = u := by
    intro s u y z hu
    show (F (s, u) + y • N₁ u + z • N₂ u).2 = u
    rw [htop s u hu, (hN u (Or.inr hu)).1, (hN u (Or.inr hu)).2]
    simp
  have hΨF : ∀ t u, Ψ ((t, u), (0, 0)) = F (t, u) := fun t u => tubeMap_zero F N₁ N₂ (t, u)
  -- the core arc and the tubes around its pieces
  have hcore : Continuous fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), (0 : ℝ))) := by fun_prop
  have hnear : ∀ {r s u y z a b : ℝ}, u ∈ Icc a b → |s| < r → |y| < r → |z| < r →
      ((s, u), (y, z)) ∈ Metric.thickening r
        ((fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), (0 : ℝ)))) '' Icc a b) := by
    intro r s u y z a b hu hs hy hz
    refine Metric.mem_thickening_iff.2 ⟨((0, u), (0, 0)), mem_image_of_mem _ hu, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    exact max_lt (max_lt hs ((abs_nonneg s).trans_lt hs)) (max_lt hy hz)
  have hC : IsCompact ((fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), (0 : ℝ)))) '' Icc (-1) 2) :=
    isCompact_Icc.image hcore
  -- the tube map is an injective immersion near the core arc
  obtain ⟨r₁, hr₁, hinj₁, himm₁⟩ := NormalBand.exists_pos_injOn_thickening
    (hΨ.of_le (by norm_cast)) hC (by
      rintro _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩ h
      rw [hΨF, hΨF] at h
      rw [(hinj 0 0 u u' h).1]) (by
      rintro _ ⟨u, -, rfl⟩
      exact injective_fderiv_tubeMap_zero hF hN₁ hN₂ (htr u))
  have hI : ∀ s u y z s' u' y' z', u ∈ Icc (-1 : ℝ) 2 → u' ∈ Icc (-1 : ℝ) 2 → |s| < r₁ →
      |y| < r₁ → |z| < r₁ → |s'| < r₁ → |y'| < r₁ → |z'| < r₁ →
      Ψ ((s, u), (y, z)) = Ψ ((s', u'), (y', z')) → s = s' ∧ u = u' ∧ y = y' ∧ z = z' := by
    intro s u y z s' u' y' z' hu hu' hs hy hz hs' hy' hz' h
    have h' := hinj₁ (hnear hu hs hy hz) (hnear hu' hs' hy' hz') h
    simp only [Prod.mk.injEq] at h'
    exact ⟨h'.1.1, h'.1.2, h'.2.1, h'.2.2⟩
  -- the rest of the annulus stays away from a thinner tube
  have hT : IsCompact (Icc (-Real.pi) Real.pi ∩ {t : ℝ | r₁ ≤ |t|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hR : IsCompact (F '' ((Icc (-Real.pi) Real.pi ∩ {t : ℝ | r₁ ≤ |t|}) ×ˢ Icc (-1 : ℝ) 2)) :=
    (hT.prod isCompact_Icc).image hF.continuous
  obtain ⟨r₃, hr₃, h₃⟩ := hC.exists_thickening_subset_open
    (hR.isClosed.isOpen_compl.preimage hΨ.continuous) (by
      rintro _ ⟨u, -, rfl⟩ ⟨⟨t, u'⟩, ⟨⟨ht1, ht2⟩, -⟩, h⟩
      have h' : F (t, u') = F (0, u) := h.trans (hΨF 0 u)
      obtain ⟨-, n, hn⟩ := hinj t 0 u' u h'
      have ht2' : r₁ ≤ |t| := ht2
      have hpi := Real.pi_pos
      rcases eq_or_ne n 0 with rfl | hn0
      · have ht0 : t = 0 := by simpa using hn
        rw [ht0, abs_zero] at ht2'
        linarith
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have h2 : |t| = |(n : ℝ)| * (2 * Real.pi) := by
          rw [show t = n * (2 * Real.pi) by linarith, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h3 : |t| ≤ Real.pi := abs_le.2 ht1
        nlinarith)
  -- the heights over the middle of the arc
  obtain ⟨r₄, hr₄, h₄⟩ := (isCompact_Icc.image hcore :
      IsCompact ((fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), (0 : ℝ)))) ''
        Icc ε (1 - ε))).exists_thickening_subset_open
    (t := {p | 0 < (Ψ p).2 ∧ (Ψ p).2 < 1})
    ((isOpen_lt continuous_const (continuous_snd.comp hΨ.continuous)).inter
      (isOpen_lt (continuous_snd.comp hΨ.continuous) continuous_const)) (by
      rintro _ ⟨u, hu, rfl⟩
      show 0 < (Ψ ((0, u), (0, 0))).2 ∧ (Ψ ((0, u), (0, 0))).2 < 1
      rw [hΨF]
      exact hmid 0 u (hε.trans_le hu.1) (hu.2.trans_lt (by linarith)))
  have hH : ∀ s u y z, |s| < r₄ → |y| < r₄ → |z| < r₄ →
      (u ≤ 0 → (Ψ ((s, u), (y, z))).2 = u) ∧ (1 ≤ u → (Ψ ((s, u), (y, z))).2 = u) ∧
      (0 < u → u < 1 → 0 < (Ψ ((s, u), (y, z))).2 ∧ (Ψ ((s, u), (y, z))).2 < 1) := by
    intro s u y z hs hy hz
    refine ⟨fun hu => hheight0 s u y z (by linarith), fun hu => hheight1 s u y z (by linarith),
      fun hu0 hu1 => ?_⟩
    rcases lt_or_ge u ε with h | h
    · rw [hheight0 s u y z h]
      exact ⟨hu0, hu1⟩
    · rcases lt_or_ge (1 - ε) u with h' | h'
      · rw [hheight1 s u y z h']
        exact ⟨hu0, hu1⟩
      · exact h₄ (hnear ⟨h, h'⟩ hs hy hz)
  have hHF : ∀ t u, (u ≤ 0 → (F (t, u)).2 = u) ∧ (1 ≤ u → (F (t, u)).2 = u) ∧
      (0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) := fun t u =>
    ⟨fun hu => by rw [hbot t u (by linarith)], fun hu => by rw [htop t u (by linarith)],
      hmid t u⟩
  -- the radius of the tube
  obtain ⟨ρ, hρ, hρ1, hρ3, hρ4⟩ : ∃ ρ > 0, ρ ≤ r₁ ∧ ρ ≤ r₃ ∧ ρ ≤ r₄ :=
    ⟨min (min r₁ r₃) r₄, lt_min (lt_min hr₁ hr₃) hr₄, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  -- a point of the tube over the arc `[-1, 2]` that lies on the annulus lies on the core strip
  have hcoreCase : ∀ s u y z t u', u ∈ Icc (-1 : ℝ) 2 → u' ∈ Icc (-1 : ℝ) 2 → |s| < ρ →
      |y| < ρ → |z| < ρ → |t| ≤ Real.pi → Ψ ((s, u), (y, z)) = F (t, u') →
      y = 0 ∧ z = 0 ∧ u = u' ∧ s = t := by
    intro s u y z t u' hu hu' hs hy hz ht h
    rcases lt_or_ge |t| r₁ with htr | htr
    · obtain ⟨e1, e2, e3, e4⟩ := hI s u y z t u' 0 0 hu hu' (hs.trans_le hρ1)
        (hy.trans_le hρ1) (hz.trans_le hρ1) htr (by simpa using hr₁) (by simpa using hr₁)
        (h.trans (hΨF t u').symm)
      exact ⟨e3, e4, e2, e1⟩
    · exfalso
      refine h₃ (hnear hu (hs.trans_le hρ3) (hy.trans_le hρ3) (hz.trans_le hρ3)) ?_
      show Ψ ((s, u), (y, z)) ∈ _
      rw [h]
      exact mem_image_of_mem F ⟨⟨abs_le.1 ht, htr⟩, hu'⟩
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨ρ, hρ, ρ, hρ, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    intro s u y z s' u' y' z' hs hy hz hs' hy' hz' h
    obtain ⟨a1, a2, a3⟩ := hH s u y z (hs.trans_le hρ4) (hy.trans_le hρ4) (hz.trans_le hρ4)
    obtain ⟨b1, b2, b3⟩ := hH s' u' y' z' (hs'.trans_le hρ4) (hy'.trans_le hρ4)
      (hz'.trans_le hρ4)
    have hh : (Ψ ((s, u), (y, z))).2 = (Ψ ((s', u'), (y', z'))).2 := congrArg Prod.snd h
    rcases eq_or_mem_Ioo_of_height a1 a2 a3 (fun hu' => hh.trans (b1 hu'))
        (fun hu' => hh.trans (b2 hu')) (fun hu0 hu1 => hh ▸ b3 hu0 hu1) with
      ⟨rfl, hu | hu⟩ | ⟨⟨hu0, hu1⟩, hu0', hu1'⟩
    · rw [hshift0 s u y z hu, hshift0 s' u y' z' hu] at h
      obtain ⟨e1, -, e3, e4⟩ := hI s 0 y z s' 0 y' z' h01 h01 (hs.trans_le hρ1)
        (hy.trans_le hρ1) (hz.trans_le hρ1) (hs'.trans_le hρ1) (hy'.trans_le hρ1)
        (hz'.trans_le hρ1) (add_right_cancel h)
      exact ⟨e1, rfl, e3, e4⟩
    · rw [hshift1 s u y z hu, hshift1 s' u y' z' hu] at h
      obtain ⟨e1, -, e3, e4⟩ := hI s 1 y z s' 1 y' z' h11 h11 (hs.trans_le hρ1)
        (hy.trans_le hρ1) (hz.trans_le hρ1) (hs'.trans_le hρ1) (hy'.trans_le hρ1)
        (hz'.trans_le hρ1) (add_right_cancel h)
      exact ⟨e1, rfl, e3, e4⟩
    · exact hI s u y z s' u' y' z' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (hs.trans_le hρ1) (hy.trans_le hρ1) (hz.trans_le hρ1) (hs'.trans_le hρ1)
        (hy'.trans_le hρ1) (hz'.trans_le hρ1) h
  · -- the tube meets the annulus in its core strip
    intro s u y z t u' hs hy hz h
    have ht : toIocMod Real.two_pi_pos (-Real.pi) t +
        (toIocDiv Real.two_pi_pos (-Real.pi) t : ℝ) * (2 * Real.pi) = t := by
      have h' := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t
      rwa [zsmul_eq_mul] at h'
    have ht₀ : |toIocMod Real.two_pi_pos (-Real.pi) t| ≤ Real.pi := by
      have h' := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) t
      rw [abs_le]
      constructor <;> linarith [h'.1, h'.2]
    have hper' : F (t, u') = F (toIocMod Real.two_pi_pos (-Real.pi) t, u') := by
      have hp : Function.Periodic (fun t => F (t, u')) (2 * Real.pi) := fun t => hper t u'
      conv_lhs => rw [← ht]
      exact hp.int_mul _ _
    generalize toIocMod Real.two_pi_pos (-Real.pi) t = t₀ at ht ht₀ hper'
    generalize toIocDiv Real.two_pi_pos (-Real.pi) t = n at ht
    rw [hper'] at h
    obtain ⟨a1, a2, a3⟩ := hH s u y z (hs.trans_le hρ4) (hy.trans_le hρ4) (hz.trans_le hρ4)
    obtain ⟨b1, b2, b3⟩ := hHF t₀ u'
    have hh : (Ψ ((s, u), (y, z))).2 = (F (t₀, u')).2 := congrArg Prod.snd h
    have hn : ∀ {s : ℝ}, s = t₀ → s - t = (-n : ℤ) * (2 * Real.pi) := by
      intro s hs
      push_cast
      linarith
    rcases eq_or_mem_Ioo_of_height a1 a2 a3 (fun hu' => hh.trans (b1 hu'))
        (fun hu' => hh.trans (b2 hu')) (fun hu0 hu1 => hh ▸ b3 hu0 hu1) with
      ⟨rfl, hu | hu⟩ | ⟨⟨hu0, hu1⟩, hu0', hu1'⟩
    · have hF0 : F (t₀, u) = F (t₀, 0) + (0, u) := by
        rw [← hΨF, ← hΨF]
        exact hshift0 t₀ u 0 0 hu
      rw [hshift0 s u y z hu, hF0] at h
      obtain ⟨e1, e2, -, e4⟩ := hcoreCase s 0 y z t₀ 0 h01 h01 hs hy hz ht₀ (add_right_cancel h)
      exact ⟨e1, e2, rfl, -n, hn e4⟩
    · have hF1 : F (t₀, u) = F (t₀, 1) + (0, u - 1) := by
        rw [← hΨF, ← hΨF]
        exact hshift1 t₀ u 0 0 hu
      rw [hshift1 s u y z hu, hF1] at h
      obtain ⟨e1, e2, -, e4⟩ := hcoreCase s 1 y z t₀ 1 h11 h11 hs hy hz ht₀ (add_right_cancel h)
      exact ⟨e1, e2, rfl, -n, hn e4⟩
    · obtain ⟨e1, e2, e3, e4⟩ := hcoreCase s u y z t₀ u' ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hs hy hz ht₀ h
      exact ⟨e1, e2, e3, -n, hn e4⟩
  · -- the differential
    have hfd : ∀ s u y z c, (u < ε ∧ u - c < ε) ∨ (1 - ε < u ∧ 1 - ε < u - c) →
        fderiv ℝ Ψ ((s, u), (y, z)) = fderiv ℝ Ψ ((s, u - c), (y, z)) := by
      intro s u y z c hu
      have hopen : IsOpen ({q : (ℝ × ℝ) × ℝ × ℝ | q.1.2 < ε} ∩ {q | q.1.2 - c < ε} ∪
          {q : (ℝ × ℝ) × ℝ × ℝ | 1 - ε < q.1.2} ∩ {q | 1 - ε < q.1.2 - c}) :=
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)).union
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_lt continuous_const (by fun_prop)))
      have hev : Ψ =ᶠ[𝓝 ((s, u), (y, z))]
          fun q => Ψ (q - ((0, c), (0, 0))) + ((0 : EuclideanSpace ℝ (Fin 3)), c) := by
        filter_upwards [hopen.mem_nhds (show ((s, u), (y, z)) ∈ _ from hu)] with q hq
        obtain ⟨⟨s', u'⟩, y', z'⟩ := q
        have hq' : (u' < ε ∧ u' - c < ε) ∨ (1 - ε < u' ∧ 1 - ε < u' - c) := hq
        rw [hprod s' u' y' z' c hq']
        simp
      rw [hev.fderiv_eq, fderiv_add_const, fderiv_comp_sub]
      simp
    intro s u y z hs hy hz
    rcases le_or_gt u 0 with hu | hu
    · have h := hfd s u y z u (Or.inl ⟨by linarith, by simpa using hε⟩)
      rw [sub_self] at h
      rw [h]
      exact himm₁ _ (hnear h01 (hs.trans_le hρ1) (hy.trans_le hρ1) (hz.trans_le hρ1))
    · rcases le_or_gt 1 u with hu1 | hu1
      · have h := hfd s u y z (u - 1) (Or.inr ⟨by linarith, by linarith⟩)
        rw [sub_sub_cancel] at h
        rw [h]
        exact himm₁ _ (hnear h11 (hs.trans_le hρ1) (hy.trans_le hρ1) (hz.trans_le hρ1))
      · exact himm₁ _ (hnear ⟨by linarith, by linarith⟩ (hs.trans_le hρ1) (hy.trans_le hρ1)
          (hz.trans_le hρ1))
  · -- the heights
    intro s u y z hs hy hz hu0 hu1
    exact (hH s u y z (hs.trans_le hρ4) (hy.trans_le hρ4) (hz.trans_le hρ4)).2.2 hu0 hu1

end SumConcordance

end Knot
