/-
Isotopies along fields which depend on the time.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Isotopies along fields which depend on the time

A smooth field on a manifold without boundary which depends on the time and vanishes outside a
compact set is the velocity of an isotopy.  The manifold need not be compact.

## Main results

* `FurtherProofs.PropertyP.exists_timeFlow`
-/

open scoped Manifold ContDiff
open Set Manifold Bundle

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The isotopy along a field which depends on the time**, near the times between `0` and `1`.  A
point at which the field vanishes at all times does not move. -/
theorem exists_timeFlow {Y : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p}
    (hY : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      fun p => (⟨p, Y p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)))
    (hY1 : ∀ p, (Y p : ℝ × E).1 = 0) {K : Set M} (hK : IsCompact K)
    (hYK : ∀ p, p.2 ∉ K → Y p = 0) :
    ∃ φ ψ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ φ ∧ ContMDiff (𝓘(ℝ).prod I) I ∞ ψ ∧
      (∀ x, φ (0, x) = x) ∧ (∀ x, (∀ t, Y (t, x) = 0) → ∀ t ∈ Ioo (-1 : ℝ) 2, φ (t, x) = x) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x, ψ (t, φ (t, x)) = x ∧ φ (t, ψ (t, x)) = x ∧
        HasMFDerivAt 𝓘(ℝ) I (fun s => φ (s, x)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (t, φ (t, x)) : ℝ × E).2) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let J := 𝓘(ℝ, ℝ).prod I
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKL
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := IsotopyFlow.exists_contDiff_cutoff
  let T : (p : ℝ × M) → TangentSpace J p := fun _ => ((1 : ℝ), (0 : E))
  let W : (p : ℝ × M) → TangentSpace J p := fun p => (χ p.1 * η p.2) • T p + χ p.1 • Y p
  have hW : ContMDiff J J.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle J (ℝ × M)) :=
    (((hχ.contMDiff.comp contMDiff_fst).mul (η.contMDiff.comp contMDiff_snd)).smul_section
      (contMDiff_timeField (I := I) (M := M))).add_section
        ((hχ.contMDiff.comp contMDiff_fst).smul_section hY)
  have hW1 : ∀ p, (W p : ℝ × E).1 = χ p.1 * η p.2 := fun p => by
    show χ p.1 * η p.2 * 1 + χ p.1 * (Y p : ℝ × E).1 = _
    rw [hY1]
    ring
  have hW2 : ∀ p, (W p : ℝ × E).2 = χ p.1 • (Y p : ℝ × E).2 := fun p => by
    show (χ p.1 * η p.2) • (0 : E) + χ p.1 • (Y p : ℝ × E).2 = _
    rw [smul_zero, zero_add]
  have hY2 : ∀ p, Y p = 0 → (Y p : ℝ × E).2 = 0 := fun p h => congrArg Prod.snd h
  have hWK : ∀ p : ℝ × M, p.2 ∉ K → (W p : ℝ × E).2 = 0 := fun p hp => by
    rw [hW2, hY2 p (hYK p hp), smul_zero]
  have hW0 : ∀ p, p ∉ Icc (-2 : ℝ) 3 ×ˢ L → W p = 0 := fun p hp => by
    rw [mem_prod, not_and_or] at hp
    refine Prod.ext ((hW1 p).trans (mul_eq_zero.2 (hp.imp (hχ0 _) (hη0 _)))) ?_
    rcases hp with hp | hp
    · exact (hW2 p).trans (by rw [hχ0 _ hp, zero_smul]; rfl)
    · exact hWK p fun h => hp (interior_subset (hKL h))
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := exists_contMDiff_flow hW
    (isCompact_Icc.prod hL) (fun p _ => BoundarylessManifold.isInteriorPoint) hW0
  have hstay : ∀ p : ℝ × M, p.2 ∉ K → ∀ r, (Θ r p).2 = p.2 := fun p hp r => by
    have := snd_eq_of_isMIntegralCurve hK.isClosed hWK (hΘc p) (t₀ := 0)
      (by simpa [hΘ0] using hp) r
    simpa [hΘ0] using this
  have hkeep : ∀ p : ℝ × M, p.2 ∈ K → ∀ r, (Θ r p).2 ∈ K := fun p hp r => by
    by_contra h
    have := snd_eq_of_isMIntegralCurve hK.isClosed hWK (hΘc p) (t₀ := r) h 0
    simp only [hΘ0] at this
    exact h (this ▸ hp)
  have hfst : ∀ p : ℝ × M, p.2 ∈ K → ∀ r, p.1 ∈ Ioo (-1 : ℝ) 2 → p.1 + r ∈ Ioo (-1 : ℝ) 2 →
      (Θ r p).1 = p.1 + r := by
    intro p hp r h0 hr
    have hu : ∀ t, HasDerivAt (fun t => (Θ t p).1) (χ ((Θ t p).1)) t := fun t => by
      refine (IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘc p) t).congr_deriv ?_
      rw [hW1, show η (Θ t p).2 = 1 from hη1.self_of_nhdsSet _ (hkeep p hp t), mul_one]
    have := IsotopyFlow.eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hu (t := r)
      (by simpa [hΘ0] using h0) (by simpa [hΘ0] using hr)
    simpa [hΘ0] using this
  have hpair : ∀ r ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ K, Θ r (0, x) = (r, (Θ r (0, x)).2) := fun r hr x hx =>
    Prod.ext (by simpa using hfst (0, x) hx r (by norm_num) (by simpa using hr)) rfl
  refine ⟨fun p => (Θ p.1 (0, p.2)).2, fun p => (Θ (-p.1) p).2,
    contMDiff_snd.comp (hΘ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))),
    contMDiff_snd.comp (hΘ.comp (contMDiff_fst.neg.prodMk contMDiff_id)), fun x => by simp [hΘ0],
    fun x hx t ht => ?_, fun t ht x => ?_⟩
  · by_cases hxK : x ∈ K
    · have h1 : IsMIntegralCurveOn (fun s => ((s, x) : ℝ × M)) W (Ioo (-1 : ℝ) 2) := fun s hs => by
        refine (((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
          (I' := I) x s)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
        refine Prod.ext ?_ ?_
        · show (1 : ℝ) = 1 * (W (s, x) : ℝ × E).1
          rw [hW1, hχ1 s ⟨hs.1.le, hs.2.le⟩, show η x = 1 from hη1.self_of_nhdsSet _ hxK]
          norm_num
        · show (0 : E) = (1 : ℝ) • (W (s, x) : ℝ × E).2
          rw [hW2, hY2 _ (hx s), smul_zero, smul_zero]
      exact (congrArg Prod.snd (hΘu _ (-1) 2 (by norm_num) h1 t ht)).symm
    · exact hstay (0, x) hxK t
  · by_cases hx : x ∈ K
    · have h1 := hpair t ht x hx
      have h2 : Θ (-t) (t, x) = (0, (Θ (-t) (t, x)).2) :=
        Prod.ext (by simpa using hfst (t, x) hx (-t) ht (by norm_num)) rfl
      refine ⟨?_, ?_, ?_⟩
      · show (Θ (-t) (t, (Θ t (0, x)).2)).2 = x
        rw [← h1, ← hΘadd, neg_add_cancel, hΘ0]
      · show (Θ t (0, (Θ (-t) (t, x)).2)).2 = x
        rw [← h2, ← hΘadd, add_neg_cancel, hΘ0]
      · refine ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (Θ t (0, x))).comp t
          (hΘc (0, x) t)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        show (1 : ℝ) • (W (Θ t (0, x)) : ℝ × E).2 = (1 : ℝ) • (Y (t, (Θ t (0, x)).2) : ℝ × E).2
        rw [hW2, h1, hχ1 t ⟨ht.1.le, ht.2.le⟩, one_smul]
    · have h1 : ∀ s, (Θ s (0, x)).2 = x := hstay (0, x) hx
      refine ⟨?_, ?_, ?_⟩
      · show (Θ (-t) (t, (Θ t (0, x)).2)).2 = x
        rw [h1, hstay (t, x) hx]
      · show (Θ t (0, (Θ (-t) (t, x)).2)).2 = x
        rw [hstay (t, x) hx, h1]
      · refine ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall h1)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        show (0 : E) = (1 : ℝ) • (Y (t, (Θ t (0, x)).2) : ℝ × E).2
        rw [h1, hY2 _ (hYK (t, x) hx), smul_zero]

end FurtherProofs.PropertyP
