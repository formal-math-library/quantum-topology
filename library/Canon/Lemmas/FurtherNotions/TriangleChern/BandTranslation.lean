/-
Left translations of the circles of a family.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FurtherNotions.TriangleChern.DualSpider

/-!
# Left translations exist

Disjoint circles on a surface have disjoint bands, and the circles of the bands at a small height on
the left of the core are translates of the circles.  They are embedded, disjoint from each other
and disjoint from the given circles.

## Main results

* `FurtherNotions.TriangleChern.isLeftTranslation_bandTranslate`: the circles of a band.
* `FurtherNotions.TriangleChern.exists_isLeftTranslation`: translations of a whole family.
-/

noncomputable section

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Isotopy
open scoped Topology ComplexConjugate Manifold ContDiff Real

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The circle of a band at the height `ε * s`. -/
def bandTranslate (G : ℝ × ℝ → S) (ε s : ℝ) : Circle → S :=
  Manifold.circleDescent fun θ => G (θ, ε * s)

/-- It is read from the angle. -/
theorem bandTranslate_exp (hG : IsBand G) (ε s θ : ℝ) :
    bandTranslate G ε s (Circle.exp θ) = G (θ, ε * s) :=
  Manifold.circleDescent_exp (fun θ => hG.periodic θ _) θ

variable [RiemannSurface S]

/-- The derivative of a band gives its orientation. -/
theorem bandArea_eq (hG : IsBand G) (p : ℝ × ℝ) :
    HS.bandArea G (G p) p = signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)) := by
  rw [HS.bandArea, show fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p = bandDeriv G p from
    (hG.hasFDerivAt_bandDeriv p).fderiv]

/-- One of the two sides of the core is its left. -/
theorem exists_bandSign (hG : IsBand G) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ θ, 0 < ε * HS.bandArea G (G (θ, 0)) (θ, 0) := by
  have hp : ∀ θ : ℝ, |((θ, 0) : ℝ × ℝ).2| < 1 := fun θ => by simp
  by_cases h0 : IsPositiveAt G 0
  · exact ⟨1, by simp, fun θ => by simpa using hG.bandArea_pos h0 (hp θ)⟩
  · refine ⟨-1, by simp, fun θ => ?_⟩
    have hne : HS.bandArea G (G (θ, 0)) (θ, 0) ≠ 0 := by
      rw [bandArea_eq hG]
      exact signedArea_unit_ne_zero (hG.bandDeriv_injective (hp θ))
    simpa using lt_of_le_of_ne (not_lt.1 (mt (hG.bandArea_pos_iff (hp θ)).1 h0)) hne

/-- **The circles of a band** are translates of its core to the left. -/
theorem isLeftTranslation_bandTranslate (hG : IsBand G) {γ : Circle → S}
    (hγ : ∀ θ, γ (Circle.exp θ) = G (θ, 0)) {ε : ℝ}
    (hε : ∀ θ, 0 < ε * HS.bandArea G (G (θ, 0)) (θ, 0)) :
    IsLeftTranslation γ (bandTranslate G ε) where
  continuous := by
    refine (contMDiff_circleDescent_family (c := fun p => G (p.2, ε * p.1))
      (hG.contMDiff.comp (ContDiff.contMDiff (by fun_prop))) fun t θ => hG.periodic θ _).continuous
  apply_zero := funext fun u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [bandTranslate_exp hG, mul_zero, hγ]
  exists_left θ := by
    set L := bandDeriv G (θ, 0)
    set M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.fst ℝ ℝ ℝ)
    refine ⟨L.comp M, ?_, ?_⟩
    · have h := HasFDerivAt.comp (0, θ) (f := M)
        (by simpa [M] using hG.hasFDerivAt_bandDeriv (θ, 0)) M.hasFDerivAt
      rw [hγ]
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      simp only [bandTranslate_exp hG]
      rfl
    · have h := hε θ
      have e : M (1, 0) = ε • ((0, 1) : ℝ × ℝ) := by simp [M]
      have e' : M (0, 1) = (1, 0) := by simp [M]
      rw [bandArea_eq hG] at h
      simp only [ContinuousLinearMap.comp_apply, e, e', map_smul, signedArea] at h ⊢
      simp
      linarith

/-- **Left translations exist** for disjoint smoothly embedded circles.  The translates at one time
are again disjoint and regularly embedded, and they are disjoint from the given circles. -/
theorem exists_isLeftTranslation [SigmaCompactSpace S] {d : ℕ} {e : Fin d → Circle → S}
    (he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k))
    (hd : Pairwise (onFun Disjoint (range ∘ e))) :
    ∃ e' : Fin d → ℝ → Circle → S, (∀ k, IsLeftTranslation (e k) (e' k)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, IsCurveFamily (fun k => e' k s) ∧
        ∀ j k, Disjoint (range (e j)) (range (e' k s)) := by
  have hγ := isCircleSystem_comp_exp he hd (K := ∅) fun i => disjoint_empty _
  obtain ⟨G, hG, hG0, -, hGd⟩ := exists_isBand hγ.contMDiff hγ.periodic hγ.velocity_ne_zero
    hγ.injective hγ.disjoint isClosed_empty fun i => disjoint_empty _
  choose ε hε hpos using fun k => exists_bandSign (hG k)
  have hcore : ∀ k θ, e k (Circle.exp θ) = G k (θ, 0) := fun k θ => (hG0 k θ).symm
  refine ⟨fun k => bandTranslate (G k) (ε k),
    fun k => isLeftTranslation_bandTranslate (hG k) (hcore k) (hpos k), fun s hs => ?_⟩
  have habs : ∀ k, |ε k * s| < 1 := fun k => by
    rw [abs_mul, hε, one_mul, abs_of_pos hs.1]
    exact hs.2
  have hsys : IsCircleSystem ∅ fun k θ => G k (θ, ε k * s) :=
    isCircleSystem_graph hG hGd (fun _ _ _ => notMem_empty _) le_rfl fun k =>
      ⟨id, fun _ => ε k * s, contDiff_id, fun _ => by simp, fun _ => rfl, contDiff_const,
        fun _ => rfl, fun _ => habs k, fun _ => by simp, fun _ => rfl⟩
  have hrange : ∀ k x, x ∈ range (bandTranslate (G k) (ε k) s) → ∃ θ, G k (θ, ε k * s) = x := by
    rintro k _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ, (bandTranslate_exp (hG k) _ _ _).symm⟩
  refine ⟨Diag.isCurveFamily_of_isSmoothEmbedding
    (fun k => hsys.isSmoothEmbedding_circleDescent k)
    fun i j hij => disjoint_left.2 fun x hi hj => ?_,
    fun j k => disjoint_left.2 fun x hj hk => ?_⟩
  · obtain ⟨θ, rfl⟩ := hrange i x hi
    obtain ⟨θ', h⟩ := hrange j _ hj
    exact hij (hGd i j _ _ (habs i) (habs j) h.symm)
  · obtain ⟨u, rfl⟩ := hj
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨θ', h⟩ := hrange k _ hk
    rw [hcore] at h
    obtain rfl := hGd k j _ _ (habs k) (by simp) h
    have := ((hG k).injective _ _ (habs k) (by simp) h).1
    have h0 : ε k = 0 := (mul_eq_zero.1 this).resolve_right hs.1.ne'
    simpa [h0] using hε k

end FurtherNotions.TriangleChern
