/-
The signed count of a family of complex structures on a diagram of genus one.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceStrips
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceTaming

/-!
# Families of complex structures on a diagram of genus one

On a surface the strips of a family of complex structures that begins at a tamed path are maps that
keep the orientation.  So their classes have non-negative domains.  Where the classes of Maslov
index zero with non-negative domain have domain zero, all strips of index zero are constant, and the
signed count of the family is that of the constant strips: one from each generator to itself.

## Main results

* `FurtherNotions.SignedEdges.strip_surface`: strips have non-negative domains and, with domain zero,
  are constant.
* `FurtherNotions.SignedEdges.IsLowDiagram`: the condition on the diagram.
* `FurtherNotions.SignedEdges.signedStripCount_surface`: the signed count.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence

noncomputable section

namespace FurtherNotions.SignedEdges

section Strips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus a) (torus b) x y}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The strips of a family of complex structures on a surface** lie in classes with non-negative
domains, and those in classes with domain zero are constant. -/
theorem strip_surface (hd : d = 1) (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hN : IsChartNull (⋃ k, a k ∪ b k))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hK : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v : Fin d → ℂ, v ≠ 0 →
      0 < standardForm d v (K s t p v))
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ)
    {f : S → ℤ} (hf : IsDomain a b φ f) :
    (∀ p ∈ offCurves a b, 0 ≤ f p) ∧ ((∀ p ∈ offCurves a b, f p = 0) → ∀ z, u z = x) := by
  subst hd
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  have hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ p, ∀ v : Fin 1 → ℂ, v ≠ 0 →
      0 < ((show Fin 1 → ℂ from K (stripCoordinate z) (stripTime z) p v) 0 / v 0).im :=
    fun z hz p v hv => (taming_pos_iff (isTamingForm_standardForm 1) hv).1
      (hK p _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ v hv)
  exact ⟨isDomain_nonneg_surface hsm hF heq hW hφ hN hf ha hb,
    eq_const_surface hsm hF heq hW hφ hN hf g⟩

end Strips

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The diagram has genus one and a class of Maslov index zero whose domain is non-negative has
domain zero. -/
structure IsLowDiagram (D : AnalyticDiagram o) : Prop where
  /-- The genus. -/
  genus : D.genus = 1
  /-- The classes of index zero. -/
  domain : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (f : D.Surface → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0

variable {J : D.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}

/-- **The signed count of a family of complex structures that begins at a path**: there is one strip
from each generator to itself, at multiplicity zero and with the sign one, and no other. -/
theorem signedStripCount_surface (hD : IsLowDiagram D) (hK : BeginsAt K J T)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (or : D.Orientations) [DecidableEq D.Generator] (x y : D.Generator) (n : ℤ) :
    signedStripCount D.basepoint or J K T x y n = if y = x ∧ n = 0 then 1 else 0 := by
  have hd : D.genus + 1 - 1 = 1 := by rw [hD.genus]
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  obtain ⟨hI, hs⟩ := scaledPath_mem hJ
  have hJt := D.isTamedPath hJ
  have hι := D.isDiagram.complexStructure
  -- a smooth map with injective derivative has a smooth left inverse nearby
  have hinv : ∀ (W : ℂ → EuclideanSpace ℝ (Fin 3)) (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (z : ℂ),
      ContDiffAt ℝ ∞ W z → HasFDerivAt W A z → Function.Injective A →
      ∃ h : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffAt ℝ ∞ h (W z) ∧
        ∀ᶠ w in nhds z, h (W w) = w := by
    intro W A z hW hA hi
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ, ∀ v, L (A v) = v := by
      obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
        (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (LinearMap.ker_eq_bot.2 hi)
      exact ⟨LinearMap.toContinuousLinearMap L, fun v => LinearMap.congr_fun hL v⟩
    have hd' : HasFDerivAt (L ∘ W)
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z :=
      (L.hasFDerivAt.comp z hA).congr_fderiv (ContinuousLinearMap.ext fun v => hL v)
    have hc' : ContDiffAt ℝ ∞ (L ∘ W) z := L.contDiff.contDiffAt.comp z hW
    exact ⟨hc'.localInverse hd' (by simp) ∘ L,
      (hc'.to_localInverse hd' (by simp)).comp (W z) L.contDiff.contDiffAt,
      (hc'.hasStrictFDerivAt' hd' (by simp)).eventually_left_inverse⟩
  -- a curve on the surface is smooth where its image in the three-manifold is
  have key : ∀ c : Circle → D.Surface, ContMDiff (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c) →
      ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
    intro c hc t
    have hcont : Continuous c := hι.isEmbedding.continuous_iff.2 hc.continuous
    have hr : range 𝓘(ℝ, ℂ) ∈ nhds (extChartAt 𝓘(ℝ, ℂ) (c t) (c t)) := by simp
    obtain ⟨h, hh, hl⟩ := hinv (writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡 3) (c t) D.inclusion)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (c t)) (extChartAt 𝓘(ℝ, ℂ) (c t) (c t))
      ((contMDiffAt_iff.1 (hι.contMDiff (c t))).2.contDiffAt hr)
      (((hι.contMDiff (c t)).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt hr)
      (hι.injective_mfderiv (c t))
    have hp : writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡 3) (c t) D.inclusion
        (extChartAt 𝓘(ℝ, ℂ) (c t) (c t)) =
        extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion (c t)) :=
      congrArg (fun q => extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion q))
        (extChartAt_to_inv (I := 𝓘(ℝ, ℂ)) (c t))
    have hz : h (extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion (c t))) =
        extChartAt 𝓘(ℝ, ℂ) (c t) (c t) := (congrArg h hp).symm.trans hl.self_of_nhds
    rw [hp] at hh
    have h0 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (extChartAt (𝓡 3) (D.inclusion (c t))) ((D.inclusion ∘ c) t) := contMDiffAt_extChartAt
    have h1 := h0.comp t (hc t)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ h
        (extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion (c t))) := hh.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) (c t)).symm
        (extChartAt 𝓘(ℝ, ℂ) (c t) (c t)) :=
      (contMDiffOn_extChartAt_symm (c t)).contMDiffAt (extChartAt_target_mem_nhds (c t))
    have hU : ∀ᶠ s in nhds t, c s ∈ (extChartAt 𝓘(ℝ, ℂ) (c t)).source :=
      hcont.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (c t))
    have hT : Filter.Tendsto (fun s => extChartAt 𝓘(ℝ, ℂ) (c t) (c s)) (nhds t)
        (nhds (extChartAt 𝓘(ℝ, ℂ) (c t) (c t))) :=
      (continuousAt_extChartAt (c t)).tendsto.comp hcont.continuousAt.tendsto
    refine (h3.comp_of_eq (h2.comp_of_eq h1 rfl) hz).congr_of_eventuallyEq ?_
    filter_upwards [hU, hT.eventually hl] with s hs hv
    have e := (extChartAt 𝓘(ℝ, ℂ) (c t)).left_inv hs
    change h (extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion
      ((extChartAt 𝓘(ℝ, ℂ) (c t)).symm (extChartAt 𝓘(ℝ, ℂ) (c t) (c s))))) =
      extChartAt 𝓘(ℝ, ℂ) (c t) (c s) at hv
    rw [e] at hv
    change c s = (extChartAt 𝓘(ℝ, ℂ) (c t)).symm
      (h (extChartAt (𝓡 3) (D.inclusion (c t)) (D.inclusion (c s))))
    rw [hv, e]
  have ha : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.lower k) := fun k =>
    key (D.lower k) (D.isDiagram.lower_isSmoothEmbedding k).isImmersion.contMDiff
  have hb : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.upper k) := fun k =>
    key (D.upper k) (D.isDiagram.upper_isSmoothEmbedding k).isImmersion.contMDiff
  refine signedStripCount_eq or hK.complex (fun x y φ h0 u hu => ?_) (fun x ε => ?_) x y n
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨h1, h2⟩ := strip_surface hd (fun k => (isCompact_range (ha k).continuous).isClosed)
      (fun k => (isCompact_range (hb k).continuous).isClosed)
      (isChartNull_iUnion fun k => (isChartNull_range (ha k)).union (isChartNull_range (hb k)))
      D.metric (fun p s hs t v hv => hK.pos hd hJt (isTamingForm_standardForm _) p hs t hv) hu hf
    exact h2 (hD.domain x y φ f h0 hf h1)
  · refine hasStripSign_const_iff hF hI (hK.isTamedJoining hd hJt F)
      (fun t ht => funext fun s => ?_) hs x hK.complex hJ (hK.isCommonForm hd hJt F x) ε
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · simp only [familyPaths, if_pos h]
      exact hK.early t (by linarith [le_abs_self T]) s h
    · simp only [familyPaths, if_neg h]

end Diagram

end FurtherNotions.SignedEdges

end
