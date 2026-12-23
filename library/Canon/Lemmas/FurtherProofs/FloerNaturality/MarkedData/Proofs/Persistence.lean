/-
The counts over marked surfaces are locally constant.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.CarriedRegular
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamilyProduct
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.NearbyCounts

/-!
# The complexes over marked surfaces are locally constant

Let the complex structure of the surface of a pointed diagram move along a smooth curve of marked
surfaces, and let nearly symmetric paths move continuously over it.  If the path at the time `0` is
regular in index at most one on a set of generators that is closed under classes and on which
domains are ordered, then so are the paths at nearby times, and they have the same counts.

## Main definition

* `FurtherProofs.FloerNaturality.IsContinuousCurve V c J`: the paths `J t` are continuous at the
  time `0` along the curve `c` of marked surfaces.

## Main result

* `FurtherProofs.FloerNaturality.IsContinuousCurve.eventually`: the nearby times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality Metric

noncomputable section

namespace FurtherProofs.FloerNaturality

section Curve

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- Along the smooth curve `c` of marked surfaces the paths `J t` on the symmetric products are
continuous at the time `0`, for all identifications of the symmetric products near this time that
are those of the surfaces off closed subsets of `V`. -/
structure IsContinuousCurve (V : Set (SymmetricProductSpace S d)) (c : ℝ → MarkedSurface S)
    (J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)) :
    Prop where
  isSurfaceFamily : IsSurfaceFamily univ fun t => (c t).map
  tendsto : ∀ (τ : ℝ → ℝ) (W : Set (SymmetricProductSpace (c 0).Carrier d))
    (Φ : ∀ a, SymmetricProductSpace (c 0).Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c (τ a)).Carrier d) g g',
    ContDiff ℝ ∞ τ → (∀ᶠ a in 𝓝 0, τ a = a) → W ⊆ symmetricHomeomorph (c 0).map '' V →
    IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 W →
    Tendsto (fun a => pullbackPath (Φ a) (J (τ a))) (𝓝 0) (𝓝 (J 0))

end Curve

section Persistence

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  {c : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d)}

/-- **The complexes are locally constant.** -/
theorem IsContinuousCurve.eventually (hc : IsContinuousCurve A.nearDiagonal c J)
    (hJ : ∀ t, (markedData (c t) A).IsPath (J t)) (hk : D.k = 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)
    (hord : HasDomainOrder D S)
    (hlow : IsLowRegular (D := markedDiagram D (c 0)) p (markedGenerator D (c 0) '' S) (J 0)) :
    ∀ᶠ t in 𝓝 0,
      IsLowRegular (D := markedDiagram D (c t)) p (markedGenerator D (c t) '' S) (J t) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ Q,
        classCount (c t).map (range ∘ (markedDiagram D (c t)).lower)
            (range ∘ (markedDiagram D (c t)).upper) (J t) (markedGenerator D (c t) x).1
            (markedGenerator D (c t) y).1 Q =
          classCount (c 0).map (range ∘ (markedDiagram D (c 0)).lower)
            (range ∘ (markedDiagram D (c 0)).upper) (J 0) (markedGenerator D (c 0) x).1
            (markedGenerator D (c 0) y).1 Q := by
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hc.isSurfaceFamily.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedData (c t) A).metric)
      (fun t _ => (markedData (c t) A).toNearlySymmetricData.metric_mul_I)
      (fun t _ => metric_markedData (c t) A)
      (markedData (c 0) A).toNearlySymmetricData.isOpen_nearDiagonal
      (markedData (c 0) A).toNearlySymmetricData.diagonal_subset
  have hτev : ∀ᶠ a in 𝓝 (0 : ℝ), τ a = a :=
    eventually_of_mem (ball_mem_nhds 0 hε) hτid
  have hlim := hc.tendsto τ W Φ _ _ hτ hτev (nearDiagonal_markedData (c 0) A ▸ hWV) hF
  have hpull : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (markedData (c 0) A).nearDiagonal,
      pullbackPath (Φ a) (J (τ a)) s x =
        pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (c (τ a)).Carrier D.d))
          s x := by
    intro a s hs x hx
    have hΦx : Φ a x ∈ (markedData (c (τ a)) A).nearDiagonal := by
      rw [nearDiagonal_markedData, ← image_image_marking A.nearDiagonal (c 0) (c (τ a)),
        ← nearDiagonal_markedData (c 0) A, ← (hF.isInducedOff hWV (mem_univ a)).image_eq]
      exact mem_image_of_mem _ hx
    refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) x ?_
    rw [intertwines_pullbackPath, intertwines_pullbackPath]
    exact (hJ (τ a)).2.1 s hs _ hΦx _
  have H : IsNearbyPaths (markedData (c 0) A) Φ id (fun a => pullbackPath (Φ a) (J (τ a))) 0 (J 0)
      (𝓝 0) :=
    .of_eq_pullback hF hWV (hJ 0) tendsto_id hlim
      (Eventually.of_forall fun a =>
        (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ a) _)).1 (hJ (τ a)).1)
      (Eventually.of_forall hpull)
  have hS₀ := isClassClosed_marked (c 0) hS
  have hord₀ := hasDomainOrder_marked (c 0) hord
  set P : ℝ → Prop := fun t =>
    IsLowRegular (D := markedDiagram D (c t)) p (markedGenerator D (c t) '' S) (J t) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ Q,
        classCount (c t).map (range ∘ (markedDiagram D (c t)).lower)
            (range ∘ (markedDiagram D (c t)).upper) (J t) (markedGenerator D (c t) x).1
            (markedGenerator D (c t) y).1 Q =
          classCount (c 0).map (range ∘ (markedDiagram D (c 0)).lower)
            (range ∘ (markedDiagram D (c 0)).upper) (J 0) (markedGenerator D (c 0) x).1
            (markedGenerator D (c 0) y).1 Q with hP
  show ∀ᶠ t in 𝓝 0, P t
  filter_upwards [H.eventually_ncard_eq hF hWV (hJ 0) hk hp hp' hS₀ hlow hord₀,
    H.eventually_isLowRegular hF hWV (hJ 0) hk hp hp' hS₀ hlow hord₀, hτev] with a hcount hreg hτa
  rw [← hτa]
  have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (τ a)).map) univ :=
    hF.isOrientationPreservingOn (mem_univ a)
      (markedData (c 0) A).toNearlySymmetricData.metric_mul_I
  have hball : a ∈ ball (0 : ℝ) (|a| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have heq := pushforward_markedDiagram (D := D) (c 0) (c (τ a)) hh
  refine ⟨?_, fun x hx y hy Q => ?_⟩
  · have h1 := hreg.carried hF hWV (subset_univ _) hball hh
    rw [show pullbackPath (Φ a).symm (pullbackPath (Φ a) (J (τ a))) = J (τ a) from
      transport_pullbackPath (J (τ a))] at h1
    exact (isLowRegular_pushforward_iff (c 0) (c (τ a)) hh).1 h1
  · have h1 := classCount_of_isTrivialisedFamily (c 0).map Q hF hWV (subset_univ _) hball hh
      (J (τ a)) (markedGenerator D (c 0) x) (markedGenerator D (c 0) y)
    refine Eq.trans ?_ (h1.trans (classCount_congr _ Q fun φ hφ => hcount _ (mem_image_of_mem _ hx)
      _ (mem_image_of_mem _ hy) φ hφ))
    exact (classCount_pushforward_markedDiagram (c 0) (c (τ a)) hh (J (τ a)) x y Q).symm

end Persistence

end FurtherProofs.FloerNaturality
