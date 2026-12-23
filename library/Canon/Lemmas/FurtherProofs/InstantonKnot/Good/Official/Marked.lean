/-
Good perturbations need to be tested on one marked bundle only.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Trajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathBetween

/-!
# One marked bundle suffices

An isomorphism of marked bundles carries trajectories to trajectories and keeps their regularity.
Marked bundles with the same transverse curve are isomorphic, so a perturbation is good if it is
so on one of them.

## Main results

* `isRegular_of_carries`: the regularity of trajectories.
* `isGoodUpTo_of_marked`: good perturbations.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.TwistedOrientation
open GaugeAnalysis.BifoldConnection FarTopology.Excision.FrameHolonomy InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {w : Set M}
  {P Q : BifoldBundle A} {g : BifoldMetric A} {π : Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {L' : SpinLift Q (univ \ (∅ ∪ w))} {τ : FrameZeroForm A}

/-- **Isomorphisms of marked bundles carry trajectories.** -/
private theorem isFlowLine_carriedForm (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) {α β : FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) {B : ℝ → FrameOneForm A} (h : IsFlowLine g π L α β B) :
    IsFlowLine g π L' (carriedForm τ α) (carriedForm τ β) fun t => carriedForm τ (B t) :=
  have h1 := (isPathBetween_of_isFlowLine h).carriedForm hα hβ hτ
  ⟨h1.isConnection, h1.contDiffOn, ((isGradientPath_of_isFlowLine h).carried hτ hL).deriv_add,
    h1.left, h1.right⟩

/-- **Regularity is kept by isomorphisms of marked bundles.** -/
theorem isRegular_of_carries (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ)
    {B B' : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t)) (hB' : ∀ t, Q.IsConnection (B' t))
    (hc : ∀ t, Carries τ (B t) (B' t)) (h : IsRegular g π L B) : IsRegular g π L' B' := by
  intro y hy
  obtain ⟨u, hu, h1⟩ := h _ (conjugate_mem_cylinderSections (isBundleIso_star hτ) hy)
  have h2 : conjugate τ (conjugate (fun i x => star (τ i x)) y) = y :=
    (conjugate_star_conjugate hτ.2.1 (mem_weightedSections_of_mem_cylinderSections hy)).2
  have h3 := agreeOnCharts_conjugate (m := 0) (c := 0) (z := 0) hτ hL hB hB' hc hu
    (by simpa using h1)
  exact ⟨_, conjugate_mem_cylinderSections hτ hu, by simpa [h2] using h3⟩

/-- **One marked bundle suffices** to test that a perturbation is good. -/
theorem isGoodUpTo_of_marked [CompactSpace M] (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {θ : M → ℂ}
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (c : MarkedConnection A univ w) {k : ℤ}
    (h : ∀ α ∈ criticalForms g π c.spin, IsNondegenerate g π c.spin α)
    (h' : ∀ α ∈ criticalForms g π c.spin, ∀ β ∈ criticalForms g π c.spin, ∀ C,
      IsFlowLine g π c.spin α β C →
        RegularUpTo k (HasIndex g π c.spin C) (IsRegular g π c.spin C)) :
    IsGoodUpTo g π k := by
  refine (Supplements.isGoodUpTo_iff_isGoodOver ho hA).2 fun c' hα => ?_
  obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hwθ c'.isMarking c.isMarking
  refine ⟨?_, fun β hβ B hB d hd hi => ?_⟩
  · have h1 := mem_criticalSet_carriedForm hα hτ hL
    exact isNondegenerate_of_carries g _ hτ (carries_carriedForm hτ) hα.1 h1.1 hL (h _ h1)
  · have h1 := isFlowLine_carriedForm hτ hL hα.1 hβ.1 hB
    have h2 t : Carries τ (B t) (carriedForm τ (B t)) := carries_carriedForm hτ
    exact isRegular_of_carries (isBundleIso_star hτ) (isCompatible_symm hτ hL) h1.1 hB.1
      (fun t => carries_star hτ (h2 t)) (h' _ (mem_criticalSet_carriedForm hα hτ hL) _
        (mem_criticalSet_carriedForm hβ hτ hL) _ h1 d hd
        (hasIndex_of_carries hτ hL hB.1 h1.1 h2 hi))

end FurtherProofs.InstantonKnot.Official
