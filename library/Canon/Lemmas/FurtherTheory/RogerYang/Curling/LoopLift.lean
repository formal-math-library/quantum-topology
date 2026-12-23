/-
Lifts of the closed curves of a punctured surface.
-/
import Canon.Lemmas.Covering.NullSegment
import Canon.Lemmas.Skein.RogerYang.Classical.KnotInvariance
import Canon.Lemmas.Teichmuller.Penner.WPClosedGeodesic

/-!
# Lifts of closed curves

A closed curve of a punctured surface is a map of the circle, and it has a lift to the upper
half-plane that one element of the group moves forward.  A part of a curve is a null-homotopic loop
if and only if its lift is closed.

## Main results

* `FurtherTheory.RogerYang.exists_circleMap`: a closed curve is a map of the circle.
* `FurtherTheory.RogerYang.exists_lift_loop`: the lift of a closed curve.
* `FurtherTheory.RogerYang.exists_nullhomotopic_iff`: null-homotopic parts.
-/

open scoped Manifold MatrixGroups
open UpperHalfPlane Set Topology Skein.RogerYang.Classical

namespace FurtherTheory.RogerYang

variable {Sbar S : Type*} [TopologicalSpace Sbar] [TopologicalSpace S] {ι : S → Sbar}
  {k : ℝ → Sbar}

/-- A closed curve of the punctured surface is a map of the circle. -/
theorem exists_circleMap (hι : IsEmbedding ι) (hk : Continuous k) (hper : Function.Periodic k 1)
    (hmem : ∀ s, k s ∈ range ι) :
    ∃ f : C(Circle, S), ∀ s : ℝ, ι (f (Circle.exp (2 * Real.pi * s))) = k s := by
  choose g hg using hmem
  obtain ⟨K, hK⟩ := Teichmuller.exists_continuous_descend (X := Unit) (f := fun q => g q.2)
    ((hι.continuous_iff.2 (hk.congr fun s => (hg s).symm)).comp continuous_snd)
    fun _ s => hι.injective (by rw [hg, hg, hper])
  exact ⟨K.comp ⟨fun u => ((), u), by fun_prop⟩, fun s => (congrArg ι (hK () s)).trans (hg s)⟩

omit [TopologicalSpace Sbar] in
/-- **A part of a curve is null-homotopic if and only if its lift is closed.** -/
theorem exists_nullhomotopic_iff (hι : Function.Injective ι) {p : ℍ → S} (hp : IsCoveringMap p)
    {l : ℝ → ℍ} {s t : ℝ} (hst : s ≤ t) (hl : ContinuousOn l (Icc s t))
    (hk : ∀ u ∈ Icc s t, ι (p (l u)) = k u) :
    (∃ β : C(AddCircle (1 : ℝ), S), β.Nullhomotopic ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ι (β u) = k (s + u * (t - s))) ↔ l s = l t := by
  rw [← hp.exists_nullhomotopic_iff (k := fun u => p (l u)) hst hl fun _ _ => rfl]
  refine exists_congr fun β => and_congr_right fun _ => forall₂_congr fun u hu => ?_
  rw [← hk _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩]
  exact hι.eq_iff

/-- A closed curve of the punctured surface has a lift that one element of the group moves
forward. -/
theorem exists_lift_loop [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}
    (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι) (hk : Continuous k)
    (hper : Function.Periodic k 1) (hmem : ∀ s, k s ∈ range ι) :
    ∃ (l : C(ℝ, ℍ)) (M : SL(2, ℝ)), M ∈ Γ ∧ (∀ s, ι (p (l s)) = k s) ∧
      ∀ s, l (s + 1) = M • l s := by
  obtain ⟨L, M, hM, hL, hLM⟩ := exists_lift_periodic hΓ hι (f := fun q => k q.2)
    (hk.comp continuous_snd) (fun _ => hper) fun q => hmem q.2
  exact ⟨L.comp ⟨fun s => (0, s), by fun_prop⟩, M, hM, fun s => hL (0, s),
    fun s => (hLM 0 s).symm⟩

end FurtherTheory.RogerYang
