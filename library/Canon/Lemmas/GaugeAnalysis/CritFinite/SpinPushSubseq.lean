/-
One marking of a bundle serves infinitely many members of a sequence of markings carried to it.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.GaugeAnalysis.Marking.TransverseCurve
import Mathlib.Data.Nat.Nth

/-!
# A marking for a subsequence

Marked bundles that are isomorphic to one bundle `Q` carry their markings to `Q`.  Where the
markings of `Q` fall in finitely many classes, one marking of `Q` serves a subsequence of them.

## Main results

* `GaugeAnalysis.exists_subseq_marking`: the subsequence.
* `GaugeAnalysis.exists_subseq_marking_of_isTransverseCurve`: off a closed curve in a closed
  three-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.BifoldConnection

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w R : Set M} {A : BifoldAtlas n I M S}

/-- **A marking for a subsequence.**  If markings of `Q` fall in finitely many classes then, of
markings of bundles isomorphic to `Q`, a subsequence is carried to one marking of `Q`. -/
theorem exists_subseq_marking {Q : BifoldBundle A}
    (hfin : ∃ s : Set (SpinLift Q R), s.Finite ∧ (∀ L ∈ s, L.IsMarking U w) ∧
      ∀ L : SpinLift Q R, L.IsMarking U w → ∃ L₀ ∈ s, L.IsCompatible L₀ R fun _ _ => 1)
    {P : ℕ → BifoldBundle A} (L : ∀ k, SpinLift (P k) R) (hL : ∀ k, (L k).IsMarking U w)
    (τ : ℕ → FrameZeroForm A) (hτ : ∀ k, (P k).IsBundleIso Q (τ k)) :
    ∃ (φ : ℕ → ℕ) (L₀ : SpinLift Q R), StrictMono φ ∧ L₀.IsMarking U w ∧
      ∀ k, (L (φ k)).IsCompatible L₀ R (τ (φ k)) := by
  obtain ⟨s, hs, hmark, hsel⟩ := hfin
  choose L' hL' hc using fun k => exists_markingPush (hτ k) (hL k)
  choose L₀ h₀ hc₀ using fun k => hsel (L' k) (hL' k)
  have := hs.to_subtype
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber fun k => (⟨L₀ k, h₀ k⟩ : s)
  have hinf : (((fun k => (⟨L₀ k, h₀ k⟩ : s)) ⁻¹' {a}) : Set ℕ).Infinite := Set.infinite_coe_iff.1 ha
  refine ⟨fun k => Nat.nth (fun j => (⟨L₀ j, h₀ j⟩ : s) = a) k, a.1,
    Nat.nth_strictMono hinf, hmark a.1 a.2, fun k => ?_⟩
  set j := Nat.nth (fun j => (⟨L₀ j, h₀ j⟩ : s) = a) k
  have hj : L₀ j = a.1 := congrArg Subtype.val (Nat.nth_mem_of_infinite hinf k)
  rw [← hj]
  simpa using isCompatible_trans (isBundleIso_refl Q) subset_rfl (hc j) (hc₀ j)

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold J Y]

/-- Off a closed curve in a closed three-manifold a subsequence of marked connections on bundles
isomorphic to `Q` is carried to one marking of `Q`. -/
theorem exists_subseq_marking_of_isTransverseCurve {A : BifoldAtlas 3 J Y (∅ : Set Y)}
    {θ : Y → ℂ} {w : Set Y} (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w)
    (c : ℕ → MarkedConnection A univ w) {Q : BifoldBundle A} (τ : ℕ → FrameZeroForm A)
    (hτ : ∀ k, (c k).bundle.IsBundleIso Q (τ k)) :
    ∃ (φ : ℕ → ℕ) (L₀ : SpinLift Q (univ \ (∅ ∪ w))), StrictMono φ ∧ L₀.IsMarking univ w ∧
      ∀ k, (c (φ k)).spin.IsCompatible L₀ (univ \ (∅ ∪ w)) (τ (φ k)) :=
  exists_subseq_marking (Marking.exists_finite_markings hw Q) (fun k => (c k).spin)
    (fun k => (c k).isMarking) τ hτ

end GaugeAnalysis
