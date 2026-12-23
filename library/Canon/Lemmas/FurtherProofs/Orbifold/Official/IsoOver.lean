/-
Isomorphisms of bifold bundles over open sets, in the frames of the charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Isomorphisms over open sets

An isomorphism of two bifold bundles over an open set is a family of rotations of the frames of the
charts which commutes with the changes of frames.

## Main definition

* `FurtherProofs.Orbifold.Official.IsIsoOver P Q O τ`: isomorphisms over an open set.

## Main result

* `FurtherProofs.Orbifold.Official.IsIsoOver.mul_eq`: isomorphisms at the singular points.
-/

open scoped ContDiff Manifold Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

theorem isOpen_inter_preimage_chart (A : BifoldAtlas n I M S) (i : A.Index) {O : Set M}
    (hO : IsOpen O) : IsOpen (A.domain i ∩ A.chart i ⁻¹' O) :=
  (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO

/-- The rotations `τ` of frames over the set `O` are an isomorphism of the bundles `P` and `Q`
there. -/
structure IsIsoOver (P Q : BifoldBundle A) (O : Set M) (τ : FrameZeroForm A) : Prop where
  contDiffOn (i : A.Index) : ContDiffOn ℝ ∞ (τ i) (A.domain i ∩ A.chart i ⁻¹' O)
  isRotation {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ O → IsRotation (τ i x)
  transition_mul {i j : A.Index} {x y : Coord n} : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → A.chart i x ∈ O →
      Q.transition i j x y * τ i x = τ j y * P.transition i j x y

/-- An isomorphism commutes with the changes of frames, also at singular points. -/
theorem IsIsoOver.mul_eq {P Q : BifoldBundle A} {O : Set M} {τ : FrameZeroForm A}
    (hτ : IsIsoOver P Q O τ) (hO : IsOpen O) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} {h h' : Coord n → End3} (H : IsFrameChange P i j U ψ h)
    (H' : IsFrameChange Q i j U ψ h') {r : Coord n} (hr : r ∈ U) (hrO : A.chart i r ∈ O) :
    h' r * τ i r = τ j (ψ r) * h r := by
  have h1 : IsOpen (U ∩ (A.domain i ∩ A.chart i ⁻¹' O)) :=
    H.isLift.1.inter (isOpen_inter_preimage_chart A i hO)
  refine eqOn_of_isFree (T := A.axes i) h1 ((H'.contDiffOn.continuousOn.mono inter_subset_left).mul
    ((hτ.contDiffOn i).continuousOn.mono inter_subset_right))
    (((hτ.contDiffOn j).continuousOn.comp (H.isLift.2.2.2.1.continuousOn.mono inter_subset_left)
      fun x hx => ⟨H.isLift.2.2.1 hx.1, ?_⟩).mul
        (H.contDiffOn.continuousOn.mono inter_subset_left)) (fun x hx hf => ?_)
    ⟨hr, H.isLift.2.1 hr, hrO⟩
  · rw [mem_preimage, H.isLift.2.2.2.2 x hx.1]
    exact hx.2.2
  · have h2 := hτ.transition_mul ⟨hx.2.1, hf⟩ ⟨H.isLift.2.2.1 hx.1,
      (isFree_iff_of_isLift H.isLift hx.1).2 hf⟩ (H.isLift.2.2.2.2 x hx.1).symm hx.2.2
    rwa [← H.apply_eq hx.1 hf, ← H'.apply_eq hx.1 hf] at h2

end FurtherProofs.Orbifold.Official
