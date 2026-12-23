/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Basic
import Canon.Lemmas.Surface.NormalCurve.Exists
import Canon.Lemmas.Surface.NormalCurve.Isotopic
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Lemmas.SurfaceDiagram.TimeDiffeo

/-!
# The coordinates of a lamination

The coordinates of a rational `A`-lamination belong to the edges of an ideal triangulation of the
surface, or of the dual trivalent graph. The curves of the lamination are retracted to the graph in
such a way that no curve runs along an edge and then back. The coordinate of an edge is half the
total weight of the curves that run along it (Fock and Goncharov, 12.1). A retracted curve is here a
curve that crosses the edges of the triangulation transversally and in which no piece inside a face
returns to the side where it came from.

Every lamination has a collection of curves in this position, and the coordinates do not depend on
its choice.

## Main definitions

* `FockGoncharov.WeightedCurves.IsTaut`: the curves run through the faces without returning.
* `FockGoncharov.WeightedCurves.coord`: half the total weight of the curves that cross an edge.
* `FockGoncharov.edgeNumber`: the number of points on an edge of a taut curve in a homotopy class.

## Main statements

* `FockGoncharov.ALamination.exists_isTaut`: every lamination has a taut collection of curves.
* `FockGoncharov.ALamination.coord_eq_of_mk_eq`: taut collections of the same lamination have the
  same coordinates.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

section Isotopic

variable {γ γ' : ℝ → S}

/-- Homotopic simple closed curves that do not bound a disc are isotopic. -/
theorem UnorientedHomotopic.smoothIsotopic (o : Manifold.Orientation (𝓡∂ 2) S)
    (h : UnorientedHomotopic γ γ') (hγ : Surface.IsCurveSystem fun _ : Fin 1 => γ)
    (hγ' : Surface.IsCurveSystem fun _ : Fin 1 => γ')
    (hd : ¬ Surface.BoundsSmoothDisk (range γ)) : Surface.SmoothIsotopic (range γ) (range γ') := by
  obtain ⟨ε, hε, h⟩ := h
  have hm : Surface.IsSmoothMulticurve (⋃ _ : Fin 1, range γ) :=
    ⟨1, fun _ => range γ, fun i => ⟨hγ.isSmoothSimpleClosedCurve i, hd⟩,
      hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨hs, hU⟩ := hγ'.comp_equiv_mul (Equiv.refl _) fun _ => hε
  have hiso := (hγ.smoothIsotopic_of_homotopic o hs hm fun _ => h).2
  rwa [hU, iUnion_const, iUnion_const] at hiso

/-- A curve isotopic to a curve that surrounds a hole surrounds a hole. -/
theorem _root_.Surface.SmoothIsotopic.isPeripheralLoop {C D : Set S}
    (h : Surface.SmoothIsotopic C D) (hC : Surface.IsPeripheralLoop C) :
    Surface.IsPeripheralLoop D := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := h
  exact hC.image_homeomorph (Skein.SurfaceDiagram.timeDiffeo Φ hΦ 1).toHomeomorph

end Isotopic

namespace WeightedCurves

variable (lam) in
/-- A collection of curves is *taut* for the ideal triangulation `lam` when every curve crosses the
edges transversally and no piece of it in a face returns to the side where it came from. -/
def IsTaut (L : WeightedCurves S) : Prop :=
  ∀ i, lam.IsEdgeTransverse (L.curve i) ∧ lam.HasNoReturn (L.curve i)

variable (lam) in
/-- The *coordinate* of a collection of weighted curves at the edge `e`: half the total weight of
the curves that cross the edge. A curve is counted as often as it crosses the edge. -/
noncomputable def coord (L : WeightedCurves S) (e : E) : ℚ :=
  (∑ i, L.weight i * (range (L.curve i) ∩ lam.edgeSet e).ncard) / 2

/-- The curves of a collection form a multicurve. -/
theorem isSmoothMulticurve (L : WeightedCurves S) :
    Surface.IsSmoothMulticurve (⋃ i, range (L.curve i)) :=
  ⟨L.size, fun i => range (L.curve i), fun i => ⟨L.isCurveSystem.isSmoothSimpleClosedCurve i,
    L.not_boundsSmoothDisk i⟩, L.isCurveSystem.pairwise_disjoint_range, rfl⟩

/-- The curves of a taut collection are in normal position. -/
theorem IsTaut.isNormalSystem (o : Manifold.Orientation (𝓡∂ 2) S) {L : WeightedCurves S}
    (h : L.IsTaut lam) : lam.IsNormalSystem L.curve where
  toIsCurveSystem := L.isCurveSystem
  exists_mem_edgeSet i := L.isCurveSystem.exists_mem_edgeSet o L.isSmoothMulticurve i
  isEdgeTransverse i := (h i).1
  hasNoReturn i := (h i).2

/-- One curve of a collection. -/
theorem isCurveSystem_single (L : WeightedCurves S) (i : Fin L.size) :
    Surface.IsCurveSystem fun _ : Fin 1 => L.curve i :=
  L.isCurveSystem.comp_injective (Function.injective_of_subsingleton fun _ : Fin 1 => i)

end WeightedCurves

/-- Disjoint simple closed curves that are not null-homotopic are homotopic to curves in normal
position. -/
theorem exists_isNormalSystem_loopHomotopic [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : Surface.IsCurveSystem γ) (hn : ∀ i x, ¬ Surface.LoopHomotopic (γ i) fun _ => x) :
    ∃ η : Fin n → ℝ → S, lam.IsNormalSystem η ∧ ∀ i, Surface.LoopHomotopic (γ i) (η i) := by
  obtain ⟨γ₁, hγ₁, ht₁, hH₁⟩ :=
    Surface.IdealTriangulation.exists_isEdgeTransverse_loopHomotopic h hγ
  obtain ⟨η, hη, ht, hr, hH₂⟩ :=
    Surface.IdealTriangulation.exists_hasNoReturn_loopHomotopic h hγ₁ ht₁
  have hH i : Surface.LoopHomotopic (γ i) (η i) := (hH₁ i).trans (hH₂ i)
  refine ⟨η, ⟨hη, fun i => ?_, ht, hr⟩, hH⟩
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ :=
    Surface.IdealTriangulation.exists_nullHomotopy_of_forall_notMem_edgeSet (lam := lam)
      (hη.contMDiff i).continuous (hη.periodic i) hne
  exact hn i x ((hH i).trans hx)

section EdgeNumber

open Classical in
variable (lam) in
/-- The *edge number* of a closed curve `γ` at the edge `e`: the number of points on `e` of a taut
simple closed curve that is homotopic to `γ`. If there is no such curve, the value is `0`. -/
noncomputable def edgeNumber (γ : ℝ → S) (e : E) : ℕ :=
  if h : ∃ δ, lam.IsNormalSystem (fun _ : Fin 1 => δ) ∧ UnorientedHomotopic γ δ then
    (range h.choose ∩ lam.edgeSet e).ncard
  else 0

variable [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The edge number is that of any taut curve in the homotopy class. -/
theorem edgeNumber_eq (h : lam.IsSmooth (𝓡∂ 2) o) {γ δ : ℝ → S}
    (hδ : lam.IsNormalSystem fun _ : Fin 1 => δ) (hγ : UnorientedHomotopic γ δ) (e : E) :
    edgeNumber lam γ e = (range δ ∩ lam.edgeSet e).ncard := by
  have hex : ∃ δ, lam.IsNormalSystem (fun _ : Fin 1 => δ) ∧ UnorientedHomotopic γ δ := ⟨δ, hδ, hγ⟩
  obtain ⟨ε, hε, hH⟩ := hex.choose_spec.2.symm.trans hγ
  rw [edgeNumber, dif_pos hex]
  exact hex.choose_spec.1.ncard_eq_of_loopHomotopic h hδ hε hH e

/-- Homotopic curves have the same edge numbers. -/
theorem edgeNumber_congr (h : lam.IsSmooth (𝓡∂ 2) o) {γ γ' : ℝ → S}
    (hγ : UnorientedHomotopic γ γ') (e : E) : edgeNumber lam γ e = edgeNumber lam γ' e := by
  by_cases hex : ∃ δ, lam.IsNormalSystem (fun _ : Fin 1 => δ) ∧ UnorientedHomotopic γ δ
  · obtain ⟨δ, hδ, hδ'⟩ := hex
    rw [edgeNumber_eq h hδ hδ', edgeNumber_eq h hδ (hγ.symm.trans hδ')]
  · rw [edgeNumber, edgeNumber, dif_neg hex, dif_neg]
    exact fun ⟨δ, hδ, hδ'⟩ => hex ⟨δ, hδ, hγ.trans hδ'⟩

/-- The edge numbers of the curves of a normal curve system. -/
theorem edgeNumber_eq_ncard (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : lam.IsNormalSystem γ) (i : Fin n) (e : E) :
    edgeNumber lam (γ i) e = (range (γ i) ∩ lam.edgeSet e).ncard :=
  edgeNumber_eq h (hγ.comp_injective (Function.injective_of_subsingleton fun _ : Fin 1 => i))
    (.refl (hγ.contMDiff i).continuous (hγ.periodic i)) e

/-- The coordinates of a taut collection, in terms of the edge numbers. -/
theorem WeightedCurves.IsTaut.coord_eq (h : lam.IsSmooth (𝓡∂ 2) o) {L : WeightedCurves S}
    (hL : L.IsTaut lam) (e : E) :
    L.coord lam e = (∑ i, L.weight i * (edgeNumber lam (L.curve i) e : ℚ)) / 2 :=
  congrArg (· / 2) (Finset.sum_congr rfl fun i _ => by
    rw [edgeNumber_eq_ncard h (hL.isNormalSystem o)])

end EdgeNumber

namespace ALamination

open WeightedCurves

variable [BoundarylessManifold (𝓡∂ 2) S]

/-- **Every lamination has a taut collection of curves.** -/
theorem exists_isTaut {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    (L : WeightedCurves S) : ∃ L' : WeightedCurves S, L'.IsTaut lam ∧ mk L = mk L' := by
  have hn := L.isCurveSystem.not_nullHomotopic o L.isSmoothMulticurve
  obtain ⟨γ, hγ, hH⟩ := exists_isNormalSystem_loopHomotopic h L.isCurveSystem hn
  let L' : WeightedCurves S :=
    { size := L.size
      curve := γ
      weight := L.weight
      isCurveSystem := hγ.toIsCurveSystem
      not_boundsSmoothDisk := fun i hd => by
        obtain ⟨x, hx⟩ := hd.exists_loopHomotopic_const (hγ.contMDiff i).continuous
          (hγ.periodic i) fun t => mem_range_self t
        exact hn i x ((hH i).trans hx)
      weight_pos := fun i hi => L.weight_pos i fun hp => hi
        (((hH i).unorientedHomotopic.smoothIsotopic o (L.isCurveSystem_single i)
          (hγ.toIsCurveSystem.comp_injective
            (Function.injective_of_subsingleton fun _ : Fin 1 => i))
          (L.not_boundsSmoothDisk i)).isPeripheralLoop hp) }
  exact ⟨L', fun i => ⟨hγ.isEdgeTransverse i, hγ.hasNoReturn i⟩,
    Quot.sound (.homotopic (Equiv.refl _) (fun i => (hH i).unorientedHomotopic) fun _ => rfl)⟩

/-- **The coordinates belong to the lamination.** Two taut collections of curves of the same
lamination have the same coordinates. -/
theorem coord_eq_of_mk_eq {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    {L L' : WeightedCurves S} (hL : L.IsTaut lam) (hL' : L'.IsTaut lam) (he : mk L = mk L') :
    L.coord lam = L'.coord lam := by
  ext e
  rw [hL.coord_eq h, hL'.coord_eq h,
    sum_eq_of_mk_eq he fun γ γ' hγ => congrArg Nat.cast (edgeNumber_congr h hγ e)]

end ALamination

end FockGoncharov
