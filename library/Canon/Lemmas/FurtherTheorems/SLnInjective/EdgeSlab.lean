/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgePush
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPicture

/-!
# A part of a tangle over a face pushed through an edge

A web has a framed tangle plugged into the box over a face.  If at some height this tangle consists,
near the port of an interior side, of fewer vertical strands than go through the port, then the part
below this height is pushed through the edge.

## Main results

* `FurtherTheorems.SLnInjective.IsPlugged.exists_isotopic_sidePoints_lt`: the web with fewer points on
  the edges.
-/

open scoped Manifold ContDiff
open Set Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {n a c : ℕ} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
  {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3}

/-- **A part of a tangle over a face pushed through an edge.**  The web `W` is in standard position
at the interior edges, and the framed tangle `T` is plugged into the box over the face `f`.  At the
heights from `h` to `h + 1` the part of `T` near the port of the side `k` consists of vertical
strands over the places `L`.  If these are fewer than the strands through the port, then `W` is
isotopic to a web with fewer points on the edges. -/
theorem IsPlugged.exists_isotopic_sidePoints_lt [T2Space S] [Fintype F]
    (hk : IsFaceCharts o lam κ) (hb : ¬ lam.IsBoundaryEdge (lam.side f k))
    (hε : ∀ g l, ε g l ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16)
    (hW : HasInteriorPorts lam κ ε w δ W)
    (hbot : ∀ p : Space, p 0 ∈ Ioo 0 δ → thickChart (κ f) (ε f) p ∈ W.carrier →
      ∃ l, |p 1 - portPlace l| < 3 / 8)
    (hside : ∀ p : Space, p 0 ∈ Ioo 0 (1 / 8 : ℝ) → thickChart (κ f) (ε f) p ∈ W.carrier →
      |p 1 - portPlace k| ∉ Icc (11 / 8 : ℝ) (3 / 2))
    {T : FramedTangleB a c} (hT : IsPlugged (boxChart (κ f) (ε f)) T W)
    (hr : ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W.carrier → q ∈ tangleBox T.width T.height)
    {h : ℝ} (hh : 0 < h) (hTs : ∀ p ∈ T.carrier, p.2.2 < h + 1 →
      |3 - p.1 - portPlace k| ∉ Icc (11 / 8 : ℝ) (3 / 2))
    {L : List (ℝ × Bool)} (hL : L.Pairwise fun a b => a.1 < b.1)
    (hLk : ∀ a ∈ L, |3 - a.1 - portPlace k| < 3 / 2)
    (hTL : ∀ z : TangentPair (𝓡 3) Space, z.1 0 ∈ Ioo h (h + 1) →
      |3 + z.1 1 - portPlace k| < 3 / 2 → (z ∈ tanglePicture T ↔
        ∃ a ∈ L, z ∈ upRay !₂[z.1 0, -a.1, 0] (dirSign (!a.2) • !₂[1, 0, 0])))
    (hN : L.length < (w f k).length) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ W'.IsTransverse lam.interiorEdgeSet ∧
      (∀ i, W'.states i = W.states i) ∧ sidePoints lam W' < sidePoints lam W := by
  have hinj := hk.injective_boxChart f (ε f)
  have e : ∀ p : Space, 1 / 8 ≤ p 0 →
      thickChart (κ f) (ε f) p = boxChart (κ f) (ε f) (boxCoord (3 - p 1, -p 2, p 0 - 1 / 8)) := by
    intro p hp
    rw [boxCoord_apply, boxChart_of_nonneg _ _ (sub_nonneg.2 hp)]
    congr 1
    ext i
    fin_cases i <;> simp
  have eU : ∀ (t x : ℝ) (d : Space), shiftPair !₂[1 / 8, 3, 0] '' upRay !₂[t, -x, 0] d =
      upRay !₂[t + 1 / 8, 3 - x, 0] d := fun t x d => by
    rw [shiftPair_image_upRay]
    congr 1
    ext i
    fin_cases i <;> simp
    ring
  refine SLnInjective.exists_isotopic_sidePoints_lt hk hb hε hδ (hδ'.trans_lt (by norm_num)) hW hbot
    (c := h + 1 / 8 + 1 / 2) (by linarith) (fun p hp hpW => ?_)
    (a := fun j : Fin L.length => 3 - (L.get j).1)
    (fun i j hij => TangleB.get_injective_of_pairwise_fst_lt hL (sub_right_injective hij))
    (fun j => hLk _ (L.get_mem j)) (b := fun j => !(L.get j).2) ?_ hN
  · rcases lt_or_ge (p 0) (1 / 8) with h0 | h0
    · exact hside p ⟨hp.1, h0⟩ hpW
    rw [e p h0, hT.mem_carrier_iff_of_nonneg hinj hr (sub_nonneg.2 h0)] at hpW
    have h1 := hTs _ hpW (show p 0 - 1 / 8 < h + 1 by linarith [hp.2])
    rwa [sub_sub_cancel] at h1
  · have h1 := (hk.hasPicture_boxChart_iff.1 (hT.hasPicture (fun q hq => nonneg_of_mem_tangleBox hq)
      hr)).mono (B' := {p : Space | |p 0 - (h + 1 / 8 + 1 / 2)| < δ ∧
        |p 1 - portPlace k| < 3 / 2}) ?_ ?_
    · have hz : ∀ z : TangentPair (𝓡 3) Space, shiftPair !₂[1 / 8, 3, 0] z ∈
          pairsOver {p : Space | |p 0 - (h + 1 / 8 + 1 / 2)| < δ ∧
            |p 1 - portPlace k| < 3 / 2} →
          z.1 0 ∈ Ioo h (h + 1) ∧ |3 + z.1 1 - portPlace k| < 3 / 2 := by
        rintro z ⟨hz0, hz1⟩
        have h2 : |z.1 0 + 1 / 8 - (h + 1 / 8 + 1 / 2)| < δ := hz0
        have h3 : |z.1 1 + 3 - portPlace k| < 3 / 2 := hz1
        rw [abs_lt] at h2
        exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, add_comm (z.1 1) 3 ▸ h3⟩
      refine ⟨h1.1.trans (congrArg _ ?_), h1.2⟩
      ext x
      refine and_congr_left fun hx => ?_
      constructor
      · rintro ⟨z, hzT, rfl⟩
        obtain ⟨a, ha, hza⟩ := (hTL z (hz z hx).1 (hz z hx).2).1 hzT
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
        refine mem_iUnion.2 ⟨j, ?_⟩
        rw [oriented_upLine]
        exact mem_iUnion.2 ⟨_, eU _ _ _ ▸ mem_image_of_mem _ hza⟩
      · intro hxL
        obtain ⟨j, hj⟩ := mem_iUnion.1 hxL
        rw [oriented_upLine] at hj
        obtain ⟨t, ht⟩ := mem_iUnion.1 hj
        rw [← sub_add_cancel t (1 / 8), ← eU] at ht
        obtain ⟨z, hzt, rfl⟩ := ht
        refine ⟨z, (hTL z (hz z hx).1 (hz z hx).2).2 ⟨_, L.get_mem j, ?_⟩, rfl⟩
        rwa [show z.1 0 = t - 1 / 8 by rw [fst_of_mem_upRay hzt]; rfl]
    · exact fun p hp q hq => hk.injOn_thickChart f (ε f) (show 0 < p 0 from by
        have : 1 / 8 ≤ p 0 := hp
        linarith) (show 0 < q 0 from by
        have : 1 / 8 ≤ q 0 := hq
        linarith)
    · rintro p ⟨hp, -⟩
      rw [abs_lt] at hp
      show 1 / 8 ≤ p 0
      linarith [hp.1]

end FurtherTheorems.SLnInjective
