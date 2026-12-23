/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathCrossings

/-!
# The cusps of an arc and its crossing sequences

The triangles of a crossing sequence of an arc lift to a chain between the two cusps of the arc,
which are the corners opposite to the first and the last crossed side.
-/

open Set Surface Surface.TriangleDisc FareySet FareySet.IdealTriangulation MarkedSurface
open scoped Manifold

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {γ : Arc (𝓡∂ 2) M} {d : ℕ}
  {c : CrossingPath R.triangulation.side d}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}

/-- **The lift of a crossing sequence of an arc** runs between the cusps of the arc. -/
theorem exists_isLiftedPath_of_isCrossingSequence [Finite ι] (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T)
    (hd : 0 < d)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π) :
    ∃ cl, IsLiftedPath L π c cl ∧ (arcOrbit L γ).1 = Quotient.mk _
      s(cl 0 (c.exit ⟨0, hd⟩ + 2), cl d (c.entry ⟨d - 1, by omega⟩ + 2)) := by
  obtain ⟨Q, hQn, hQ, hret, hface, hside⟩ := h.exists_itinerary hγ
  obtain ⟨cl, hcl, hlink⟩ := Q.exists_liftedFaces hπ
  obtain ⟨iₛ, hiₛ⟩ := Q.start_mem
  obtain ⟨iₑ, hiₑ⟩ := Q.finish_mem
  have hstep : ∀ (i : ℕ) (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) =
      cl i (c.exit ⟨i, hi⟩ + 1) ∧ cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩) :=
    fun i hi => by
      obtain ⟨u, hu0, hu1, hf, hs⟩ := hside i hi
      exact hlink i (hQn ▸ hi) _ _ u hu0 hu1 hf hs
  refine ⟨cl, ⟨fun i hi k => ?_, fun i hi => (hstep i hi).1, fun i hi => (hstep i hi).2⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hcl i (by omega) k
    exact ⟨h1, h2.trans (by rw [hface i hi])⟩
  have hs2 : iₛ = c.exit ⟨0, hd⟩ + 2 := by
    obtain ⟨u, hu0, hu1, hf, -⟩ := hside 0 hd
    exact Itinerary.eq_add_two_of_not_returns (hret 0 (Nat.zero_le _)) ⟨hu0.le, hu1.le⟩
      (Or.inl ⟨hiₛ.symm, hf⟩)
  have he2 : iₑ = c.entry ⟨d - 1, by omega⟩ + 2 := by
    obtain ⟨u, hu0, hu1, -, hs⟩ := hside (d - 1) (by omega)
    refine Itinerary.eq_add_two_of_not_returns (hret d le_rfl)
      (t := 1 - u) ⟨by linarith, by linarith⟩ (Or.inr ⟨?_, ?_⟩)
    · rw [← hQn]
      exact hiₑ.symm
    · simpa only [Nat.sub_add_cancel hd] using hs
  obtain ⟨g, u, hg, hr, h0, h1, hinj, hu⟩ :=
    Q.exists_isLiftedArc M.finite_toSet hL hcl hlink hiₛ.symm hiₑ.symm
  obtain ⟨s, hsX, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve L hQ.1
  obtain ⟨m, hm⟩ :=
    HasCuspPair.exists_smul_eq_of_ambientIsotopic L hsX (exists_isotopy_refl _ _) hg hr h0 h1
      hinj hu
  obtain ⟨_, _, horb⟩ := arcOrbit_eq_mk L hQ hsX
  rw [horb, ← hs2, ← he2, ← hQn]
  show Quotient.mk (FareySet.pairSetoid C G) s =
    Quotient.mk (FareySet.pairSetoid C G) s(cl 0 iₛ, cl Q.n iₑ)
  exact (Quotient.sound (s := FareySet.pairSetoid C G) ⟨m, hm⟩).symm

end FurtherTheory
