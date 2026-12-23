/-
Reversing the orientations of edges in the chart of an ideal triangulation.
-/
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.FlagSymmetry

/-!
# Reversing edges

A change of the orientations of the edges only relabels the edge coordinates of a framed local
system by `a ↦ m - a` on the reversed edges.

## Main statements

* `FockGoncharov.HasCoordinates.reorient`: the relabelled coordinates for other orientations.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {P : Finset M} {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K m P}

/-- The index `a ↦ m - a` of an edge read from its other end. -/
def reversedIndex (a : Finset.Ioo 0 m) : Finset.Ioo 0 m :=
  ⟨m - a, by have := Finset.mem_Ioo.1 a.2; exact Finset.mem_Ioo.2 (by omega)⟩

open Classical in
/-- Coordinates with the indices reversed on the edges where the orientations differ. -/
def reorientCoordinates (σ σ' : E → F × Fin 3) (x : ChartIndex F E m → K) :
    ChartIndex F E m → K :=
  Sum.elim (fun p => x (.inl p))
    fun p => x (.inr (p.1, if σ' p.1 = σ p.1 then p.2 else reversedIndex p.2))

/-- **Reversing edges only relabels the coordinates**: for any other choice of the orientations
the local system has the coordinates relabelled by `a ↦ m - a` on the reversed edges. -/
theorem HasCoordinates.reorient {σ σ' : E → F × Fin 3} {x : ChartIndex F E m → K}
    (h : HasCoordinates T σ L x) (hσ' : ∀ e, T.side (σ' e).1 (σ' e).2 = e) :
    HasCoordinates T σ' L (reorientCoordinates σ σ' x) := by
  refine ⟨h.1, fun e => ⟨hσ' e, ?_⟩⟩
  obtain ⟨hσ, g, l, hgl, hne, G, h0, h1, h2, h3, hx⟩ := h.2 e
  by_cases he : σ' e = σ e
  · rw [he]
    exact ⟨g, l, hgl, hne, G, h0, h1, h2, h3, fun a => by
      simp [reorientCoordinates, he, hx]⟩
  · have hg : σ' e = (g, l) := by
      rcases T.side_le_two (σ e) (g, l) (σ' e) (hσ.trans hgl.symm) (hgl.trans (hσ' e).symm)
        with h | h | h
      exacts [absurd h.symm hne, h.symm, absurd h.symm he]
    rw [hg]
    obtain ⟨Gg, hGg, -⟩ := h.1 g
    have hl := (hGg l).move (triangleMid l)
    have hl1 := (hGg (l + 1)).move (triangleMid l)
    have hm : T.IsMate ((σ e).1, (σ e).2) (g, l) := ⟨fun h => hne h.symm, hσ.trans hgl.symm⟩
    have e0 := h0.eq_of_isMate hm hl1
    have e2 := hl.eq_of_isMate hm.symm h2
    refine ⟨(σ e).1, (σ e).2, hσ, fun h => hne h.symm, ![G 2, G 3, G 0, G 1], e2 ▸ hl, h3,
      e0.symm ▸ hl1, h1, fun a => ?_⟩
    have ha := Finset.mem_Ioo.1 a.2
    rw [reorientCoordinates, Sum.elim_inr, if_neg he, hx]
    have hs := edgeCoordinate_shift G (a := m - a) (by omega) (by omega)
    rw [show m - (m - (a : ℕ)) = a by omega] at hs
    exact hs.symm

end FockGoncharov
