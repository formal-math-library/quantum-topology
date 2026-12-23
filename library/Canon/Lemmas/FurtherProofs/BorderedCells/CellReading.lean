/-
The tautological map of a curve over a cell.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Translation
import Canon.Lemmas.FurtherProofs.BorderedCells.CellMap

/-!
# The tautological map over a cell

The tautological map of a curve whose domain is a cell is determined by the map of the cell, for
every structure.

## Main results

* `FurtherProofs.BorderedCells.isReadBy`: the map of the cell reads it.
* `FurtherProofs.BorderedCells.eq_of_isReadBy`: it is determined.
-/

open Set Filter Metric HeegaardFloer BorderedFloer SymmetricProductSpace FloerTheory.BorderedNice
open scoped Topology Manifold

noncomputable section

namespace FurtherProofs.BorderedCells

/-- Two maps read by the same function are equal when one of them has distinct points over a dense
set. -/
theorem eq_of_isReadBy {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ} {com : Set S}
    {Φ : ℂ → S} {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {f : ℂ → ℂ}
    (hw : IsReadBy com Φ w f) (hw' : IsReadBy com Φ w' f)
    (hd : Dense {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1 ∧ (points (w z)).Nodup}) :
    w = w' := by
  refine ContinuousMap.ext fun z => ?_
  refine hd.induction (P := fun z => w z = w' z) (fun z ⟨hz, hnd⟩ => ?_)
    (isClosed_eq w.continuous w'.continuous) z
  have hsub : points (w z) ⊆ points (w' z) := fun a ha => (hw' z hz a).2 ((hw z hz a).1 ha)
  exact SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset hnd).2 hsub) ((card_points _).trans (card_points _).symm).le)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- **The map of the cell reads the tautological map.** -/
theorem isReadBy {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {f : H.Surface → ℂ}
    (hf : IsCellMap C J f) (hfu : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H Pm Pp u v w) :
    IsReadBy (x.1 ∩ y.1) Φ w fun z => f (Φ z) := by
  intro z hz a
  have hWm : ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ C.param '' ball 0 1 := hΦ.bijOn_ball.mapsTo
  obtain ⟨w', hw', hpts, -⟩ := (Strips.isSimpleCurve_of_isCurve h).exists_isTautological
  have hz' : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
  set c := stripInv (z : ℂ)
  have hc : c.re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩
  have hval : w z = FloerAnalysis.stripForm w' (c.re, c.im) := by
    rw [hw'.unique hw, FloerAnalysis.stripForm, show ((c.re : ℂ) + c.im * Complex.I) = c from
      Complex.re_add_im c, stripMap_stripInv hz', FloerAnalysis.StripDisc.diskExtension_apply z.2]
  rw [hval, hpts (c.re, c.im) (Ioo_subset_Icc_self hc) a]
  simp only [Complex.re_add_im]
  constructor
  · rintro ⟨q, hq, hvq, rfl⟩
    by_cases hmem : u q ∈ C.param '' closedBall 0 1
    · have hb : q ∉ (𝓡∂ 2).boundary X := fun hb => by
        rcases C.boundary_mem_edges h hn hJ hmem hq hb with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          rw [hvq] at h1 <;> linarith [hc.1, hc.2]
      have hW := (C.mem_disc_iff h hn hJ).2 ⟨hmem, hb⟩
      obtain ⟨ζ, hζ, hζq⟩ := hΦ.bijOn_ball.surjOn hW
      refine .inr ⟨ζ, hζ, ?_, hζq⟩
      rw [hζq, hfu q hW, hvq]
      exact stripMap_stripInv hz'
    · obtain ⟨b, hb, hcomp, -⟩ := C.trivial_of_notMem h hn hJ hmem
      exact .inl (by rw [hcomp mem_connectedComponent]; exact hb)
  · rintro (hcom | ⟨ζ, hζ, hst, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ : a ∈ u '' Pm := h.asymptotic.1.2 ▸ hcom.1
      obtain ⟨b, -, hcomp, hbij⟩ := C.trivial_of_notMem h hn hJ (C.common _ hcom)
      obtain ⟨r, hr, hvr⟩ := hbij.surjOn (show c ∈ StripCover.closedStrip from
        Ioo_subset_Icc_self hc)
      exact ⟨r, hr.2, hvr, by rw [hcomp hr.1, hcomp mem_connectedComponent]⟩
    · obtain ⟨q, hq, hqu⟩ := (C.bijOn_interior h hn hJ).surjOn (hWm ζ hζ)
      obtain ⟨hqD, hqb⟩ := (C.mem_disc_iff h hn hJ).1 hq
      refine ⟨q, fun hP => hqb (h.punctures.2.1 (.inl hP)), ?_, hqu⟩
      rw [← hfu q hq, hqu]
      have e : stripInv (stripMap (f (Φ ζ))) = c := by rw [hst]
      rw [← e, FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (hf.re_mem _ (hWm ζ hζ)))]

end FurtherProofs.BorderedCells
