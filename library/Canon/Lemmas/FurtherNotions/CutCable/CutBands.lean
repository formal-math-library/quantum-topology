/-
The cut cable with one box on each component.
-/
import Canon.Lemmas.FurtherNotions.CutCable.Arcs

/-!
# One box on each component

With one box on each component, at its cut point, the cut cable is the cable with the bands at the
cut points cut by the boxes.

## Main results

* `Diagram.PD.cutBand`: the band cut by a box.
* `FurtherNotions.CutCable.cutCable_eq`: the cut cable is the cable with these bands cut.
* `Diagram.PD.isDrawable_cutCable`: it can be drawn in the plane.
-/

open BarNatan

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i)

/-- The position `p` on the side of a cut point, as a dart of the cable. -/
def cutDart (d : P.Dart) (p : ℕ) (hp : p < P.strandMult (colourMult e n) d) :
    (P.cable (colourMult e n)).Dart :=
  P.cableDart _ (P.cableEntry (colourMult e n) d p)
    (P.cableEntry_valid _ d p (inCable_colourMult e n hn d.1) hp)

/-- The band cut by the box `j`: the given end of its `p`-th strand is the dart of the cable at the
position `p` of the side of the cut point; there is none for a component without crossings. -/
def cutBand (cut : P.CutPoints o) (j : Fin k) :
    Option (Fin (n j) →
      ArcEnd (Fin (P.cable (colourMult e n)).numCrossings) (fun _ => 4) 0) :=
  match h : (e.symm j : Quotient P.componentSetoid ⊕ Fin P.loops) with
  | Sum.inl q => some fun p => dartEnd (cutDart e n hn (cut.dart q) p (by
      have h' : P.componentOf (cut.dart q) = e.symm j := by
        rw [componentOf, cut.mk_dart]
        exact h.symm
      rw [strandMult, h']
      simp only [colourMult, Equiv.apply_symm_apply]
      exact p.isLt))
  | Sum.inr _ => none

variable {e n hn}

/-- The points at which bands are cut are darts at the sides of cut points. -/
theorem exists_of_cutPoint_cutBand {cut : P.CutPoints o} {z : Σ j, Fin (n j)}
    {x : ArcEnd (Fin (P.cable (colourMult e n)).numCrossings) (fun _ => 4) 0}
    (h : ArcDiagram.cutPoint (cutBand e n hn cut) z = some x) :
    ∃ q, e.symm z.1 = Sum.inl q ∧
      ∃ hp : (z.2 : ℕ) < P.strandMult (colourMult e n) (cut.dart q),
        x = dartEnd (cutDart e n hn (cut.dart q) z.2 hp) := by
  obtain ⟨j, p⟩ := z
  obtain ⟨f, hf, rfl⟩ := ArcDiagram.cutPoint_eq_some_iff.1 h
  unfold cutBand at hf
  split at hf
  · next q hq =>
    obtain rfl := Option.some_inj.1 hf
    exact ⟨q, hq, _, rfl⟩
  · exact absurd hf (by simp)

end PD

end Diagram

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- A marked point that is alone on a band comes next after its crossings. -/
theorem next_eq {m : P.Component → ℕ} {r : ℕ} {b : Fin r → Band o m}
    {d : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}} {j : Fin r}
    (h : ∀ i, b i = Sum.inl d ↔ i = j) : next b (Sum.inl d) = Sum.inr j := by
  have hs : stops b (Sum.inl d) = [Sum.inl d, Sum.inr j] := by
    simp only [stops, Sum.elim_inl, h, List.filter_eq, List.cons_append, List.nil_append]
    rw [List.count_eq_one_of_mem (List.nodup_finRange r) (List.mem_finRange j)]
    rfl
  have h1 : next b (Sum.inl d) = (stops b (Sum.inl d)).formPerm (Sum.inl d) := rfl
  rw [h1, hs, List.formPerm_pair]
  exact Equiv.swap_apply_left _ _

/-- The cut points lie on different bands. -/
theorem cutMarks_injective : Function.Injective (cutMarks e n hn cut).1 := fun _ _ h =>
  e.symm.injective ((bandComponent_cutPlace hn cut _).symm.trans
    ((congrArg bandComponent h).trans (bandComponent_cutPlace hn cut _)))

/-- The bands of the cable are cut at the cut points. -/
theorem firstCut_cutMarks : firstCut (cutMarks e n hn cut) = cutBand e n hn cut := by
  funext j
  unfold cutBand
  split
  · next q hq =>
    have hj : (cutMarks e n hn cut).1 j = Sum.inl ⟨cut.dart q, cut.out_dart q,
      inCable_colourMult e n hn _⟩ := congrArg (cutPlace hn cut) hq
    obtain ⟨f, hf, hfp⟩ := firstCut_eq_some (cutMarks e n hn cut) (next_eq fun i =>
      ⟨fun hi => cutMarks_injective e n hn cut (hi.trans hj.symm), fun hi => hi ▸ hj⟩)
    rw [hf]
    refine congrArg some (funext fun p => ?_)
    obtain ⟨_, h⟩ := hfp p
    exact h
  · next i hi =>
    have hj : (cutMarks e n hn cut).1 j = _ := congrArg (cutPlace hn cut) hi
    rcases h : (next (cutMarks e n hn cut).1).symm (Sum.inr j) with d | i'
    · rw [band_of_next _ ((Equiv.symm_apply_eq _).1 h).symm] at hj
      exact absurd hj Sum.inl_ne_inr
    · exact firstCut_eq_none _ ((Equiv.symm_apply_eq _).1 h).symm

end FurtherNotions.CutCable

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The cut bands consist of parallel arcs of the cable. -/
theorem isParallel_cutBand :
    (ArcDiagram.ofPD (P.cable (colourMult e n))).IsParallel (cutBand e n hn cut) :=
  FurtherNotions.CutCable.firstCut_cutMarks e n hn cut ▸ FurtherNotions.CutCable.isParallel_firstCut _

/-- The cut cable with one box on each component can be drawn in the plane. -/
theorem isDrawable_cutCable : (cutCable e n hn cut).IsDrawable :=
  FurtherNotions.CutCable.isDrawable _

end PD

end Diagram

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- **One box on each component**: the cut cable is the cable with its bands cut at the cut
points. -/
theorem cutCable_eq : cutCable e n hn cut =
    ArcDiagram.cutBands _ (cutBand e n hn cut) (isParallel_cutBand e n hn cut).isCut := by
  refine (eq_cutBands _ (cutMarks_injective e n hn cut)).trans ?_
  congr 1
  exact firstCut_cutMarks e n hn cut

/-- The arcs are those of the cable with its bands cut. -/
theorem cutCable_pair : (cutCable e n hn cut).pair =
    ArcDiagram.cutPair (isParallel_cutBand e n hn cut).isCut := by
  rw [cutCable_eq]
  rfl

end FurtherNotions.CutCable
