import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.Links2.Proofs.ArcDiagram.Regions

/-!
# Oriented planar arc diagrams

In the proofs an oriented planar arc diagram is a code whose arcs run as strings of in and out
symbols say, with a tree of regions that knows the left side of each closed arc. Officially it is
the class of a wiring diagram with its regions and the regions on the left of its closed arcs.

## Main definitions and results

* `orientedPlanarArcDiagram`, `orientedPlanarArcDiagram_bijective`: the two notions agree.
-/

namespace Published2.Links.ArcDiagram

open BarNatan Canon Canon.ArcCode Function Sum

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The arcs of a code run as the strings of in and out symbols say exactly when its wiring diagram
is oriented by these strings. -/
theorem isOrientedBy_wiring_iff {D : Canon.ArcCode (fun i => (ss i).length) s.length} :
    (wiring D).IsOrientedBy ss s ↔ D.IsDirected (fun i => (ss i).get) s.get := by
  have h : ∀ x, ArcDiagram.isStart ss s (pointEquiv _ _ x) =
      Sum.elim (fun y => !(ss y.1).get y.2) s.get x := by
    rintro (x | x) <;> rfl
  refine ((pointEquiv _ _).forall_congr fun x => ?_).symm
  rw [← pointEquiv_arc, h, h]

/-- The official record of a directed code with a tree of regions. -/
def orientedRecord (D : Canon.ArcCode (fun i => (ss i).length) s.length)
    (hD : D.IsDirected (fun i => (ss i).get) s.get) (t : D.Regions) :
    OrientedPlanarArcCode (Fin d) ss s :=
  .mk (record D t) (fun i => t.circleRegion i true) (fun _ => Sym2.mem_mk_right _ _)
    (isOrientedBy_wiring_iff.2 hD)

/-- Two trees of regions of a directed code differ by renumbering exactly when their records do. -/
theorem iso_orientedRecord_iff {D : Canon.ArcCode (fun i => (ss i).length) s.length}
    {hD : D.IsDirected (fun i => (ss i).get) s.get} {t t' : D.Regions} :
    (orientedRecord D hD t).Iso (orientedRecord D hD t') ↔
      ∃ ρ σ, t.IsRelabelling t' ρ σ fun _ => false := by
  constructor
  · rintro ⟨σ, ρ, h, hl⟩
    obtain ⟨flip, h1, h2, h3⟩ := (isRenaming_record_iff σ ρ).1 h
    refine ⟨ρ, σ, h1, h2, fun i b => ?_⟩
    have ht : t'.circleRegion (σ i) true = ρ (t.circleRegion i true) := hl i
    have h4 := h3 i
    rcases hf : flip i
    · rw [h4, hf]
    · rw [hf] at h4
      rcases b
      · exact (h4 false).trans (ht.symm.trans (h4 true))
      · exact ht
  · rintro ⟨ρ, σ, h⟩
    exact ⟨σ, ρ, (isRenaming_record_iff σ ρ).2 ⟨_, h⟩, fun i => h.2.2 i true⟩

/-- **Oriented planar arc diagrams agree**: the official oriented planar arc diagram of an oriented
planar arc diagram. -/
def orientedPlanarArcDiagram
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    BarNatan.OrientedPlanarArcDiagram (Fin d) ss s :=
  Quotient.lift (fun t => OrientedPlanarArcDiagram.mk (orientedRecord D.1.1 D.1.2 t))
    (fun _ _ h => OrientedPlanarArcDiagram.mk_eq_mk_iff.2 (iso_orientedRecord_iff.2 h)) D.2

/-- The official diagram has the wiring diagram of the code. -/
theorem toArcDiagram_orientedPlanarArcDiagram
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    (orientedPlanarArcDiagram D).toArcDiagram = wiring D.toArcCode := by
  obtain ⟨D, q⟩ := D
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  rfl

/-- **Oriented planar arc diagrams agree**: every official oriented planar arc diagram comes from
exactly one oriented planar arc diagram of the proofs. -/
theorem orientedPlanarArcDiagram_bijective :
    Bijective (orientedPlanarArcDiagram (ss := ss) (s := s)) := by
  constructor
  · rintro ⟨⟨D, hD⟩, q⟩ ⟨⟨D', hD'⟩, q'⟩ h
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t', rfl⟩ := Quotient.exists_rep q'
    have h := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
    obtain rfl := wiring_injective h.toPlanarArcCode_iso.toArcDiagram_eq
    exact congrArg (Sigma.mk _) (Quotient.sound (iso_orientedRecord_iff.1 h))
  · intro P
    obtain ⟨P, rfl⟩ := P.exists_mk
    obtain ⟨D, t, σ, ρ, h, hl⟩ := exists_isRenaming_record P.toPlanarArcCode P.left_mem
    have hw : wiring D = P.toPlanarArcCode.toArcDiagram :=
      PlanarArcCode.Iso.toArcDiagram_eq (D := record D t) ⟨σ, ρ, h⟩
    exact ⟨.ofRegions D (isOrientedBy_wiring_iff.1 (hw ▸ P.oriented)) t,
      OrientedPlanarArcDiagram.mk_eq_mk_iff.2 ⟨σ, ρ, h, hl⟩⟩

end Published2.Links.ArcDiagram
