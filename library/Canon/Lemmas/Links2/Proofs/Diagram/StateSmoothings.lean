import Canon.Diagram.Resolution
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovLoops

/-!
# The smoothings of a Kauffman state

The proofs on coloured Khovanov homology choose a smoothing of a disc for each crossing of a
diagram, as a Kauffman state says. All crossings together give the resolution of the diagram in the
official sense.
-/

namespace Published2.Links.Diagram

open _root_.Diagram BarNatan

/-- **The smoothings of a state make up the resolution of the diagram**, for all link diagrams and
all states `s`: the resolution of the set of the crossings with `s c = true` joins two darts exactly
when the smoothing `BarNatan.ArcDiagram.stateSmoothings` of their crossing joins them. -/
theorem resolution_eq_stateSmoothings (Q : PD) (s : Q.State) (c : Q.Crossing) (p : Fin 4) :
    Q.resolution (Finset.univ.filter fun c => s c = true) (c, p) =
      (c, (ArcDiagram.stateSmoothings Q s c).pair p) := by
  have h : (fun c => decide (c ∈ Finset.univ.filter fun c => s c = true)) = s :=
    funext fun c => by simp
  exact (congrArg (fun t => Q.smoothPerm t (c, p)) h).trans
    (ArcDiagram.stateSmoothings_pair Q s c p).symm

end Published2.Links.Diagram
