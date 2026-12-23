/-
Codes of Heegaard diagrams: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModel

/-!
# Codes read off a Heegaard diagram

The proofs name the crossing points and the charts at the crossings by which a code is read off a
Heegaard diagram.  The official notion of a cell code asks that such points and charts exist.

## Main statement

* `Published2.Links.HeegaardDiagram.isCellCode_iff`: the two notions agree.
-/

namespace Published2.Links.HeegaardDiagram

/-- A code is a cell code of a diagram if and only if it is read off the diagram with some crossing
points and charts. -/
theorem isCellCode_iff {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y}
    {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)} :
    HeegaardFloer.IsCellCode S a b w edge circ P ↔
      ∃ (pt : Fin m → Y) (c : Fin m → OpenPartialHomeomorph S ℂ),
        FloerAnalysis.BDC.IsReadOff S a b w edge circ P pt c :=
  ⟨FloerAnalysis.BDC.exists_isReadOff, fun ⟨_, _, h⟩ => h.isCellCode⟩

end Published2.Links.HeegaardDiagram
