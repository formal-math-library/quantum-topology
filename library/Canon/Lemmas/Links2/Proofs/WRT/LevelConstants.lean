import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Export.TQFT.LevelConstants

/-!
# The constants of the theory of level `p`

The constants `η` and `κ` of the quantum invariants at a root of unity of order `2p` are written
twice: `Canon.LinkDiagram.so3Eta` and `Canon.LinkDiagram.bhmvKappa` take the bracket of the diagram
of the unknot with one positive curl, coloured by the Kirby colour; `Export.levelEta` and
`Export.levelKappa` evaluate the twisted Kirby colour in the solid torus. They are equal at every
level and every unit `A`.
-/

namespace Published2.Links.WRT

/-- **The constant `η`.** The two constants `(A² - A⁻²) / √(-p)` are equal for every `p` and `A`. -/
theorem levelEta_eq_so3Eta (p : ℕ) (A : ℂˣ) :
    Export.levelEta p A = Canon.LinkDiagram.so3Eta p A :=
  _root_.WRT.eta_eq_so3Eta p A

/-- **The constant `κ`.** The two constants `κ = η ⟨ω⟩`, where `⟨ω⟩` is the bracket of the unknot
with framing one coloured by the Kirby colour of level `p`, are equal for every `p` and `A`. -/
theorem levelKappa_eq_bhmvKappa (p : ℕ) (A : ℂˣ) :
    Export.levelKappa p A = Canon.LinkDiagram.bhmvKappa p A :=
  _root_.WRT.kappa_eq_bhmvKappa p A

end Published2.Links.WRT
