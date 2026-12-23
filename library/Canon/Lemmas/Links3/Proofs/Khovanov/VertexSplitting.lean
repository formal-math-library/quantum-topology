import Canon.Lemmas.Khovanov.ArcAlgebra.VertexSplitting
import Canon.Published3.Khovanov.ChainDecomposition

/-!
# The splitting of the complex of a tangle diagram over the resolutions

`KhovanovArc.vertexSplitting` names the summands of the chain objects by all sets of crossings,
with inclusions and projections that vanish outside the degree of the summand.  They are those of
`Published3.chainDecomposition`.
-/

open CategoryTheory Limits TangleB KhovanovArc

namespace Published3.Links.VertexSplitting

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)

/-- The summands of the chain object in degree `i`. -/
noncomputable abbrev summand (i : ℤ)
    (L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o}) :=
  (resolutionBimodule D (resolutionAt D L.1)).shift
    (2 * (D.xCount o : ℤ) - D.yCount o - L.1.card)

/-- **The splitting over the resolutions.**  In its degree, the inclusion and the projection of a
summand are those of the direct sum. -/
theorem inj_proj_eq (L : Finset D.Crossing) (i : ℤ) (h : (L.card : ℤ) = i + D.xCount o) :
    (vertexSplitting D o).inj L i =
        biproduct.ι (summand D o i) ⟨L, h⟩ ≫ (chainDecomposition D o i).inv ∧
      (vertexSplitting D o).proj L i =
        (chainDecomposition D o i).hom ≫ biproduct.π (summand D o i) ⟨L, h⟩ :=
  ⟨(dif_pos h).trans (Category.comp_id _).symm, (dif_pos h).trans (Category.id_comp _).symm⟩

end Published3.Links.VertexSplitting
