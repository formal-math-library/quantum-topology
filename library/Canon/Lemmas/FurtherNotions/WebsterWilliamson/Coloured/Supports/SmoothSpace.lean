import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmoothSpace

/-!
# The space of a web is smooth

## Main results

* `WebsterWilliamson.Web.hasSmoothSpace`
-/

open AlgebraicGeometry CategoryTheory

namespace WebsterWilliamson

variable {N : ℕ} {k : Type} [Field k]

open blockSubgroup in
instance {ι : Type} [Fintype ι] (b : ι → Fin N → Fin N) : Algebra.Smooth k (CoordinateRing b k) :=
  have : Algebra.Smooth k (MvPolynomial (Place b) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (MvPolynomial (Place b) k) (CoordinateRing b k) :=
    .of_isLocalization_Away (determinant b k)
  .comp k (MvPolynomial (Place b) k) _

instance Web.hasSmoothSpace (W : Web N) [Fintype W.Vertex] : Fact (W.stack k).HasSmoothSpace :=
  ⟨_, smooth_algSpec (.of k (blockSubgroup.CoordinateRing W.vertex k)), ⟨isoAlgSpec
    (corepresentableByOfExistsUnique (W.universalPoint k) fun B y ↦
      let ⟨f, hf, hf'⟩ := W.existsUnique_mapPoint (B := B) y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)⟩⟩

end WebsterWilliamson
