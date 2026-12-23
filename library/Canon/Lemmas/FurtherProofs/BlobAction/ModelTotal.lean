/-
The homotopy colimit of a functor on regions is equivalent to a strict module over the chains of the
simplicial group that moves the regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.RegionModel
import Canon.Lemmas.FurtherProofs.BlobAction.VertexValues

/-!
# The total complex of the strict model

## Main results

* `FurtherProofs.BlobAction.RegionAction.exists_homotopyEquiv_total`: the homotopy colimit of a
  functor on regions is equivalent to the total complex of the strict model if the families of
  homeomorphisms do not matter up to homotopy.
* `FurtherProofs.BlobAction.RegionAction.homotopy_restTotal_vertex`: a vertex acts in the same way
  on both, up to homotopy.
-/

open CategoryTheory Opposite Simplicial
open FieldTheoryResults.BlobAction StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open _root_.BlobAction (restrictLeft)

universe v w

noncomputable section

namespace FurtherProofs.BlobAction

/-- A vertex acts on the vertices of a simplicial complex with a strict action as before. -/
theorem StrictAction.pointIncl_restrictLeft {R : Type (max v w)} [CommRing R]
    {E : SimplicialObject MonCat.{v}}
    {M : SimplicialObject (ChainComplex (ModuleCat.{max v w} R) ℕ)} (α : StrictAction E M)
    (f : E _⦋0⦌) :
    pointIncl M ≫ restrictLeft α.total (simplexChain R (K := simplices.{v, w}.obj E) ⟨f⟩) =
      α.act _ f ≫ pointIncl M := by
  ext n y
  exact α.pairing_total_vertex f y

namespace RegionAction

variable {k : Type (max v w)} [CommRing k] {K : Type v} [Preorder K]
  {L : Coefficients.{max v w, v, w} k K} {U : Set K} {t : K} {G : SimplicialObject GrpCat.{v}}
  {move : G _⦋0⦌ →* (K ≃o K)} (R : RegionAction move L) (hU : ∀ g, ∀ a ∈ U, move g a ∈ U)
  (ht : ∀ a, a ≤ t) (hs : ∀ n, R.supp n t = ⊤)

variable (U) in
/-- The strict model of the functor. -/
abbrev strictModel : SimplicialObject (ChainComplex (ModuleCat.{max v w} k) ℕ) :=
  R.carriers.model U (R.carries_top ht hs)

variable (U) in
/-- The strict action of the simplicial group on the strict model. -/
abbrev strictAction : StrictAction.{v, w} (G ⋙ forget₂ GrpCat MonCat) (R.strictModel U ht hs) :=
  R.carriers.modelAction U (R.carries_top ht hs)

variable (U) in
/-- The map of the homotopy colimit to the total complex of the strict model. -/
def restTotal : L.hocolim U t ⟶ total (R.strictModel U ht hs) :=
  R.restMap U t (op ⦋0⦌) ≫ pointIncl (R.strictModel U ht hs)

include hU in
theorem exists_homotopyEquiv_total (h : ∀ q : ℕ, Nonempty (Homotopy
      ((R.strictModel U ht hs).map (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op) (𝟙 _))) :
    ∃ e : HomotopyEquiv (L.hocolim U t) (total (R.strictModel U ht hs)),
      e.hom = R.restTotal U ht hs := by
  obtain ⟨e, he⟩ := R.exists_homotopyEquiv_rest hU ht
  obtain ⟨e', he'⟩ := BlobAction.exists_homotopyEquiv_total (M := R.strictModel U ht hs)
    fun q => ⟨vertexMap _ q 0, ⟨(Homotopy.ofEq (by
      rw [vertexMap, constMap, ← Functor.map_comp, ← op_comp]
      rfl)).trans (h q).some⟩⟩
  exact ⟨e.trans e', congrArg₂ (fun (a : _ ⟶ R.strictModel U ht hs _⦋0⦌) b => a ≫ b) he he'⟩

theorem homotopy_restTotal_vertex (g : G _⦋0⦌) :
    Nonempty (Homotopy (R.hocolim hU ht g ≫ R.restTotal U ht hs) (R.restTotal U ht hs ≫
      restrictLeft (R.strictAction U ht hs).total
        (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩))) := by
  obtain ⟨h⟩ := R.homotopy_restMap_mul hU ht hs g
  have e := (R.strictAction U ht hs).pointIncl_restrictLeft g
  exact ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((h.symm.compRight _).trans
    (Homotopy.ofEq ((Category.assoc _ _ _).trans (.trans (congrArg (R.restMap U t _ ≫ ·) e.symm)
      (Category.assoc _ _ _).symm))))⟩

end RegionAction

end FurtherProofs.BlobAction

end
