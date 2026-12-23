/-
The cells of central homomorphisms over one another along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.OverComposite
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Natural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.BraidingOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CoveredCellsOver

/-!
# Cells of central homomorphisms over one another

Let `H` and `K` be central homomorphisms and `Φ` a monoidal homomorphism such that the
half-braidings of the images under `K` lie over those under `H` along `Φ`. The cell of `K f` at an
image lies over the braiding at `f`, and so does that of `H f`. So the one lies over the other. Both
are natural, and if the images cover all objects, this holds at all objects
(`FurtherProofs.EmergentFermions.BraidingOver.cellsOver`).
-/

universe w₀ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor}
  {T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ}

section Pass

variable (T) (x : Z) {y y' : Z} (g : y ⟶ y')

/-- The square of `1 ⊗ g` lies over one. -/
theorem TensorOver.overCell_passSquare :
    Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver
        (Φ.tensorSquare (Φ.toPseudofunctor.idOver (τ.app x)) (τ.naturality g)) (T.square x y'))
      (Φ.toPseudofunctor.compOver (T.square x y) (τ.naturality (MZ.tensorHom (𝟙 x) g)))
      (Descent.passSquare K x g).hom (Descent.passSquare H x g).hom :=
  ((overCell_tensorHomIso (Pseudofunctor.overCell_naturality_id τ x).inv
    (.refl (F := Φ.toPseudofunctor) (τ.naturality g))).whiskerRight _).comp (T.over_χ (𝟙 x) g)

/-- The square of `g ⊗ 1` lies over one. -/
theorem TensorOver.overCell_passSquare' :
    Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver
        (Φ.tensorSquare (τ.naturality g) (Φ.toPseudofunctor.idOver (τ.app x))) (T.square y' x))
      (Φ.toPseudofunctor.compOver (T.square y x) (τ.naturality (MZ.tensorHom g (𝟙 x))))
      (Descent.passSquare' K x g).hom (Descent.passSquare' H x g).hom :=
  ((overCell_tensorHomIso (.refl (F := Φ.toPseudofunctor) (τ.naturality g))
    (Pseudofunctor.overCell_naturality_id τ x).inv).whiskerRight _).comp (T.over_χ g (𝟙 x))

end Pass

variable (S : ∀ a, BraidingOver T a)

/-- The cell at an image lies over one. -/
theorem BraidingOver.cellAtOver {a b : Z} (f : a ⟶ b) (c : Z) :
    CellAtOver (S a).square (S b).square (τ.naturality f) (τ.app c) (K.cell f (K.obj c))
      (H.cell f (H.obj c)) :=
  Pseudofunctor.overCell_of_overCell (isEquivalence_χApp (G := Descent.hom H) c b)
    (Pseudofunctor.overCell_compOver (T.overCell_passSquare' c f) ((S b).over_u c))
    (Pseudofunctor.overCell_compOver ((S a).over_u c) (T.overCell_passSquare c f))
    (Descent.overCell_bNat_left K c f) (Descent.overCell_bNat_left H c f)

/-- **The cells of two central homomorphisms lie over one another.** -/
theorem BraidingOver.cellsOver [∀ a b : M, (Φ.toPseudofunctor.mapFunctor a b).IsEquivalence]
    {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    (hD : MD.IsLinear k)
    (hcov : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) {a b : Z} (f : a ⟶ b) :
    CellsOver (S a).square (S b).square (τ.naturality f) (H.cell f) (K.cell f) :=
  cellsOver_of_cover k hD hcov (hτ b) (S a).natural (S b).natural (H.cell_natural f)
    (K.cell_natural f) hτ (cellAtOver S f)

end FurtherProofs.EmergentFermions
