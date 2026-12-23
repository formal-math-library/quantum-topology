/-
The torsors with connection which a product induces.
-/
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.ProductSystems

/-!
# The parts and the twist of a product of torsors with connection

On a curve the product of a torsor `P` of `G` with connection and a fixed torsor `E` of `F` with
connection induces `P` and `E` along the projections of the product of the groups, and the twist of
`P` by `E` along a homomorphism from this product to `G`.

## Main definitions

* `LanglandsStatement.pairSystemsFst`, `LanglandsStatement.pairSystemsSnd`: the parts.
* `LanglandsStatement.pairSystemsTwist`: **the twist.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands ClassicalLanglands.LocalSystemPoint

namespace LanglandsStatement

variable {k : CommRingCat.{u}} {X H G F : Over (Spec k)} [GrpObj H] [GrpObj G] [GrpObj F]
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] (π₁ : H ⟶ G) (π₂ : H ⟶ F) [IsMonHom π₁]
  [IsMonHom π₂] [IsIso (lift π₁ π₂)] (E : TorsorWithConnection F X)

section First

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The product of a torsor with connection with `E` induces it along the first projection. -/
def pairSystemFst (A : LocalSystemPoint X G) :
    A ≅ (induced X π₁).obj (pairSystem π₁ π₂ E A) :=
  isoInduced (isHorizontal_pairFst π₁ π₂ E A.connection)

theorem comp_pairSystemFst {A C : LocalSystemPoint X G} (m : A ⟶ C) :
    m ≫ (pairSystemFst π₁ π₂ E C).hom =
      (pairSystemFst π₁ π₂ E A).hom ≫ (induced X π₁).map (pairSystemMap π₁ π₂ E m) :=
  comp_isoInduced (isHorizontal_pairFst π₁ π₂ E A.connection)
    (isHorizontal_pairFst π₁ π₂ E C.connection) m (pairSystemMap π₁ π₂ E m) rfl
    (pairSystemMap_fst π₁ π₂ E m).symm

/-- **The first part of the product.** -/
def pairSystemsFst : 𝟭 (LocalSystemPoint X G) ≅ pairSystems π₁ π₂ E ⋙ induced X π₁ :=
  NatIso.ofComponents (pairSystemFst π₁ π₂ E) fun m => comp_pairSystemFst π₁ π₂ E m

variable (ρ : G ⊗ F ⟶ G) [IsMonHom ρ]

/-- The product of a torsor with connection with `E` induces its twist by `E`. -/
def pairSystemTwist (A : LocalSystemPoint X G) : (systemTwist ρ E).obj A ≅
    (induced X (lift π₁ π₂ ≫ ρ)).obj (pairSystem π₁ π₂ E A) :=
  isoInduced (isHorizontal_pairTwist π₁ π₂ E ρ A)

theorem comp_pairSystemTwist {A C : LocalSystemPoint X G} (m : A ⟶ C) :
    (systemTwist ρ E).map m ≫ (pairSystemTwist π₁ π₂ E ρ C).hom =
      (pairSystemTwist π₁ π₂ E ρ A).hom ≫
        (induced X (lift π₁ π₂ ≫ ρ)).map (pairSystemMap π₁ π₂ E m) :=
  comp_isoInduced (A := (systemTwist ρ E).obj A) (A' := (systemTwist ρ E).obj C)
    (isHorizontal_pairTwist π₁ π₂ E ρ A) (isHorizontal_pairTwist π₁ π₂ E ρ C)
    ((systemTwist ρ E).map m) (pairSystemMap π₁ π₂ E m) rfl (pairSystemMap_twist π₁ π₂ E m ρ).symm

/-- **The twist is induced from the product.** -/
def pairSystemsTwist :
    systemTwist ρ E ≅ pairSystems π₁ π₂ E ⋙ induced X (lift π₁ π₂ ≫ ρ) :=
  NatIso.ofComponents (pairSystemTwist π₁ π₂ E ρ) fun m => comp_pairSystemTwist π₁ π₂ E ρ m

end First

variable [IsAffineHom F.hom] [Flat F.hom] [LocallyOfFinitePresentation F.hom]

/-- The product of a torsor with connection with `E` induces `E` along the second projection. -/
def pairSystemSnd (A : LocalSystemPoint X G) : E.constantFamily.obj A.toBunPoint.algebra ≅
    (induced X π₂).obj (pairSystem π₁ π₂ E A) :=
  isoInduced (A := E.constantFamily.obj A.toBunPoint.algebra)
    (isHorizontal_pairSnd π₁ π₂ E A.connection)

theorem comp_pairSystemSnd {A C : LocalSystemPoint X G} (m : A ⟶ C) :
    E.constantFamily.map m.toBunHom.map ≫ (pairSystemSnd π₁ π₂ E C).hom =
      (pairSystemSnd π₁ π₂ E A).hom ≫ (induced X π₂).map (pairSystemMap π₁ π₂ E m) :=
  comp_isoInduced (A := E.constantFamily.obj A.toBunPoint.algebra)
    (A' := E.constantFamily.obj C.toBunPoint.algebra)
    (isHorizontal_pairSnd π₁ π₂ E A.connection) (isHorizontal_pairSnd π₁ π₂ E C.connection)
    (E.constantFamily.map m.toBunHom.map) (pairSystemMap π₁ π₂ E m) rfl
    (pairSystemMap_snd π₁ π₂ E m).symm

/-- **The second part of the product.** -/
def pairSystemsSnd : toAlgebra X G ⋙ E.constantFamily ≅ pairSystems π₁ π₂ E ⋙ induced X π₂ :=
  NatIso.ofComponents (pairSystemSnd π₁ π₂ E) fun m => comp_pairSystemSnd π₁ π₂ E m

end LanglandsStatement

end
