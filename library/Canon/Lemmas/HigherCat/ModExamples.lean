import Canon.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.DiscreteAction

/-!
# Elementary equivariant maps of simplicial sets with an action

Examples of objects and maps of the category of simplicial sets with an action of a simplicial
monoid: equivariant maps of sets, the product with the universal space and its projection, the
trivial action and the collapse to the point.
-/

namespace HigherCat.ModExamples

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open homotopyFixedPoints (universalSpace)

universe u

/-- The equivariant map of simplicial sets given by an equivariant map of sets. -/
def discreteHom (Γ : Type u) [Group Γ] {S T : Type u} [MulAction Γ S] [MulAction Γ T]
    (f : S → T) (hf : ∀ (γ : Γ) (s : S), f (γ • s) = γ • f s) :
    (⟨discreteSSet S⟩ : Mod SSet.{u} (discreteSSet Γ)) ⟶ ⟨discreteSSet T⟩ :=
  Mod.Hom.mk'' (discreteSSetMap f) ((isModHom_discreteSSetMap_iff Γ S T f).2 hf).smul_hom

variable {G : SSet.{u}} [MonObj G]

/-- The product of a simplicial set with an action and the universal space, with the diagonal
action. -/
def freeResolution (P : Mod SSet.{u} G) : Mod SSet.{u} G :=
  { X := P.X ⊗ universalSpace G
    mod := tensorModObj G P.X (universalSpace G) }

/-- The projection from the product with the universal space. -/
def freeResolutionProj (P : Mod SSet.{u} G) : freeResolution P ⟶ P :=
  Mod.Hom.mk' (M := freeResolution P) (N := P) (fst P.X (universalSpace G))
    ((isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl).smul_hom

/-- The map of products with the universal space that an equivariant map gives. -/
def freeResolutionMap {P Q : Mod SSet.{u} G} (f : P ⟶ Q) : freeResolution P ⟶ freeResolution Q :=
  Mod.Hom.mk' (M := freeResolution P) (N := freeResolution Q) (f.hom ▷ universalSpace G)
    ((isModHom_iff_smulApp G _ _ _).2 fun c g (x : P.X.obj c × (universalSpace G).obj c) =>
      congrArg (fun y : Q.X.obj c => (y, smulApp G (universalSpace G) g x.2))
        ((isModHom_iff_smulApp G _ _ f.hom).1 f.isModHom c g x.1)).smul_hom

variable (G) in
/-- A simplicial set with the trivial action. -/
def trivialAction (X : SSet.{u}) : Mod SSet.{u} G :=
  { X := X
    mod :=
      { smul := snd G X
        one_smul := by
          ext k x
          rfl
        mul_smul := by
          ext k x
          rfl } }

/-- The collapse of a simplicial set with an action to the point. -/
def toPoint (P : Mod SSet.{u} G) : P ⟶ trivialAction G (𝟙_ SSet.{u}) :=
  Mod.Hom.mk' (M := P) (N := trivialAction G (𝟙_ SSet.{u})) (toUnit P.X) (toUnit_unique _ _)

end HigherCat.ModExamples
