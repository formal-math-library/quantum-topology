import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.EquivariantMaps
import Canon.Lemmas.HigherCat.EquivariantCurry
import Mathlib.CategoryTheory.Action.Basic

/-!
# Homotopy fixed points of actions of discrete groups

For simplicial sets with an action of a discrete group `G` the homotopy fixed points are right
adjoint to the product with the universal space of `G`.

## Main definitions

* `FurtherNotions.TheorySpaces.fixedPoints G`: the homotopy fixed points, as a functor.
* `FurtherNotions.TheorySpaces.universalAction G`: the product with the universal space.
* `FurtherNotions.TheorySpaces.fixedPointsAdjunction G`: the adjunction.
-/

open CategoryTheory MonoidalCategory HigherCat
open HigherCat.homotopyFixedPoints (universalSpace)

noncomputable section

namespace FurtherNotions.TheorySpaces

variable {G : Type} [Group G]

/-- The simplicial set under an action. -/
def actionSpace (M : Action SSet.{0} G) : SSet.{0} :=
  M.V

instance (M : Action SSet.{0} G) : ModObj (discreteSSet G) (actionSpace M) :=
  discreteModObj M.ρ M.ρ.map_one M.ρ.map_mul

/-- The map of simplicial sets under an equivariant map. -/
def actionSpace.map {M N : Action SSet.{0} G} (f : M ⟶ N) : actionSpace M ⟶ actionSpace N :=
  f.hom

instance {M N : Action SSet.{0} G} (f : M ⟶ N) :
    IsModHom (discreteSSet G) (actionSpace.map f) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun n g x =>
    congrArg (fun k : M.V ⟶ N.V => k.app n x) (f.comm (discreteSSet.toPoint g))

variable (G) in
/-- The homotopy fixed points of simplicial sets with an action. -/
def fixedPoints : Action SSet.{0} G ⥤ SSet.{0} where
  obj M := homotopyFixedPoints (discreteSSet G) (actionSpace M)
  map f := CobordismLurie.equivariantPostcompose _ (actionSpace.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (G) in
/-- The action of an element of `G` on the universal space. -/
def universalTranslate (g : G) :
    universalSpace (discreteSSet G) ⟶ universalSpace (discreteSSet G) where
  app c := ↾fun x => smulApp (discreteSSet G) (universalSpace (discreteSSet G))
    (discreteSSet.ofPoint c g) x

theorem universalTranslate_one : universalTranslate G 1 = 𝟙 _ := by
  ext c x
  exact funext fun i => one_mul (M := G) (x i)

theorem universalTranslate_mul (g h : G) :
    universalTranslate G (g * h) = universalTranslate G h ≫ universalTranslate G g := by
  ext c x
  exact funext fun i => mul_assoc (G := G) g h (x i)

variable (G) in
/-- The product of a simplicial set with the universal space of `G`. -/
def universalAction : SSet.{0} ⥤ Action SSet.{0} G where
  obj K :=
    { V := K ⊗ universalSpace (discreteSSet G)
      ρ :=
        { toFun := fun g => K ◁ universalTranslate G g
          map_one' := (congrArg (K ◁ ·) universalTranslate_one).trans
            (MonoidalCategory.whiskerLeft_id _ _)
          map_mul' := fun g h => (congrArg (K ◁ ·) (universalTranslate_mul g h)).trans
            (MonoidalCategory.whiskerLeft_comp _ _ _) } }
  map k :=
    { hom := k ▷ universalSpace (discreteSSet G)
      comm := fun g => whisker_exchange k (universalTranslate G g) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A pairing is equivariant in its second argument when it commutes with the actions. -/
theorem isEquivariantPairing_iff (K : SSet.{0}) (M : Action SSet.{0} G)
    (φ : K ⊗ universalSpace (discreteSSet G) ⟶ actionSpace M) :
    IsEquivariantPairing (discreteSSet G) φ ↔
      ∀ g, ((universalAction G).obj K).ρ g ≫ φ = φ ≫ M.ρ g := by
  refine ⟨fun h g => ?_, fun h c w g s => ?_⟩
  · ext c ⟨w, s⟩
    exact h c w (discreteSSet.ofPoint c g) s
  · exact congrArg (fun f => f.app c (w, s)) (h (discreteSSet.toPoint g))

/-- Maps to the homotopy fixed points are the equivariant maps from the product with the
universal space. -/
def fixedPointsEquiv (K : SSet.{0}) (M : Action SSet.{0} G) :
    ((universalAction G).obj K ⟶ M) ≃ (K ⟶ (fixedPoints G).obj M) where
  toFun φ := equivariantHom.curryEquiv (discreteSSet G) (W := K)
    (S := universalSpace (discreteSSet G)) (K := actionSpace M)
      ⟨φ.hom, (isEquivariantPairing_iff K M φ.hom).2 φ.comm⟩
  invFun ψ :=
    let p := (equivariantHom.curryEquiv (discreteSSet G) (W := K)
      (S := universalSpace (discreteSSet G)) (K := actionSpace M)).symm ψ
    { hom := p.1
      comm := (isEquivariantPairing_iff K M p.1).1 p.2 }
  left_inv φ := Action.hom_ext _ _ (congrArg Subtype.val
    ((equivariantHom.curryEquiv (discreteSSet G) (W := K) (S := universalSpace (discreteSSet G))
      (K := actionSpace M)).symm_apply_apply ⟨φ.hom, _⟩))
  right_inv ψ := (equivariantHom.curryEquiv (discreteSSet G) (W := K)
    (S := universalSpace (discreteSSet G)) (K := actionSpace M)).apply_symm_apply ψ

variable (G) in
/-- **Homotopy fixed points are right adjoint** to the product with the universal space. -/
def fixedPointsAdjunction : universalAction G ⊣ fixedPoints G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fixedPointsEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end FurtherNotions.TheorySpaces
