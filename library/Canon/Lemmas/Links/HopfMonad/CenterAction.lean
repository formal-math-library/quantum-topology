/-
The action of a half-braiding on the coends of a centralizer, and the half-braiding of an action.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix

/-!
# Half-braidings and actions of the central monad

Let `Z` be a centralizer of a monoidal category with left duals, with structure maps `s`, and let
`∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)` be the family with which it is a family of conjugation coends.

* `Published.HopfMonad.map_centerAction`, `η_centerAction`, `μ_centerAction`: the action of a
  half-braiding is natural, unital and associative.
* `Published.HopfMonad.centerAction_unit`, `centerAction_tensor`: its values at the unit and at a
  tensor product of the centre.
* `Published.HopfMonad.exists_halfBraiding`: an action `r` on `M` gives the half-braiding
  `(Y ⊗ r) ∂_{M,Y}` when the category is rigid.
-/

universe v u

open CategoryTheory MonoidalCategory CentralMonad

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C]

/-- The universal family followed by the action of a half-braiding is the half-braiding. -/
theorem u_centerAction (Z : Centralizer C) (M : Center C) (Y : C) :
    bend (Z.leg M.1) Y ≫ Y ◁ Z.centerAction M = (M.2.β Y).hom := by
  rw [Z.centerAction_eq]
  exact u_actionOfBraiding Z.conjCoend M.2 Y

/-- The actions of half-braidings are natural. -/
theorem map_centerAction (Z : Centralizer C) {M N : Center C} (f : M ⟶ N) :
    Z.map f.f ≫ Z.centerAction N = Z.centerAction M ≫ f.f := by
  rw [Z.map_eq, Z.centerAction_eq, Z.centerAction_eq]
  exact (map_comp_actionOfBraiding_iff Z.conjCoend M.2 N.2 f.f).2 f.comm

variable {Z : Centralizer C} (s : Z.Structure)

/-- The action of a half-braiding is unital. -/
theorem η_centerAction (M : Center C) : s.η.app M.1 ≫ Z.centerAction M = 𝟙 M.1 := by
  rw [s.η_app, Z.centerAction_eq]
  exact ι_actionOfBraiding Z.conjCoend M.2

/-- The action of a half-braiding is associative. -/
theorem μ_centerAction (M : Center C) :
    s.μ.app M.1 ≫ Z.centerAction M = Z.map (Z.centerAction M) ≫ Z.centerAction M := by
  rw [s.μ_app, Z.map_eq, Z.centerAction_eq]
  exact actionOfBraiding_assoc Z.conjCoend M.2

/-- The action on the unit of the centre is the counit. -/
theorem centerAction_unit : Z.centerAction (𝟙_ (Center C)) = s.ε := by
  rw [Z.centerAction_eq]
  exact actionOfBraiding_eq Z.conjCoend fun Y => s.u_ε Y

/-- The action on a tensor product in the centre is the comultiplication followed by the two
actions. -/
theorem centerAction_tensor (M N : Center C) :
    Z.centerAction (M ⊗ N) = s.δ M.1 N.1 ≫ (Z.centerAction M ⊗ₘ Z.centerAction N) := by
  refine (Z.conjCoend (M.1 ⊗ N.1)).hom_ext₀ _ _ fun Y => ?_
  change bend (Z.leg (M.1 ⊗ N.1)) Y ≫ Y ◁ Z.centerAction (M ⊗ N) =
    bend (Z.leg (M.1 ⊗ N.1)) Y ≫ Y ◁ (s.δ M.1 N.1 ≫ (Z.centerAction M ⊗ₘ Z.centerAction N))
  refine (u_centerAction Z (M ⊗ N) Y).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (s.u_δ M.1 N.1 Y)]
  change (α_ M.1 N.1 Y).hom ≫ M.1 ◁ (N.2.β Y).hom ≫ (α_ M.1 Y N.1).inv ≫
    (M.2.β Y).hom ▷ N.1 ≫ (α_ Y M.1 N.1).hom = _
  rw [← u_centerAction Z M Y, ← u_centerAction Z N Y, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ M.1 ◁ bend (Z.leg N.1) Y ⊗≫
          ((M.1 ⊗ Y) ◁ Z.centerAction N ≫ bend (Z.leg M.1) Y ▷ N.1) ⊗≫
            Y ◁ Z.centerAction M ▷ N.1 ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A morphism commutes with the actions of two modules if and only if it commutes with their
families. -/
theorem map_action_iff {M N : s.toMonad.Algebra} (f : M.A ⟶ N.A) :
    Z.map f ≫ N.a = M.a ≫ f ↔ ∀ Y, f ▷ Y ≫ bend (Z.leg N.A) Y ≫ Y ◁ N.a =
      (bend (Z.leg M.A) Y ≫ Y ◁ M.a) ≫ Y ◁ f := by
  have := map_comp_action_iff Z.conjCoend M.a N.a f
  rwa [← Z.map_eq] at this

end RightRigid

variable [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)

/-- In a rigid category the family of a module is a half-braiding. -/
theorem exists_halfBraiding (M : s.toMonad.Algebra) :
    ∃ b : HalfBraiding M.A, ∀ Y, (b.β Y).hom = bend (Z.leg M.A) Y ≫ Y ◁ M.a := by
  have h₁ : (Z.conjCoend M.A).ι ≫ M.a = 𝟙 M.A := by
    rw [← s.η_app]
    exact M.unit
  have h₂ : CentralMonad.map Z.conjCoend M.a ≫ M.a = mu Z.conjCoend M.A ≫ M.a := by
    rw [← s.μ_app]
    exact (congrArg (· ≫ M.a) (Z.map_eq (V := (Z.cowedge M.A).pt) M.a).symm).trans M.assoc.symm
  exact ⟨halfBraidingOfAction Z.conjCoend M.a h₁ h₂, fun Y => rfl⟩

/-- The canonical R-matrix followed by the actions of two half-braidings is the half-braiding of the
first object at the second. -/
theorem rMatrix_centerAction (M N : Center C) :
    s.rMatrix M.1 N.1 ≫ (Z.centerAction N ⊗ₘ Z.centerAction M) = (M.2.β N.1).hom := by
  have h : (Z.conjCoend N.1).ι ≫ Z.centerAction N = 𝟙 N.1 := by
    rw [← s.η_app]
    exact η_centerAction s N
  rw [s.rMatrix_eq]
  exact (rMatrix_tensorHom_action Z.conjCoend _ _ h).trans (u_centerAction Z M N.1)

end Published.HopfMonad
