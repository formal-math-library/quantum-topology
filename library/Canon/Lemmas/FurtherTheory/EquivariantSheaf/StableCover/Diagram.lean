import Canon.AlgebraicGeometry.Group.Action.LocallyLinear
import Canon.Lemmas.AlgebraicGeometry.SmoothLifting.Coordinates
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Coaction

/-!
# The diagram of graded rings of a family of stable affine opens

Let the multiplicative group act on a scheme over the complex numbers. The functions on the stable
affine opens are graded by the weights, and restriction keeps the weights.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.stableAction`: the action on a stable affine open.
* `FurtherTheory.EquivariantSheaf.stableDiagram`: the diagram of graded rings.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SmoothLifting
open LaurentPolynomial LaurentCoaction TensorProduct
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- A morphism into an open subscheme, over a base. -/
def openLift {S : Scheme.{0}} {T U X : Over S} (j : U ⟶ X) [IsOpenImmersion j.left] (f : T ⟶ X)
    (h : Set.range f.left ⊆ Set.range j.left) : T ⟶ U :=
  Over.homMk (IsOpenImmersion.lift j.left f.left h) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

/-- It is the given morphism. -/
theorem openLift_comp {S : Scheme.{0}} {T U X : Over S} (j : U ⟶ X) [IsOpenImmersion j.left]
    (f : T ⟶ X) (h : Set.range f.left ⊆ Set.range j.left) : openLift j f h ≫ j = f :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

variable {X : Over (Spec (.of ℂ))} {V W : X.left.Opens}

/-- An affine open as a morphism from an affine scheme. -/
def affineOver (hV : IsAffineOpen V) :
    (Spec (.of (Functions X.hom V))).asOver (Spec (.of ℂ)) ⟶ X :=
  Over.homMk hV.fromSpec (fromSpec_comp hV)

instance (hV : IsAffineOpen V) : IsOpenImmersion (affineOver hV).left :=
  inferInstanceAs (IsOpenImmersion hV.fromSpec)

instance (hV : IsAffineOpen V) : Mono (affineOver hV) :=
  Over.mono_of_mono_left _

/-- The inclusions of affine opens are compatible with restriction. -/
theorem specOver_res_affineOver (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) :
    specOver (res X.hom h) ≫ affineOver hV = affineOver hW :=
  Over.OverMorphism.ext (hV.map_fromSpec hW (homOfLE h).op)

variable [ModObj multiplicativeGroup X]

/-- The action carries a stable affine open into itself. -/
theorem range_action_subset (hV : IsAffineOpen V) (h : IsStableOpen multiplicativeGroup V) :
    Set.range (multiplicativeGroup ◁ affineOver hV ≫ γ[multiplicativeGroup, X]).left ⊆
      Set.range hV.fromSpec := by
  rintro _ ⟨z, rfl⟩
  rw [hV.range_fromSpec]
  have h1 : (multiplicativeGroup ◁ affineOver hV).left z ∈
      (snd multiplicativeGroup X).left ⁻¹ᵁ V := by
    show (snd multiplicativeGroup X).left ((multiplicativeGroup ◁ affineOver hV).left z) ∈ V
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact hV.range_fromSpec.le ⟨_, rfl⟩
  exact h h1

/-- The action on a stable affine open. -/
def stableAction (hV : IsAffineOpen V) (h : IsStableOpen multiplicativeGroup V) :
    multiplicativeGroup ⊗ (Spec (.of (Functions X.hom V))).asOver (Spec (.of ℂ)) ⟶
      (Spec (.of (Functions X.hom V))).asOver (Spec (.of ℂ)) :=
  openLift (affineOver hV) (multiplicativeGroup ◁ affineOver hV ≫ γ[multiplicativeGroup, X])
    (range_action_subset hV h)

/-- It is the restriction of the given action. -/
theorem stableAction_affineOver (hV : IsAffineOpen V) (h : IsStableOpen multiplicativeGroup V) :
    stableAction hV h ≫ affineOver hV =
      multiplicativeGroup ◁ affineOver hV ≫ γ[multiplicativeGroup, X] :=
  openLift_comp _ _ _

variable {κ : Type} [Preorder κ]

/-- The diagram of graded rings of a family of stable affine opens, smaller opens being larger in
the order. -/
def stableDiagram {V : κ → X.left.Opens} (hV : ∀ k, IsAffineOpen (V k))
    (hs : ∀ k, IsStableOpen multiplicativeGroup (V k)) (hle : ∀ {k l}, k ≤ l → V l ≤ V k) :
    GradedRingDiagram κ where
  ring k := Functions X.hom (V k)
  res h := res X.hom (hle h)
  res_self k f := congrArg (fun g => g.hom f) (X.left.presheaf.map_id (.op (V k)))
  res_trans h h' f := congrArg (fun g => g.hom f)
    (X.left.presheaf.map_comp (homOfLE (hle h)).op (homOfLE (hle h')).op).symm
  coaction k := affineCoaction (stableAction (hV k) (hs k))
  isCoaction k := isCoaction_affineCoaction _ (stableAction_affineOver (hV k) (hs k))
  res_equivariant {k l} h f := affineCoaction_apply_eq (stableAction_affineOver (hV k) (hs k))
    (stableAction_affineOver (hV l) (hs l)) (specOver_res_affineOver (hV k) (hV l) (hle h)) f

end FurtherTheory.EquivariantSheaf
