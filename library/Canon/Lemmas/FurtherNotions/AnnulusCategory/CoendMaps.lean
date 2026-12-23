/-
Maps out of the coend algebra acting on an object of a module category.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.Lemmas.CoendAlgebra.InvariantProduct

/-!
# Maps out of an action of the coend algebra

Let `P` be an object of a right module category over a braided category `A`, with internal Homs out
of `P`, and `F` the coend algebra of `A`.  Then maps out of `P ⊙ᵣ F` are the dinatural families of
maps out of the objects `P ⊙ᵣ (V* ⊗ V)`.

## Main results

* `FurtherNotions.AnnulusCategory.existsUnique_action_desc`: this universal property.
* `FurtherNotions.AnnulusCategory.action_tensor_hom_ext` and
  `FurtherNotions.AnnulusCategory.action_pair_hom_ext`: the components detect maps out of
  `P ⊙ᵣ (Z ⊗ F)` and `P ⊙ᵣ (F ⊗ F)`.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory

universe v u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
  {P Q : M} [(actionLeft A P).IsLeftAdjoint]

/-- A map into the right adjoint, as the adjunct of a map out of the action. -/
theorem comp_homEquiv {X Y : A} (g : X ⟶ Y) (t : P ⊙ᵣ Y ⟶ Q) :
    g ≫ (Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv Y Q t =
      (Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv X Q (P ⊴ᵣ g ≫ t) :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv_naturality_left g t).symm

/-- The adjunct of a map, followed by the evaluation, is the map. -/
theorem homEquiv_comp_ev {X : A} (t : P ⊙ᵣ X ⟶ P) :
    P ⊴ᵣ (Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv X P t ≫ internalHomEv P P = t :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv_counit _ _ _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv _ P).symm_apply_apply t)

variable [BraidedCategory A] (F : CoendAlgebra A)

/-- The components of the coend algebra detect maps out of its action on an object. -/
theorem action_hom_ext {f g : P ⊙ᵣ F.X ⟶ Q}
    (h : ∀ (V : A) [HasRightDual V], P ⊴ᵣ F.ι V ≫ f = P ⊴ᵣ F.ι V ≫ g) : f = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv F.X Q).injective <|
    F.hom_ext fun V _ => (comp_homEquiv _ _).trans
      ((congrArg _ (h V)).trans (comp_homEquiv _ _).symm)

/-- They detect maps out of the action of an object followed by the coend algebra. -/
theorem action_tensor_hom_ext [∀ X : A, (tensorLeft X).IsLeftAdjoint] {Z : A}
    {f g : P ⊙ᵣ (Z ⊗ F.X) ⟶ Q}
    (h : ∀ (V : A) [HasRightDual V], P ⊴ᵣ (Z ◁ F.ι V) ≫ f = P ⊴ᵣ (Z ◁ F.ι V) ≫ g) : f = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv (Z ⊗ F.X) Q).injective <|
    F.whiskerLeft_hom_ext Z fun V _ => (comp_homEquiv _ _).trans
      ((congrArg _ (h V)).trans (comp_homEquiv _ _).symm)

/-- Pairs of them detect maps out of the action of the square of the coend algebra. -/
theorem action_pair_hom_ext {f g : P ⊙ᵣ (F.X ⊗ F.X) ⟶ Q}
    (h : ∀ (V W : A) [HasRightDual V] [HasRightDual W],
      P ⊴ᵣ (F.ι V ⊗ₘ F.ι W) ≫ f = P ⊴ᵣ (F.ι V ⊗ₘ F.ι W) ≫ g) : f = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A P)).homEquiv (F.X ⊗ F.X) Q).injective <|
    F.tensor_ext fun V W _ _ => (comp_homEquiv _ _).trans
      ((congrArg _ (h V W)).trans (comp_homEquiv _ _).symm)

/-- A dinatural family of maps out of the objects `P ⊙ᵣ (V* ⊗ V)` is given by exactly one map out
of the action of the coend algebra on `P`. -/
theorem existsUnique_action_desc (c : ∀ (V : A) [HasRightDual V], P ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ Q)
    (hc : ∀ {V W : A} [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      P ⊴ᵣ (rightAdjointMate f ▷ V) ≫ c V = P ⊴ᵣ ((Wᘁ : A) ◁ f) ≫ c W) :
    ∃! a : P ⊙ᵣ F.X ⟶ Q, ∀ (V : A) [HasRightDual V], P ⊴ᵣ F.ι V ≫ a = c V := by
  let adj := Adjunction.ofIsLeftAdjoint (actionLeft A P)
  obtain ⟨r, hr⟩ := F.exists_desc (fun V _ => adj.homEquiv _ Q (c V)) fun V W _ _ f =>
    (comp_homEquiv _ _).trans ((congrArg _ (hc f)).trans (comp_homEquiv _ _).symm)
  obtain ⟨a, rfl⟩ := (adj.homEquiv _ Q).surjective r
  have ha : ∀ (V : A) [HasRightDual V], P ⊴ᵣ F.ι V ≫ a = c V := fun V _ =>
    (adj.homEquiv _ Q).injective ((comp_homEquiv _ _).symm.trans (hr V))
  exact ⟨a, ha, fun b hb => action_hom_ext F fun V _ => (hb V).trans (ha V).symm⟩

end FurtherNotions.AnnulusCategory

end
