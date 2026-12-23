import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver

/-!
# The algebras of a twist

Gluing identity bordisms makes the family of the identity bordism of a collar an algebra with an
even unit, and the families of the bordisms are bimodules over the algebras of their collars.

## Main results

* `FurtherTheory.Twist.parity_one`: the unit is even.
* `FurtherTheory.Twist.glue_left`, `FurtherTheory.Twist.glue_right`: gluing commutes with the
  actions of the algebras of the outer collars.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.Twist

open CSManifold Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S : CSManifold.{u}} (T : Twist.{u} I X)

/-- The units of the algebras are even. -/
theorem parity_one (A : Collar.Over I X S) : (T.obj (refl A)).parity ⊤ (T.one A) = T.one A :=
  (T.map_flip (refl A).flip rfl ⊤ _).symm.trans (T.map_one _)

theorem one_mul (A : Collar.Over I X S) (x : (T.obj (refl A)).sections ⊤) :
    (T.glue (.reflRight (refl A))).app ⊤ (T.one A) x = x :=
  (congrArg (fun e => (T.glue (.reflRight (refl A))).app ⊤ e x)
    ((T.obj (refl A)).restrict_refl ⊤ _).symm).trans (T.one_glue (.reflRight (refl A)) rfl ⊤ x)

theorem mul_one (A : Collar.Over I X S) (x : (T.obj (refl A)).sections ⊤) :
    (T.glue (.reflRight (refl A))).app ⊤ x (T.one A) = x :=
  reflLeft_refl A ▸ (congrArg ((T.glue (.reflLeft (refl A))).app ⊤ x)
    ((T.obj (refl A)).restrict_refl ⊤ _).symm).trans (T.glue_one (.reflLeft (refl A)) rfl ⊤ x)

variable {A₀ A₁ A₂ : Collar.Over I X S} {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
  {B : Bordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (U : Opens S.space)

/-- Gluing commutes with the action of the algebra of the outgoing collar. -/
theorem glue_left (a x y) : (T.glue g).app U ((T.glue (.reflRight B₂)).app U a x) y =
    (T.glue (.reflRight B)).app U a ((T.glue g).app U x y) :=
  (T.glue_assoc g (.reflRight B) (.reflRight B₂) g g.first.id_comp
    (g.second.id_comp.trans g.second.comp_id.symm) ((congrArg (Germ.comp · (.ofSubset
      (Bordism.core_refl A₂.1).subset)) g.isGluing.2.1.2.1).symm.trans (Germ.comp_assoc _ _ _))
    U y x a).symm

/-- Gluing commutes with the action of the algebra of the incoming collar. -/
theorem glue_right (x y a) : (T.glue g).app U x ((T.glue (.reflLeft B₁)).app U y a) =
    (T.glue (.reflLeft B)).app U ((T.glue g).app U x y) a :=
  T.glue_assoc (.reflLeft B₁) g g (.reflLeft B) ((Germ.comp_assoc _ _ _).symm.trans (congrArg
    (Germ.comp · (.ofSubset (Bordism.core_refl A₀.1).subset)) g.isGluing.2.1.1))
    (g.first.comp_id.trans g.first.id_comp.symm) g.second.id_comp.symm U a y x

end FurtherTheory.Twist

end
