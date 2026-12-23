import Canon.FurtherNotions.BorelBundle

/-!
# The action of the torus on the bundles with a fixed torus bundle

A function with values in the torus `T` multiplies the identification of the induced `T`-torsor with
`F` in an object of `Bun_{N,F}`. The map `Bun_{N,F} → Bun_G` does not change, so it factors through
the quotient by `T`.

## Main results

* `FurtherNotions.BorelBundle.twist`, `FurtherNotions.BorelBundle.twistMap`: the action.
* `FurtherNotions.BorelBundle.fixedTorusToGroup_map_twistMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra
open scoped MonObj

namespace FurtherNotions.BorelBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- The points of the torus commute. -/
theorem act_comm {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ F.tot) (s t : T ⟶ P.torusGroup) :
    lift (lift x s ≫ F.act) t ≫ F.act = lift (lift x t ≫ F.act) s ≫ F.act := by
  rw [← F.action.act_mul, ← F.action.act_mul, mul_comm]

/-- A function with values in the torus multiplies the identification with `F`. -/
def twist (y : P.BunFixedTorus C F) (σ : C ⊗ y.bundle.base ⟶ P.torusGroup) :
    P.BunFixedTorus C F where
  bundle := y.bundle
  toFixed := lift y.toFixed (y.bundle.torsor.proj ≫ σ) ≫ F.act
  induces :=
    { comp_proj := by
        rw [Category.assoc, F.act_proj, lift_fst_assoc, y.induces.comp_proj]
      torus_equivariant := by
        have h := y.induces.torus_equivariant
        rw [← Category.assoc] at h ⊢
        rw [comp_lift_assoc, h, Category.assoc (lift _ _), reassoc_of% y.bundle.torsor.act_proj,
          lift_fst_assoc, act_comm, comp_lift_assoc]
      radical_invariant := by
        have h := y.induces.radical_invariant
        rw [← Category.assoc] at h ⊢
        rw [comp_lift_assoc, h, Category.assoc (lift _ _), reassoc_of% y.bundle.torsor.act_proj,
          lift_fst_assoc, comp_lift_assoc] }

/-- A morphism respects the identifications multiplied by a function. -/
def twistMap {y z : P.BunFixedTorus C F} (f : y ⟶ z) (σ : C ⊗ z.bundle.base ⟶ P.torusGroup) :
    twist y ((C ◁ f.bundle.base) ≫ σ) ⟶ twist z σ where
  bundle := f.bundle
  hom_toFixed := by
    change f.bundle.map.hom ≫ lift z.toFixed (z.bundle.torsor.proj ≫ σ) ≫ F.act =
      lift y.toFixed (y.bundle.torsor.proj ≫ (C ◁ f.bundle.base) ≫ σ) ≫ F.act
    rw [comp_lift_assoc, f.hom_toFixed, f.bundle.map.isPullback.w_assoc]

variable [Algebra.FiniteType k H]

/-- The map to the bundles of the group does not see the multiplication by functions with values in
the torus. -/
theorem fixedTorusToGroup_map_twistMap {y z : P.BunFixedTorus C F} (f : y ⟶ z)
    (σ : C ⊗ z.bundle.base ⟶ P.torusGroup) :
    (fixedTorusToGroup P C F).map (twistMap f σ) = (fixedTorusToGroup P C F).map f :=
  rfl

end FurtherNotions.BorelBundle
