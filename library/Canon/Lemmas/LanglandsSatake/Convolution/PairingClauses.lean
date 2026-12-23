/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.ConvolutionPairing

/-!
# The clauses of a convolution pairing

The clauses of a universal and of a natural pairing at two objects, restated so that they are
used without unfolding the definitions.

## Main results

* `LanglandsSatake.isUniversalPairing_iff`
* `LanglandsSatake.isNaturalPairing_iff`
* `LanglandsSatake.IsUniversalPairing.exists_bijOn`
* `LanglandsSatake.IsNaturalPairing.exists_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- A universal pairing, written out. -/
theorem isUniversalPairing_iff :
    IsUniversalPairing ρ P ψ ↔ ∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b c, b ≥ a + n₀ →
      c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
      Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
            (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _) :=
  Iff.rfl

/-- A natural pairing, written out. -/
theorem isNaturalPairing_iff :
    IsNaturalPairing ρ P ψ ↔ ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
      (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
      (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
      (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
      StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
      StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (hs.1 c)))
          (ψ A' B' a b c) =
        gradedPost (ψ A B a b c)
          (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
              ((graphLift ρ b c).map (fs.1 c))).app _ ≫
            ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              ((graphLift ρ a b).map (gs.1 b))) :=
  Iff.rfl

/-- The bijections of a universal pairing. -/
theorem IsUniversalPairing.exists_bijOn (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y →
      VanishesOffLevel ρ P (c - a) c Y →
      Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
            (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _) :=
  isUniversalPairing_iff.mp h A B

/-- The squares of a natural pairing. -/
theorem IsNaturalPairing.exists_eq (h : IsNaturalPairing ρ P ψ) {A A' B B' : ρ.SatakeCategory P}
    {f : A ⟶ A'} {g : B ⟶ B'} {fs : StableSystem.compatibleFamilies k A.obj A'.obj}
    {gs : StableSystem.compatibleFamilies k B.obj B'.obj}
    {hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj}
    (hf : StableSystem.Hom.mk fs = f.hom) (hg : StableSystem.Hom.mk gs = g.hom)
    (hh : StableSystem.Hom.mk hs = (f ⊗ₘ g).hom) : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (hs.1 c)))
          (ψ A' B' a b c) =
        gradedPost (ψ A B a b c)
          (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
              ((graphLift ρ b c).map (fs.1 c))).app _ ≫
            ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              ((graphLift ρ a b).map (gs.1 b))) :=
  isNaturalPairing_iff.mp h A A' B B' f g fs gs hs hf hg hh

end LanglandsSatake

end
