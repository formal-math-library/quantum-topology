/-
A scalar ribbon functor on framed tangles for three colours at the level one.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Tangle.Ribbon.UpStrand
import Canon.Lemmas.TensorCat.PointedExamples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# A scalar witness for the skein relations of `SU(3)` at the level one

Modulo `73` the element `8` is a cube root of unity and `10 ^ 4 = -1`.  The pointed category of
`ℤ/3` with the bicharacter `8 ^ (a b)` receives a braided functor of framed tangles under which a
positive kink and a positive crossing of upward strands are `8`, the trivial circle is `1` and
three upward points have the degree zero.

* `Homfly.LevelOneWitness.exists_scalarFunctor`: the functor.
-/

open CategoryTheory MonoidalCategory TangleB TensorCat

namespace Homfly.LevelOneWitness

instance fact_prime_seventyThree : Fact (Nat.Prime 73) :=
  ⟨by norm_num⟩

/-- The cube root of unity `8` modulo `73`. -/
def eight : (ZMod 73)ˣ :=
  ⟨8, 64, by decide, by decide⟩

/-- The bicharacter `8 ^ (a b)` on `ℤ/3`. -/
def pairing : Bicharacter (ZMod 3) (ZMod 73) :=
  Bicharacter.ofRootOfUnity 3 eight (by decide)

theorem pairing_one_one : ((pairing.toFun 1 1 : (ZMod 73)ˣ) : ZMod 73) = 8 := by decide

/-- **The scalar functor.** -/
theorem exists_scalarFunctor :
    ∃ (F : FT ⥤ Pointed pairing) (_ : F.Braided),
      PreservesTwist F FT.twist (Pointed.quadraticTwist pairing) ∧
      Pointed.scalar (F.map (FT.twist.hom.app (FT.of [false]))) = 8 ∧
      Pointed.scalar (F.map (β_ (FT.of [false]) (FT.of [false])).hom) = 8 ∧
      Pointed.scalar (F.map Homfly.circle) = 1 ∧
      (F.obj (FT.of [false, false, false])).deg = (F.obj (FT.of [])).deg := by
  let _ : RigidCategory (Pointed pairing) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hX⟩ := FT.exists_isRibbonFunctor_up (Pointed.quadraticTwist pairing)
    (Pointed.isRibbon_quadraticTwist _) (⟨1⟩ : Pointed pairing)
  have hdeg : (F.obj (FT.of [false])).deg = 1 := congrArg Pointed.deg hX
  have hiso : ∀ {A B : Pointed pairing}, (A ≅ B) → A.deg = B.deg := by
    intro A B e
    by_contra h
    have h1 := congrArg Pointed.scalar e.hom_inv_id
    rw [Pointed.scalar_comp, Pointed.scalar_eq_zero e.hom h, zero_mul, Pointed.scalar_id] at h1
    exact zero_ne_one h1
  refine ⟨F, iF, hF.2.2, ?_, ?_, ?_, ?_⟩
  · rw [hF.2.2 (FT.of [false])]
    show Pointed.scalar ((Pointed.quadraticTwist pairing).hom.app (F.obj (FT.of [false]))) = 8
    rw [Pointed.quadraticTwist, Pointed.scalar_autOfUnits_hom_app, Bicharacter.quadratic, hdeg,
      pairing_one_one]
  · have h1 : Pointed.scalar (Functor.OplaxMonoidal.δ F (FT.of [false]) (FT.of [false])) *
        Pointed.scalar (Functor.LaxMonoidal.μ F (FT.of [false]) (FT.of [false])) = 1 := by
      rw [← Pointed.scalar_comp, Functor.Monoidal.δ_μ, Pointed.scalar_id]
    rw [Functor.map_braiding, Pointed.scalar_comp, Pointed.scalar_comp,
      Pointed.scalar_braiding_hom, hdeg, pairing_one_one]
    linear_combination (8 : ZMod 73) * h1
  · rw [Homfly.map_circle F _ hF.2.2 (eqToIso hX) ((⟨1⟩ : Pointed pairing)ᘁ)]
    have h1 : Pointed.scalar (Functor.OplaxMonoidal.η F) *
        Pointed.scalar (Functor.LaxMonoidal.ε F) = 1 := by
      rw [← Pointed.scalar_comp, Functor.Monoidal.η_ε, Pointed.scalar_id]
    have h2 : Pointed.scalar (η_ (⟨1⟩ : Pointed pairing) ((⟨1⟩ : Pointed pairing)ᘁ) ≫
        (Pointed.quadraticTwist pairing).hom.app ⟨1⟩ ▷ ((⟨1⟩ : Pointed pairing)ᘁ) ≫
          (β_ (⟨1⟩ : Pointed pairing) ((⟨1⟩ : Pointed pairing)ᘁ)).hom ≫
            ε_ (⟨1⟩ : Pointed pairing) ((⟨1⟩ : Pointed pairing)ᘁ)) = 1 := by
      decide
    rw [Pointed.scalar_comp, Pointed.scalar_comp, h2, one_mul]
    exact h1
  · have e : ∀ u w : List Bool,
        (F.obj (FT.of (u ++ w))).deg = (F.obj (FT.of u)).deg + (F.obj (FT.of w)).deg :=
      fun u w => hiso (Functor.Monoidal.μIso F (FT.of u) (FT.of w)).symm
    have h0 : (F.obj (FT.of [])).deg = 0 := hiso (Functor.Monoidal.εIso F).symm
    rw [show [false, false, false] = [false] ++ ([false] ++ [false]) from rfl, e, e, hdeg, h0]
    decide

end Homfly.LevelOneWitness
