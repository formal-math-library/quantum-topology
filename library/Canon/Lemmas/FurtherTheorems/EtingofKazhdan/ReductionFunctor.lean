/-
Linear functors between reductions of linear monoidal categories.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Reduction
import Canon.Lemmas.Quantization.OplaxComonoid
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear functors modulo a scalar

A linear functor induces a functor between the reductions modulo `h`.  It is oplax monoidal and
commutes with braidings if the given functor does.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Reduction.map`: the induced functor.
-/

noncomputable section

universe v₁ v₂ u₁ u₂ w

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace FurtherTheorems.EtingofKazhdan.Reduction

variable {R : Type w} [CommRing R] (h : R) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear R C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]
  (F : C ⥤ D) [F.Additive] [F.Linear R]

/-- The functor between reductions that is induced by a linear functor. -/
@[simps obj]
def map : Reduction h C ⥤ Reduction h D where
  obj X := ⟨F.obj X.of⟩
  map {X Y} f := Quotient.liftOn f (fun f : X.of ⟶ Y.of => red h (F.map f)) fun f g hfg => by
    obtain ⟨e, rfl⟩ := homMk_eq_iff.1 (Quotient.sound hfg)
    exact red_eq_iff.2 ⟨F.map e, by simp [F.map_add, F.map_smul]⟩
  map_id X := congrArg (red h) (F.map_id X.of)
  map_comp {X Y Z} := ind fun f => ind fun g => congrArg (red h) (F.map_comp f g)

instance : (map h F).Additive where
  map_add {X Y} := fun {f g} => by
    induction f using ind with | _ f
    induction g using ind with | _ g
    exact congrArg (red h) F.map_add

instance {k : Type*} [CommRing k] [Algebra k R] : (map h F).Linear k where
  map_smul {X Y} f a := by
    induction f using ind with | _ f
    exact congrArg (red h) (F.map_smul (algebraMap k R a) f)

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] [F.OplaxMonoidal]

instance : (map h F).OplaxMonoidal where
  η := red h (η F)
  δ X Y := red h (δ F X.of Y.of)
  δ_natural_left := ind fun f X => congrArg (red h) (δ_natural_left F f X.of)
  δ_natural_right X := ind fun f => congrArg (red h) (δ_natural_right F X.of f)
  oplax_associativity X Y Z := congrArg (red h) (associativity F X.of Y.of Z.of)
  oplax_left_unitality X := congrArg (red h) (left_unitality F X.of)
  oplax_right_unitality X := congrArg (red h) (right_unitality F X.of)

/-- The induced functor commutes with braidings if the given functor does. -/
theorem isBraidedOplax_map [BraidedCategory C] [BraidedCategory D]
    (hF : Quantization.IsBraidedOplax F) : Quantization.IsBraidedOplax (map h F) :=
  fun X Y => congrArg (red h) (hF X.of Y.of)

end FurtherTheorems.EtingofKazhdan.Reduction
