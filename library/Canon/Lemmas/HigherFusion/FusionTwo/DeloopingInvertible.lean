import Canon.Lemmas.HigherFusion.FusionTwo.SuperWords
import Canon.Lemmas.ShortProofs.HigherFusion.InvertibleContext

/-!
# Deloopings are contexts of invertible bimodules

The delooping of a braided fusion category whose Müger centre is identified with `E`, with `E`
acting through the unit, is a context of invertible bimodules on one object without zero morphisms.

## Main results

* `HigherFusion.Delooping.invertibleContext`: deloopings are contexts.
* `HigherFusion.Delooping.not_isZero`: they have no zero morphisms.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] [RightRigidCategory C]

/-- No morphism of a delooping is zero. -/
theorem not_isZero {i j : Fin 1} (x : (grayCat k C).hom i j) : ¬ Limits.IsZero (𝟙 x) := by
  have := SignedWord.simple_unit k (C := C)
  exact Simple.not_isZero (𝟙_ (SignedWord C))

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {j : E ⥤ SignedWord C} [j.Braided] [j.Additive] [j.Linear k] [j.Full]
  [j.Faithful]

/-- The delooping of a braided fusion category whose transparent words are identified with `E` is a
context of invertible bimodules. -/
theorem invertibleContext (hj : j.essImage = mugerCenter (SignedWord C))
    (hj' : ∀ x, mugerCenter (SignedWord C) (j.obj x)) :
    ShortProofs.HigherFusion.InvertibleContext k
      ({ toGrayCat := grayCat k C
         central := centralFunctor j hj' } : CentralCat.{w, u} k (Fin 1) E) where
  isFiniteSemisimple _ _ _ _ := isFiniteSemisimple_signedWord k C
  hasAdjoints f := hasAdjoints k C f
  hasDuals := hasDuals k C
  isFusion i := isFusion_endUnit k C i
  mugerCenter_eq i := by
    refine ⟨inferInstanceAs (j ⋙ 𝟭 _).Full, inferInstanceAs (j ⋙ 𝟭 _).Faithful, ?_⟩
    ext z
    refine (congrFun hj z).to_iff.trans ?_
    exact ⟨fun hz f _ => hz f trivial, fun hz f _ => hz f trivial⟩
  detectedByUnit i y' y h H :=
    (H PUnit.unit (𝟙 y)).of_iso (eqToIso (Strict.comp_id h).symm)
  exists_not_isZero i j := ⟨⟨⟩, not_isZero (i := i) (j := j) _⟩

end HigherFusion.Delooping
