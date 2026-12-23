/-
The tensor product of modules over two algebras is a Deligne–Kelly product.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.TensorCat.DeligneKelly
import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-!
# The tensor product of modules among finitely cocomplete targets, in two variables

* `HigherFusion.isDeligneKellyProduct_tensorFunctor`: for finite-dimensional algebras `A` and `B`
  the modules over `A ⊗ B` are the Deligne–Kelly product of the modules over `A` and over `B`.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

namespace HigherFusion

open TensorCat TensorCat.FiniteModules

universe w

variable (k : Type w) [Field k] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- The tensor product of modules over two finite-dimensional algebras is a Deligne–Kelly
product, semisimple or not. -/
theorem isDeligneKellyProduct_tensorFunctor :
    IsDeligneKellyProduct k (tensorFunctor k (A := A) (B := B)) := by
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  refine ⟨inferInstance, isRightExactBilinear_tensorFunctor k, fun L _ _ _ _ => ?_⟩
  let R := restrictRex k L (tensorFunctor k (A := A) (B := B))
    (isRightExactBilinear_tensorFunctor k)
  have : R.IsEquivalence := by
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro G G' θ θ' h
      obtain ⟨hadd, -, hcolim⟩ := G.property
      apply ObjectProperty.hom_ext
      exact natTrans_ext_of_whiskerLeft (tensorRingIso k A B) (congrArg (fun t => t.hom) h)
    · intro G G' η
      obtain ⟨θ, hθ⟩ := exists_natTrans_of_whiskerLeft k (tensorRingIso k A B)
        (AlgHom.id k (A ⊗[k] B)) Function.surjective_id
        (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
        (tensorFunctor_obj_map_mulRight_comp_iso k A B) G.property G'.property.1 η.hom
      exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ⟩
    · intro F
      obtain ⟨G, hG, ⟨e⟩⟩ := exists_functor_of_bilinear k (tensorRingIso k A B) AlgEquiv.refl
        (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
        (tensorFunctor_obj_map_mulRight_comp_iso k A B) F.property
      exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩
  exact inferInstanceAs R.asEquivalence.core.functor.IsEquivalence

end HigherFusion
