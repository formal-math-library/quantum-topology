/-
The tensor product of modules over two algebras is a relative Deligne–Kelly product over
vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.TensorCat.RelativeDeligneKelly
import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-!
# The tensor product of modules among finitely cocomplete targets

For finite-dimensional algebras `A` and `B` over a field the tensor product of modules is
universal among right exact bilinear functors into all linear categories with finite colimits,
semisimple or not, so the modules over `A ⊗ B` are the composite of those over `A` and over
`B` in `Alg₁(Cat_k)`.

* `HigherFusion.isRelativeDeligneKellyProduct_tensorBalanced`
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

namespace HigherFusion

open TensorCat TensorCat.FiniteModules

universe w

variable (k : Type w) [Field k] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] vectRightAction vectLeftAction

/-- The tensor product of modules over two finite-dimensional algebras, balanced over vector
spaces, is a relative Deligne–Kelly product. -/
theorem isRelativeDeligneKellyProduct_tensorBalanced :
    IsRelativeDeligneKellyProduct k (tensorBalanced k A B) := by
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  refine ⟨inferInstance, fun L _ _ _ _ => ?_⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' h
    obtain ⟨hadd, -, hcolim⟩ := G.property
    apply ObjectProperty.hom_ext
    exact natTrans_ext_of_whiskerLeft (tensorRingIso k A B)
      (congrArg (fun t => t.natTrans) h)
  · intro G G' η
    obtain ⟨θ, hθ⟩ := exists_natTrans_of_whiskerLeft k (tensorRingIso k A B)
      (AlgHom.id k (A ⊗[k] B)) Function.surjective_id
      (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
      (tensorFunctor_obj_map_mulRight_comp_iso k A B) G.property G'.property.1 η.natTrans
    exact ⟨ObjectProperty.homMk θ, BalancedFunctor.Hom.ext hθ⟩
  · intro F
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_functor_of_bilinear k (tensorRingIso k A B) AlgEquiv.refl
      (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
      (tensorFunctor_obj_map_mulRight_comp_iso k A B) F.isRightExactBilinear
    exact ⟨⟨G, hG⟩, ⟨BalancedFunctor.isoMk e fun m c n =>
      balancing_comm_of_natTrans (isRightExactBilinear_vectRightAction k A)
        (((tensorBalanced k A B).postcompFunctor L).obj ⟨G, hG⟩) F e.hom m c n⟩⟩

end HigherFusion
