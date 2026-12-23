import Canon.Published2.FrobeniusExtension.Coevaluation
import Canon.Published2.FrobeniusExtension.Evaluation

/-!
# The zigzag identities of a Frobenius extension

The evaluation `a ⊗ b ↦ E (a b)` and the coevaluation `1 ↦ ∑ x i ⊗ y i` of a Frobenius system
`(E, x, y)` satisfy the zigzag identities.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra Subfactor

universe w u

namespace Published2

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]

theorem evaluation_tmul (f : S →ₐ[k] A) (E : algBimod f f ⟶ regularBimod k S) (a b : A) :
    (evaluation f E).hom (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f b)) =
      E.hom (algBimod.equiv f f (a * b)) := by
  rw [evaluation, ModuleCat.hom_comp, LinearMap.comp_apply, extensionMul_tmul]

namespace FrobeniusSystem

variable {f : S →ₐ[k] A} (F : FrobeniusSystem f)

theorem coevaluation_apply (s : S) :
    F.coevaluation.hom (regularBimod.equiv k S s) =
      ∑ i, bimodTensor.tmul (algBimod.equiv f f (f s * F.x i)) (algBimod.equiv f f (F.y i)) :=
  rfl

/-- The first zigzag identity: `a ↦ ∑ E (a x i) y i` is the identity of `A`. -/
theorem zigzag_left :
    bimodTensor.map (𝟙 (algBimod f f)) F.coevaluation ≫
        (bimodTensor.assocIso (algBimod f f) (algBimod f f) (algBimod f f)).inv ≫
          bimodTensor.map (evaluation f F.hom) (𝟙 (algBimod f f)) =
      (bimodTensor.rightUnitorIso (algBimod f f)).hom ≫
        (bimodTensor.leftUnitorIso (algBimod f f)).inv := by
  rw [Iso.eq_comp_inv]
  refine bimodTensor.hom_ext fun a s => ?_
  obtain ⟨a, rfl⟩ := (algBimod.equiv f f).surjective a
  obtain ⟨s, rfl⟩ := (regularBimod.equiv k S).surjective s
  have h1 : (bimodTensor.map (𝟙 (algBimod f f)) F.coevaluation).hom
      (bimodTensor.tmul (algBimod.equiv f f a) (regularBimod.equiv k S s)) =
        ∑ i, bimodTensor.tmul (algBimod.equiv f f a) (bimodTensor.tmul
          (algBimod.equiv f f (f s * F.x i)) (algBimod.equiv f f (F.y i))) := by
    rw [bimodTensor.map_tmul, coevaluation_apply, ← bimodTensor.tmulₗ_apply, map_sum]
    rfl
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, h1, map_sum, map_sum, map_sum]
  have h2 (i : Fin F.n) : (bimodTensor.leftUnitorIso (algBimod f f)).hom.hom
      ((bimodTensor.map (evaluation f F.hom) (𝟙 (algBimod f f))).hom
        ((bimodTensor.assocIso (algBimod f f) (algBimod f f) (algBimod f f)).inv.hom
          (bimodTensor.tmul (algBimod.equiv f f a) (bimodTensor.tmul
            (algBimod.equiv f f (f s * F.x i)) (algBimod.equiv f f (F.y i)))))) =
      algBimod.equiv f f (f (F.E (a * f s * F.x i)) * F.y i) := by
    have h3 := bimodTensor.assocInv_tmul (algBimod f f) (algBimod f f) (algBimod f f)
      (algBimod.equiv f f a) (algBimod.equiv f f (f s * F.x i)) (algBimod.equiv f f (F.y i))
    have h4 := bimodTensor.leftUnitorHom_tmul (algBimod f f)
      (regularBimod.equiv k S (F.E (a * f s * F.x i))) (algBimod.equiv f f (F.y i))
    refine (congrArg _ (congrArg _ h3)).trans ?_
    rw [bimodTensor.map_tmul, evaluation_tmul, hom_equiv, ← mul_assoc]
    refine h4.trans ?_
    rw [AddEquiv.symm_apply_apply, algBimod.smul_equiv, unop_one, map_one, mul_one]
  simp only [h2]
  rw [← map_sum, F.sum_map_mul]
  refine Eq.trans ?_ (bimodTensor.rightUnitorHom_tmul (algBimod f f) (algBimod.equiv f f a)
    (regularBimod.equiv k S s)).symm
  rw [AddEquiv.symm_apply_apply, algBimod.smul_equiv, map_one, one_mul, unop_op]

/-- The second zigzag identity: `a ↦ ∑ x i E (y i a)` is the identity of `A`. -/
theorem zigzag_right :
    bimodTensor.map F.coevaluation (𝟙 (algBimod f f)) ≫
        (bimodTensor.assocIso (algBimod f f) (algBimod f f) (algBimod f f)).hom ≫
          bimodTensor.map (𝟙 (algBimod f f)) (evaluation f F.hom) =
      (bimodTensor.leftUnitorIso (algBimod f f)).hom ≫
        (bimodTensor.rightUnitorIso (algBimod f f)).inv := by
  rw [Iso.eq_comp_inv]
  refine bimodTensor.hom_ext fun s a => ?_
  obtain ⟨a, rfl⟩ := (algBimod.equiv f f).surjective a
  obtain ⟨s, rfl⟩ := (regularBimod.equiv k S).surjective s
  have h1 : (bimodTensor.map F.coevaluation (𝟙 (algBimod f f))).hom
      (bimodTensor.tmul (regularBimod.equiv k S s) (algBimod.equiv f f a)) =
        ∑ i, bimodTensor.tmul (bimodTensor.tmul (algBimod.equiv f f (f s * F.x i))
          (algBimod.equiv f f (F.y i))) (algBimod.equiv f f a) := by
    rw [bimodTensor.map_tmul, coevaluation_apply, ← bimodTensor.tmulₗ_apply, map_sum,
      LinearMap.sum_apply]
    rfl
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, h1, map_sum, map_sum, map_sum]
  have h2 (i : Fin F.n) : (bimodTensor.rightUnitorIso (algBimod f f)).hom.hom
      ((bimodTensor.map (𝟙 (algBimod f f)) (evaluation f F.hom)).hom
        ((bimodTensor.assocIso (algBimod f f) (algBimod f f) (algBimod f f)).hom.hom
          (bimodTensor.tmul (bimodTensor.tmul (algBimod.equiv f f (f s * F.x i))
            (algBimod.equiv f f (F.y i))) (algBimod.equiv f f a)))) =
      algBimod.equiv f f (f s * (F.x i * f (F.E (F.y i * a)))) := by
    have h3 := bimodTensor.assocHom_tmul (algBimod f f) (algBimod f f) (algBimod f f)
      (algBimod.equiv f f (f s * F.x i)) (algBimod.equiv f f (F.y i)) (algBimod.equiv f f a)
    have h4 := bimodTensor.rightUnitorHom_tmul (algBimod f f)
      (algBimod.equiv f f (f s * F.x i)) (regularBimod.equiv k S (F.E (F.y i * a)))
    refine (congrArg _ (congrArg _ h3)).trans ?_
    rw [bimodTensor.map_tmul, evaluation_tmul, hom_equiv]
    refine h4.trans ?_
    rw [AddEquiv.symm_apply_apply, algBimod.smul_equiv, unop_op, map_one, one_mul, mul_assoc]
  simp only [h2]
  rw [← map_sum, ← Finset.mul_sum, F.sum_mul_map]
  refine Eq.trans ?_ (bimodTensor.leftUnitorHom_tmul (algBimod f f) (regularBimod.equiv k S s)
    (algBimod.equiv f f a)).symm
  rw [AddEquiv.symm_apply_apply, algBimod.smul_equiv, unop_one, map_one, mul_one]

end FrobeniusSystem

end Published2
