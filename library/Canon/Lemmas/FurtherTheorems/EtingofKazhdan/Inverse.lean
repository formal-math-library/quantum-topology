/-
The inverse of the functor of quasiclassical limits.
-/
import Canon.FurtherTheorems.LieQuantization
import Mathlib.CategoryTheory.Equivalence

/-!
# The inverse of the functor of quasiclassical limits

A functor from the category of QUE algebras to the category of Lie bialgebras over `k⟦h⟧` that is an
equivalence and reduces modulo `h` to the quasiclassical limit has an inverse which is a
quantisation.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_quantization_of_isEquivalence`: the inverse.
-/

noncomputable section

universe u v

open CategoryTheory
open FormalLinearMap (seriesComp seriesConst seriesTensor)
open FurtherTheorems.LieQuantization
open scoped TensorProduct

namespace FurtherTheorems.EtingofKazhdan

section ConstantTerm

variable {k : Type*} [CommRing k] {V W X V' W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W']

/-- The constant term of a composite. -/
theorem seriesComp_zero (g : ℕ → W →ₗ[k] X) (f : ℕ → V →ₗ[k] W) :
    seriesComp g f 0 = g 0 ∘ₗ f 0 := by
  simp [seriesComp]

/-- The constant term of a constant series. -/
theorem seriesConst_zero (f : V →ₗ[k] W) : seriesConst f 0 = f :=
  Pi.single_eq_same _ _

/-- The constant term of a tensor product. -/
theorem seriesTensor_zero (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') :
    seriesTensor f g 0 = TensorProduct.map (f 0) (g 0) := by
  simp [seriesTensor]

end ConstantTerm

variable {k : Type u} [Field k]

section Hom

variable {a b : FormalLieBialgCat.{u, v} k}

/-- The constant term of a morphism respects the constant terms of the brackets. -/
theorem hom_bracket_zero (f : a ⟶ b) (x y : a.carrier) :
    f.1 0 (a.bracket 0 x y) = b.bracket 0 (f.1 0 x) (f.1 0 y) := by
  have h := congrFun f.2.1 0
  rw [seriesComp_zero, seriesComp_zero, seriesTensor_zero] at h
  exact LinearMap.congr_fun h (x ⊗ₜ[k] y)

/-- The constant term of a morphism respects the constant terms of the cobrackets. -/
theorem hom_cobracket_zero (f : a ⟶ b) (x : a.carrier) :
    TensorProduct.map (f.1 0) (f.1 0) (a.cobracket 0 x) = b.cobracket 0 (f.1 0 x) := by
  have h := congrFun f.2.2 0
  rw [seriesComp_zero, seriesComp_zero, seriesTensor_zero] at h
  exact LinearMap.congr_fun h x

/-- The constant term of an isomorphism. -/
def constantEquiv (f : a ≅ b) : a.carrier ≃ₗ[k] b.carrier :=
  LinearEquiv.ofLinearMap (f.hom.1 0) (f.inv.1 0)
    ((seriesComp_zero _ _).symm.trans
      ((congrFun (congrArg Subtype.val f.inv_hom_id) 0).trans (seriesConst_zero _)))
    ((seriesComp_zero _ _).symm.trans
      ((congrFun (congrArg Subtype.val f.hom_inv_id) 0).trans (seriesConst_zero _)))

end Hom

/-- **The inverse of a functor of quasiclassical limits is a quantisation.** -/
theorem exists_quantization_of_isEquivalence (P : QUEAlgCat.{u, v} k ⥤ FormalLieBialgCat.{u, v} k)
    [P.IsEquivalence] (e : ∀ A : QUEAlgCat.{u, v} k, A.lie ≃ₗ[k] (P.obj A).carrier)
    (hbracket : ∀ (A : QUEAlgCat.{u, v} k) (x y : A.lie),
      e A ⁅x, y⁆ = (P.obj A).bracket 0 (e A x) (e A y))
    (hcobracket : ∀ A : QUEAlgCat.{u, v} k, A.str.IsQuantization
      (TensorProduct.map (e A).symm.toLinearMap (e A).symm.toLinearMap ∘ₗ
        (P.obj A).cobracket 0 ∘ₗ (e A).toLinearMap))
    (hmap : ∀ {A B : QUEAlgCat.{u, v} k} (F : A ⟶ B) (x : A.lie),
      F.1 0 (UniversalEnvelopingAlgebra.ι k x) =
        UniversalEnvelopingAlgebra.ι k ((e B).symm ((P.map F).1 0 (e A x)))) :
    ∃ Q : FormalLieBialgCat.{u, v} k ⥤ QUEAlgCat.{u, v} k,
      IsQuantizationFunctor (𝟭 (FormalLieBialgCat.{u, v} k)) Q ∧ Q.IsEquivalence ∧
        ∀ A : QUEAlgCat.{u, v} k, ∃ a : FormalLieBialgCat.{u, v} k, Nonempty (Q.obj a ≅ A) := by
  let s : ∀ c, c ≅ P.obj (P.inv.obj c) := fun c => (P.asEquivalence.counitIso.app c).symm
  let t : ∀ c, c.carrier ≃ₗ[k] (P.inv.obj c).lie := fun c =>
    (constantEquiv (s c)).trans (e (P.inv.obj c)).symm
  have ht : ∀ (c : FormalLieBialgCat.{u, v} k) (x : c.carrier),
      e (P.inv.obj c) (t c x) = (s c).hom.1 0 x := fun c x =>
    (e (P.inv.obj c)).apply_symm_apply _
  refine ⟨P.inv, ⟨t, fun c x y => ?_, fun c => ?_, fun c d f x => ?_⟩, inferInstance, fun A =>
    ⟨P.obj A, ⟨(P.asEquivalence.unitIso.app A).symm⟩⟩⟩
  · refine (e (P.inv.obj c)).injective ?_
    rw [hbracket, ht, ht, ht]
    exact hom_bracket_zero (s c).hom x y
  · convert hcobracket (P.inv.obj c) using 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (t c).surjective x
    have h : (t c).toLinearMap = (e (P.inv.obj c)).symm.toLinearMap ∘ₗ (s c).hom.1 0 := rfl
    change TensorProduct.map (t c).toLinearMap (t c).toLinearMap
        (c.cobracket 0 ((t c).symm (t c y))) =
      TensorProduct.map _ _ ((P.obj (P.inv.obj c)).cobracket 0 (e (P.inv.obj c) (t c y)))
    rw [(t c).symm_apply_apply, ht, h, TensorProduct.map_comp, ← hom_cobracket_zero]
    rfl
  · rw [hmap, ht]
    refine congrArg (fun z => UniversalEnvelopingAlgebra.ι k ((e (P.inv.obj d)).symm z)) ?_
    have h := congrFun (congrArg Subtype.val (P.asEquivalence.counitIso.inv.naturality f)) 0
    exact (LinearMap.congr_fun ((seriesComp_zero _ _).symm.trans
      (h.trans (seriesComp_zero _ _))) x).symm

end FurtherTheorems.EtingofKazhdan

end
