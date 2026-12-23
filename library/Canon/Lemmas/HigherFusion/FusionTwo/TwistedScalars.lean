/-
Drinfeld centres of linear monoidal bicategories with scalars acting through an endomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentreHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Scalars acting through an endomorphism of the field

A linear monoidal bicategory over a field `K` is linear also over a field `k`, whose scalars act
through a finite homomorphism `k → K`.  For an endomorphism of `k` which is not onto, the result has
the same Drinfeld centres as before, but they are not linear over `k`.

## Main results

* `HigherFusion.isLinear_linearCompHom`: the result is linear.
* `HigherFusion.surjective_of_isDrinfeldCentre`: when the endomorphism is onto.
* `HigherFusion.isLinear_frobenius`, `HigherFusion.not_isLinear_frobenius`: the 2-vector spaces over
  the rational functions in characteristic `2`, with the Frobenius map.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ v u

open CategoryTheory Bicategory FurtherProofs.EmergentFermions

namespace HigherFusion

/-- The linear structure with scalars acting through a homomorphism of rings. -/
abbrev linearCompHom {R S : Type*} [Semiring R] [Semiring S] (σ : R →+* S) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear S C] : Linear R C where
  homModule f g := Module.compHom (f ⟶ g) σ
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (σ r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (σ r) g

/-- A linear monoidal bicategory is linear also with scalars acting through a finite homomorphism
of fields. -/
theorem isLinear_linearCompHom {k K : Type*} [Field k] [Field K] {σ : k →+* K} {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear K (a ⟶ b)]
    {M : MonoidalBicategory B} (hσ : σ.Finite) (hM : M.IsLinear K) :
    letI := fun a b : B => linearCompHom σ (a ⟶ b)
    M.IsLinear k := by
  let _ := fun a b : B => linearCompHom σ (a ⟶ b)
  exact
    { homFinite := fun a b => ⟨fun f g => by
        let _ := σ.toAlgebra
        have := (hM.homFinite a b).finiteDimensional_hom f g
        have : IsScalarTower k K (f ⟶ g) := ⟨fun r s η => mul_smul (σ r) s η⟩
        have : Module.Finite k K := hσ
        exact Module.Finite.trans K (f ⟶ g)⟩
      whiskerLeft_add := hM.whiskerLeft_add
      whiskerLeft_smul := fun f _ _ r η => hM.whiskerLeft_smul f (σ r) η
      add_whiskerRight := hM.add_whiskerRight
      smul_whiskerRight := fun r η h => hM.smul_whiskerRight (σ r) η h
      map₂_add_smul_right := fun η θ θ' c => hM.map₂_add_smul_right η θ θ' (σ c)
      map₂_add_smul_left := fun η η' θ c => hM.map₂_add_smul_left η η' θ (σ c) }

/-- When the homomorphism of a Drinfeld centre turns the scalars on some 1-morphism by `σ`, then
`σ` is onto. -/
theorem surjective_of_isDrinfeldCentre {k : Type*} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
    {Z : Type u₂} [Bicategory.{w₂, v₂} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
    [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors} (hC : MC.IsLinear k) {K : CentralHomomorphism Br MC}
    (hK : K.IsDrinfeldCentre) {a b : Z} (f : a ⟶ b) (hf : ∀ η : f ⟶ f, ∃ r : k, η = r • 𝟙 f)
    (h0 : 𝟙 f ≠ 0) {σ : k →+* k} (hσ : ∀ r : k, K.map₂ (r • 𝟙 f) = σ r • 𝟙 (K.map f)) :
    Function.Surjective σ := fun s => by
  have := hK.isEquivalence_lift a b
  have hs := cellCompatible_add_smul hC (cellCompatible_zero hC) (K.cell_map₂ (𝟙 f)) s
  rw [K.map₂_id, zero_add] at hs
  obtain ⟨η, hη⟩ := (K.lift a b).map_surjective (X := f) (Y := f) ⟨s • 𝟙 (K.map f), hs⟩
  obtain ⟨r, rfl⟩ := hf η
  have hr : σ r • 𝟙 (K.map f) = s • 𝟙 (K.map f) := (hσ r).symm.trans (congrArg Subtype.val hη)
  refine ⟨r, smul_left_injective k (fun h => h0 ?_) hr⟩
  have h₁ : K.map₂ (𝟙 f) = K.map₂ ((0 : k) • 𝟙 f) := by
    rw [hσ, map_zero, zero_smul, K.map₂_id, h]
  rw [(K.lift a b).map_injective (Subtype.ext h₁), zero_smul]

section Frobenius

open GradedTwoVect

/-- The rational functions over the field with two elements. -/
abbrev RatTwo := RatFunc (ZMod 2)

/-- The variable is not the square of a rational function. -/
theorem not_surjective_frobenius : ¬ Function.Surjective (frobenius RatTwo 2) := fun h => by
  obtain ⟨f, hf⟩ := h RatFunc.X
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← hf, map_zero])
  have h₁ := congrArg RatFunc.intDegree hf
  rw [frobenius_def, pow_two, RatFunc.intDegree_mul hf0 hf0, RatFunc.intDegree_X] at h₁
  omega

/-- Every rational function is a combination of `1` and the variable with squares as
coefficients. -/
theorem finite_frobenius : (frobenius RatTwo 2).Finite := by
  let M : Module RatTwo RatTwo := (frobenius RatTwo 2).toAlgebra.toModule
  let N : @Submodule RatTwo RatTwo _ _ M := @Submodule.span _ _ _ _ M {1, RatFunc.X}
  have hsmul (r : RatTwo) {x : RatTwo} (hx : x ∈ N) : r ^ 2 * x ∈ N :=
    @Submodule.smul_mem _ _ _ _ M N x r hx
  have h1 : 1 ∈ N := @Submodule.subset_span _ _ _ _ M _ _ (Set.mem_insert _ _)
  have hX : RatFunc.X ∈ N := @Submodule.subset_span _ _ _ _ M _ _ (Set.mem_insert_of_mem _ rfl)
  have hp (p : Polynomial (ZMod 2)) : algebraMap _ RatTwo p ∈ N := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact @Submodule.add_mem _ _ _ _ M N _ _ hp hq
    | monomial n a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · rw [map_zero, map_zero]
        exact @Submodule.zero_mem _ _ _ _ M N
      · rw [← Polynomial.X_pow_eq_monomial, map_pow, RatFunc.algebraMap_X]
        obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
        · rw [pow_mul', ← mul_one (_ ^ 2)]
          exact hsmul _ h1
        · rw [pow_succ, pow_mul']
          exact hsmul _ hX
  have htop : N = ⊤ := by
    refine (@eq_top_iff _ _ _ N).2 fun f _ => ?_
    have h := hsmul (algebraMap _ _ f.denom)⁻¹ (hp (f.num * f.denom))
    have h0 : algebraMap _ RatTwo f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    rwa [map_mul, show (algebraMap _ RatTwo f.denom)⁻¹ ^ 2 *
      (algebraMap _ _ f.num * algebraMap _ _ f.denom) =
        algebraMap _ _ f.num / algebraMap _ _ f.denom by field_simp, f.num_div_denom] at h
  exact ⟨htop ▸ @Submodule.fg_span _ _ _ _ M _ (Set.toFinite _)⟩

/-- The 2-vector spaces over the rational functions are linear also with scalars acting through the
Frobenius map. -/
theorem isLinear_frobenius :
    @MonoidalBicategory.IsLinear (GradedTwoVect RatTwo PUnit.{1}) _ RatTwo _ _
      (fun a b => linearCompHom (frobenius RatTwo 2) (a ⟶ b)) (untwisted RatTwo PUnit.{1}) :=
  isLinear_linearCompHom finite_frobenius (monoidal_isLinear _ _)

/-- **The 2-vector spaces over the rational functions are not the linear Drinfeld centre of
themselves with scalars acting through the Frobenius map.** -/
theorem not_isLinear_frobenius {K : CentralHomomorphism (braided RatTwo PUnit.{1})
      (untwisted RatTwo PUnit.{1})} (hK : K.IsDrinfeldCentre) :
    ¬ @Pseudofunctor.IsLinear RatTwo _ (GradedTwoVect RatTwo PUnit.{1}) _
      (GradedTwoVect RatTwo PUnit.{1}) _ _ _ _
      (fun a b => linearCompHom (frobenius RatTwo 2) (a ⟶ b)) K.toPseudofunctor := fun hl => by
  let f := 𝟙 (unitObj RatTwo PUnit.{1})
  refine not_surjective_frobenius (surjective_of_isDrinfeldCentre (monoidal_isLinear _ _) hK f
    (fun η => ⟨η.mat () (), hom₂_ext fun ⟨⟩ ⟨⟩ => ?_⟩) (fun h => ?_) fun r =>
      ((hl.linear _ _).map_smul (𝟙 f) r).trans (congrArg (frobenius RatTwo 2 r • ·) (K.map₂_id f)))
  · rw [smul_mat, id_mat, if_pos rfl, mul_one]
  · exact one_ne_zero ((if_pos rfl).symm.trans (congrArg (fun η : f ⟶ f => η.mat () ()) h))

end Frobenius

end HigherFusion
