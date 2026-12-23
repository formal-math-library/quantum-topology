/-
Commutation relations in the Drinfeld double and its group-like elements: the relations between
the linear forms and the algebra, products with group-like elements, the antipode on the two
factors, and the double of a group algebra.
-/
import Canon.Lemmas.Hopf.DoubleHopf
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Commutation relations and group-like elements in the Drinfeld double

Let `H` be a Hopf algebra whose antipode `S` has an inverse `T`, with the product
`Hopf.doubleMul` and the antipode `Hopf.doubleAntipode` of the Drinfeld double on `H⋆ ⊗ H`.

The product is determined by the straightening relation
`(1 ⊗ h) (f ⊗ 1) = ∑ f (T h₃ * · * h₁) ⊗ h₂` of `Hopf.doubleMul_one_tmul_tmul_one`. The first
part of this file proves the two other forms of this relation in Etingof, Gelaki, Nikshych and
Ostrik, *Tensor categories*, Section 7.14, where the forms carry the opposite coproduct:
relation (7.46), `f h = ⟨f₁, S⁻¹ h₁⟩ ⟨f₃, h₃⟩ h₂ f₂`, which reads
`f ⊗ h = ∑ (1 ⊗ h₂) (f (h₃ * · * T h₁) ⊗ 1)`, and the first relation of Exercise 7.14.7,
`⟨f₂, S⁻¹ h₂⟩ f₁ h₁ = ⟨f₁, S⁻¹ h₁⟩ h₂ f₂`, which reads
`∑ f (T h₂ * ·) ⊗ h₁ = ∑ (1 ⊗ h₂) (f (· * T h₁) ⊗ 1)`.

For a group-like element `h` of `H` the products with `1 ⊗ h` take a closed form: `h` acts on
the linear forms by conjugation, `(1 ⊗ h) (f ⊗ 1) = f (h⁻¹ * · * h) ⊗ h`, where
`h⁻¹ = S h = T h`. For the algebra of a group `G` this gives the familiar relations of the
double of `G`.

## Main results

* `Hopf.tmul_eq_sum_doubleMul_translate`: relation (7.46),
  `f ⊗ h = ∑ (1 ⊗ h₂) (f (h₃ * · * T h₁) ⊗ 1)`.
* `Hopf.sum_translate_tmul_eq_sum_doubleMul_translate`:
  `∑ f (T h₂ * ·) ⊗ h₁ = ∑ (1 ⊗ h₂) (f (· * T h₁) ⊗ 1)`.
* `Hopf.sum_comulOuter_mul_antipodeInv`, `Hopf.sum_comulOuter_mul_antipodeInv_antipode`: the
  identities `∑ (h₂ * T h₁ ⊗ h₄) ⊗ h₃ = ∑ (1 ⊗ h₂) ⊗ h₁` and
  `∑ (h₂ * T h₁ ⊗ h₄ * S h₅) ⊗ h₃ = (1 ⊗ 1) ⊗ h` in `(H ⊗ H) ⊗ H` behind them.
* `Hopf.antipodeInv_of_isGroupLikeElem`: `T h = S h` for a group-like `h`.
* `Hopf.doubleMul_tmul_tmul_of_isGroupLikeElem`:
  `(f ⊗ h) (g ⊗ x) = f * g (T h * · * h) ⊗ h * x` for a group-like `h`.
* `Hopf.doubleAntipode_one_tmul`, `Hopf.doubleAntipode_tmul_one`: the antipode of the double on
  `1 ⊗ h` and on `f ⊗ 1`.
* `Hopf.doubleMul_one_tmul_single_tmul_one`, `Hopf.translate_single_apply_single`: in the double
  of a group algebra, `(1 ⊗ g) (f ⊗ 1) = f (g⁻¹ * · * g) ⊗ g`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

section Commutation

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

/-- `a ⊗ b ↦ b * T a`. -/
private def mulInv (T : H →ₗ[k] H) : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ T.rTensor H

private theorem mulInv_tmul (a b : H) : mulInv T (a ⊗ₜ[k] b) = b * T a :=
  rfl

include hT hT' in
private theorem mulInv_comp_comul :
    mulInv T ∘ₗ comul = Algebra.linearMap k H ∘ₗ counit := by
  ext x
  have h := sum_mul_antipodeInv hT hT' (ℛ k x).index (ℛ k x).left (ℛ k x).right (ℛ k x).eq
  rw [LinearMap.comp_apply, ← (ℛ k x).eq, map_sum]
  simpa [mulInv_tmul] using h

/-- `x ⊗ (y ⊗ z) ↦ (x ⊗ z) ⊗ y`. -/
private def outer : H ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
  (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.lTensor H

private theorem outer_tmul (x y z : H) :
    outer (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (x ⊗ₜ[k] z) ⊗ₜ[k] y :=
  rfl

private theorem comulOuter_eq_outer (b : H) :
    comulOuter k H b = outer (comul.lTensor H (comul b)) :=
  rfl

private theorem outer_mul (a : H) (X : H ⊗[k] (H ⊗[k] H)) :
    outer X * ((T a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) =
      outer ((mulInv T).rTensor (H ⊗[k] H)
        ((TensorProduct.assoc k H H (H ⊗[k] H)).symm (a ⊗ₜ[k] X))) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp only [map_add, add_mul, hX, hY, tmul_add]
  | tmul x Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, add_mul, hX, hY, tmul_add]
    | tmul y z =>
      simp [outer_tmul, mulInv_tmul]

include hT hT' in
private theorem rTensor_mulInv_comul (x : H) :
    (mulInv T).rTensor (H ⊗[k] H) ((TensorProduct.assoc k H H (H ⊗[k] H)).symm
      ((comul.lTensor H ∘ₗ comul).lTensor H (comul x))) = (1 : H) ⊗ₜ[k] comul x := by
  have e1 : (mulInv T).rTensor (H ⊗[k] H) ∘ₗ
      (TensorProduct.assoc k H H (H ⊗[k] H)).symm.toLinearMap ∘ₗ
      (comul.lTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
        TensorProduct.map (mulInv T) comul := by
    ext p q r
    simp
  have e2 : TensorProduct.map (mulInv T) comul ∘ₗ comul.rTensor H =
      comul.lTensor H ∘ₗ (mulInv T ∘ₗ comul).rTensor H := by
    ext p q
    simp
  have h1 : (comul.lTensor H ∘ₗ comul).lTensor H (comul x) =
      (comul.lTensor H).lTensor H
        ((TensorProduct.assoc k H H H) (comul.rTensor H (comul x))) := by
    rw [Coalgebra.coassoc_apply, LinearMap.lTensor_comp]
    rfl
  rw [h1]
  have h2 := congr($e1 (comul.rTensor H (comul x)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
  rw [h2]
  have h3 := congr($e2 (comul x))
  simp only [LinearMap.comp_apply] at h3
  rw [h3, mulInv_comp_comul hT hT']
  have h4 := congr($(Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) x)
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h4
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h4]
  simp

/-- `a ⊗ b ↦ ∑ (b₁ * T a ⊗ b₃) ⊗ b₂`. -/
private def outerMulInv (T : H →ₗ[k] H) : H ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
  outer ∘ₗ (mulInv T).rTensor (H ⊗[k] H) ∘ₗ
    (TensorProduct.assoc k H H (H ⊗[k] H)).symm.toLinearMap ∘ₗ
    (comul.lTensor H ∘ₗ comul).lTensor H

private theorem outerMulInv_tmul (a b : H) :
    outerMulInv T (a ⊗ₜ[k] b) =
      comulOuter k H b * ((T a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
  rw [comulOuter_eq_outer, outer_mul]
  rfl

include hT hT' in
private theorem outerMulInv_comul (x : H) :
    outerMulInv T (comul x) = outer ((1 : H) ⊗ₜ[k] comul x) := by
  simp only [outerMulInv, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [rTensor_mulInv_comul hT hT']

include hT hT' in
/-- `∑ (h₂ * T h₁ ⊗ h₄) ⊗ h₃ = ∑ (1 ⊗ h₂) ⊗ h₁`, for a decomposition `∑ aᵢ ⊗ bᵢ` of the coproduct
of `h`. -/
theorem sum_comulOuter_mul_antipodeInv {h : H} {ι : Type*} (s : Finset ι) (a b : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul h) :
    ∑ i ∈ s, comulOuter k H (b i) * ((T (a i) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) =
      ∑ i ∈ s, ((1 : H) ⊗ₜ[k] b i) ⊗ₜ[k] a i := by
  simp only [← outerMulInv_tmul]
  rw [← map_sum, hs, outerMulInv_comul hT hT', ← hs]
  simp [outer_tmul, tmul_sum]

include hT hT' in
/-- `∑ (h₂ * T h₁ ⊗ h₄ * S h₅) ⊗ h₃ = (1 ⊗ 1) ⊗ h`, for a decomposition `∑ aᵢ ⊗ (bᵢ ⊗ cᵢ)` of
the iterated coproduct `∑ h₁ ⊗ (h₂ ⊗ h₃)` of `h`. -/
theorem sum_comulOuter_mul_antipodeInv_antipode {h : H} {ι : Type*} (s : Finset ι)
    (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) = comul.lTensor H (comul h)) :
    ∑ i ∈ s, comulOuter k H (b i) * ((T (a i) ⊗ₜ[k] antipode k (c i)) ⊗ₜ[k] (1 : H)) =
      ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] h := by
  let G : H →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
    (TensorProduct.mk k (H ⊗[k] H) H).flip 1 ∘ₗ TensorProduct.mk k H H 1 ∘ₗ antipode k
  have hG : ∀ x, G x = ((1 : H) ⊗ₜ[k] antipode k x) ⊗ₜ[k] (1 : H) := fun x => rfl
  have h1 : ∀ i, comulOuter k H (b i) * ((T (a i) ⊗ₜ[k] antipode k (c i)) ⊗ₜ[k] (1 : H)) =
      (LinearMap.mul' k _ ∘ₗ TensorProduct.map (outerMulInv T) G ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap) (a i ⊗ₜ[k] (b i ⊗ₜ[k] c i)) :=
    fun i => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, outerMulInv_tmul, hG, mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  simp only [h1]
  rw [← map_sum, hs, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coassoc_symm_apply, LinearMap.map_rTensor]
  have h2 : outerMulInv T ∘ₗ comul =
      (outer ∘ₗ TensorProduct.mk k H (H ⊗[k] H) 1) ∘ₗ comul := by
    ext x
    exact outerMulInv_comul hT hT' x
  have h3 : LinearMap.mul' k _ ∘ₗ
      TensorProduct.map (outer ∘ₗ TensorProduct.mk k H (H ⊗[k] H) 1) G ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap =
        outer ∘ₗ TensorProduct.mk k H (H ⊗[k] H) 1 ∘ₗ
          (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H := by
    ext p q r
    simp [outer_tmul, hG]
  rw [h2, ← LinearMap.map_rTensor, ← coassoc_symm_apply]
  have h4 := congr($h3 (comul.lTensor H (comul h)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h4
  rw [h4, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, mul_antipode_lTensor_comul,
    LinearMap.lTensor_comp_apply, lTensor_counit_comul]
  simp [outer_tmul]

/-- The commutation relation of the Drinfeld double in the first form of Exercise 7.14.7 of
Etingof, Gelaki, Nikshych and Ostrik,
`⟨f₂, S⁻¹ h₂⟩ f₁ h₁ = ⟨f₁, S⁻¹ h₁⟩ h₂ f₂`, for a decomposition `∑ aᵢ ⊗ bᵢ` of the coproduct
of `h`: `∑ f (T bᵢ * ·) ⊗ aᵢ = ∑ (1 ⊗ bᵢ) (f (· * T aᵢ) ⊗ 1)`. -/
theorem sum_translate_tmul_eq_sum_doubleMul_translate (f : Dual k H) {h : H} {ι : Type*}
    (s : Finset ι) (a b : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul h) :
    ∑ i ∈ s, translate k (T (b i)) 1 f ⊗ₜ[k] a i =
      ∑ i ∈ s, doubleMul k hT hT' (1 ⊗ₜ[k] b i) (translate k 1 (T (a i)) f ⊗ₜ[k] 1) := by
  have h1 : ∀ i, doubleMul k hT hT' (1 ⊗ₜ[k] b i) (translate k 1 (T (a i)) f ⊗ₜ[k] 1) =
      tripleAct k hT hT' (comulOuter k H (b i) * ((T (a i) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)))
        (f ⊗ₜ[k] 1) := fun i => by
    rw [doubleMul_one_tmul, doubleRight_apply, map_mul, Module.End.mul_apply,
      tripleAct_tmul_apply, biTranslate_tmul, antipodeInv_one hT, mul_one]
  simp only [h1]
  rw [← LinearMap.sum_apply, ← map_sum, sum_comulOuter_mul_antipodeInv hT hT' s a b hs]
  simp only [map_sum, LinearMap.sum_apply, tripleAct_tmul_apply, biTranslate_tmul, mul_one]

/-- The defining relation (7.46) of the Drinfeld double in Etingof, Gelaki, Nikshych and Ostrik,
`f h = ⟨f₁, S⁻¹ h₁⟩ ⟨f₃, h₃⟩ h₂ f₂`, for a decomposition `∑ aᵢ ⊗ (bᵢ ⊗ cᵢ)` of the iterated
coproduct `∑ h₁ ⊗ (h₂ ⊗ h₃)` of `h`: `f ⊗ h = ∑ (1 ⊗ bᵢ) (f (cᵢ * · * T aᵢ) ⊗ 1)`. -/
theorem tmul_eq_sum_doubleMul_translate (f : Dual k H) {h : H} {ι : Type*} (s : Finset ι)
    (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) = comul.lTensor H (comul h)) :
    f ⊗ₜ[k] h =
      ∑ i ∈ s, doubleMul k hT hT' (1 ⊗ₜ[k] b i) (translate k (c i) (T (a i)) f ⊗ₜ[k] 1) := by
  have h1 : ∀ i, doubleMul k hT hT' (1 ⊗ₜ[k] b i) (translate k (c i) (T (a i)) f ⊗ₜ[k] 1) =
      tripleAct k hT hT'
        (comulOuter k H (b i) * ((T (a i) ⊗ₜ[k] antipode k (c i)) ⊗ₜ[k] (1 : H)))
        (f ⊗ₜ[k] 1) := fun i => by
    rw [doubleMul_one_tmul, doubleRight_apply, map_mul, Module.End.mul_apply,
      tripleAct_tmul_apply, biTranslate_tmul, hT, mul_one]
  simp only [h1]
  rw [← LinearMap.sum_apply, ← map_sum,
    sum_comulOuter_mul_antipodeInv_antipode hT hT' s a b c hs, tripleAct_tmul_apply,
    ← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply, mul_one]

end Commutation

section GroupLike

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  {T : H →ₗ[k] H} (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

include hT in
/-- An inverse of the antipode agrees with the antipode on group-like elements. -/
theorem antipodeInv_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h) :
    T h = antipode k h := by
  rw [← hT (antipode k h), hh.antipode_antipode]

/-- The product of the Drinfeld double with a group-like element `h` in the first factor:
`(f ⊗ h) (g ⊗ x) = f * g (T h * · * h) ⊗ h * x`. -/
theorem doubleMul_tmul_tmul_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h)
    (f g : Dual k H) (x : H) :
    doubleMul k hT hT' (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      (f * translate k (T h) h g) ⊗ₜ[k] (h * x) := by
  rw [doubleMul_tmul_tmul hT hT' f g h x (Finset.univ : Finset Unit) (fun _ => h) (fun _ => h)
    (fun _ => h) (by simp [hh.comul_eq_tmul_self])]
  simp

/-- The straightening relation of the Drinfeld double for a group-like element `h`:
`(1 ⊗ h) (f ⊗ 1) = f (T h * · * h) ⊗ h`. -/
theorem doubleMul_one_tmul_tmul_one_of_isGroupLikeElem {h : H} (hh : IsGroupLikeElem k h)
    (f : Dual k H) :
    doubleMul k hT hT' (1 ⊗ₜ[k] h) (f ⊗ₜ[k] 1) = translate k (T h) h f ⊗ₜ[k] h := by
  rw [doubleMul_tmul_tmul_of_isGroupLikeElem hT hT' hh, one_mul, mul_one]

/-- The antipode of the Drinfeld double on the elements of `H`: `S (1 ⊗ h) = 1 ⊗ S h`. -/
theorem doubleAntipode_one_tmul (h : H) :
    doubleAntipode k hT hT' ((1 : Dual k H) ⊗ₜ[k] h) = 1 ⊗ₜ[k] antipode k h := by
  have h1 : dualPrecomp k T (1 : Dual k H) = 1 := by
    ext y
    rw [dualPrecomp_apply, Dual.one_apply, Dual.one_apply, counit_antipodeInv hT']
  rw [doubleAntipode_tmul, h1, doubleMul_apply_one_tmul_one]

/-- The antipode of the Drinfeld double on the linear forms: `S (f ⊗ 1) = f ∘ T ⊗ 1`. -/
theorem doubleAntipode_tmul_one (f : Dual k H) :
    doubleAntipode k hT hT' (f ⊗ₜ[k] (1 : H)) = dualPrecomp k T f ⊗ₜ[k] 1 := by
  rw [doubleAntipode_tmul, antipode_one, doubleMul_one_tmul_one, Module.End.one_apply]

end GroupLike

section Group

variable {k G : Type*} [CommSemiring k] [Group G]
  {T : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G} (hT : ∀ x, T (antipode k x) = x)
  (hT' : ∀ x, antipode k (T x) = x)

include hT in
/-- An inverse of the antipode of a group algebra sends a group element to its inverse. -/
theorem antipodeInv_single_one (g : G) :
    T (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [antipodeInv_of_isGroupLikeElem hT (MonoidAlgebra.isGroupLikeElem_single_one g),
    MonoidAlgebra.antipode_single, antipode_one]

/-- In the Drinfeld double of a group algebra a group element acts on the linear forms by
conjugation: `(1 ⊗ g) (f ⊗ 1) = f (g⁻¹ * · * g) ⊗ g`. -/
theorem doubleMul_one_tmul_single_tmul_one (g : G) (f : Dual k (MonoidAlgebra k G)) :
    doubleMul k hT hT' (1 ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) (f ⊗ₜ[k] 1) =
      translate k (MonoidAlgebra.single g⁻¹ (1 : k)) (MonoidAlgebra.single g 1) f ⊗ₜ[k]
        MonoidAlgebra.single g (1 : k) := by
  rw [doubleMul_one_tmul_tmul_one_of_isGroupLikeElem hT hT'
    (MonoidAlgebra.isGroupLikeElem_single_one g), antipodeInv_single_one hT]

/-- The conjugate of a linear form on a group algebra by a group element, on a group element:
it is the value at the conjugate element. -/
theorem translate_single_apply_single (g x : G) (f : Dual k (MonoidAlgebra k G)) :
    translate k (MonoidAlgebra.single g⁻¹ (1 : k)) (MonoidAlgebra.single g 1) f
        (MonoidAlgebra.single x 1) = f (MonoidAlgebra.single (g⁻¹ * x * g) 1) := by
  rw [translate_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    one_mul]

end Group

end Hopf
