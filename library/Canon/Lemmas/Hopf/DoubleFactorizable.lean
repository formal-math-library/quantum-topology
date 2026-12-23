/-
The canonical R-matrix of the Drinfeld double of a finite-dimensional Hopf algebra is
factorizable.
-/
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Contraction

/-!
# The Drinfeld double is factorizable

Let `H` be a finite-dimensional Hopf algebra over a field `k`, and let
`R = ∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` be the canonical R-matrix of its Drinfeld double
`Hopf.DrinfeldDouble k H`. Then `R₂₁ R = ∑ (eⁱ ⊗ eⱼ) ⊗ (1 ⊗ eᵢ) (eʲ ⊗ 1)`, and the products
`(1 ⊗ eᵢ) (eʲ ⊗ 1)` form a basis of the double, so the Drinfeld–Reshetikhin map
`f ↦ (id ⊗ f) (R₂₁ R)` is bijective.

## Main results

* `Hopf.DrinfeldDouble.mulInrInl_bijective`: the map `h ⊗ f ↦ (1 ⊗ h) (f ⊗ 1)` from `H ⊗ H⋆` to
  the double is bijective.
* `Hopf.DrinfeldDouble.isFactorizable_rMatrix`: the canonical R-matrix is factorizable.
-/

open TensorProduct Coalgebra HopfAlgebra

noncomputable section

namespace Hopf

section Outer

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] (T : H →ₗ[k] H)

/-- `p ⊗ (a ⊗ c) ↦ ∑ (a₁ * T p ⊗ a₃ * S c) ⊗ a₂`. -/
private def unstraighten : H ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
  LinearMap.mul' k ((H ⊗[k] H) ⊗[k] H) ∘ₗ
    TensorProduct.map (comulOuter k H).toLinearMap
      ((TensorProduct.mk k (H ⊗[k] H) H).flip 1 ∘ₗ TensorProduct.map T (antipode k)) ∘ₗ
    (TensorProduct.leftComm k H H H).toLinearMap

private theorem unstraighten_tmul (p a c : H) :
    unstraighten T (p ⊗ₜ[k] (a ⊗ₜ[k] c)) =
      comulOuter k H a * ((T p ⊗ₜ[k] antipode k c) ⊗ₜ[k] 1) := by
  simp [unstraighten]

/-- `x ⊗ (y ⊗ z) ↦ (y * T x ⊗ 1) ⊗ z`. -/
private def collapse : H ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
  ((TensorProduct.mk k H H).flip 1 ∘ₗ LinearMap.mul' k H ∘ₗ
      (TensorProduct.comm k H H).toLinearMap ∘ₗ T.rTensor H).rTensor H ∘ₗ
    (TensorProduct.assoc k H H H).symm.toLinearMap

private theorem collapse_tmul (x y z : H) :
    collapse T (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = ((y * T x) ⊗ₜ[k] 1) ⊗ₜ[k] z := by
  simp [collapse]

private theorem unstraighten_tmul_comul (p q : H) :
    unstraighten T (p ⊗ₜ[k] comul q) = collapse T (p ⊗ₜ[k] comul q) := by
  have h1 := sum_comulOuter_mul_antipode (ℛ k q).index (ℛ k q).left (ℛ k q).right (ℛ k q).eq
  have h2 : ∀ l, comulOuter k H ((ℛ k q).left l) *
        ((T p ⊗ₜ[k] antipode k ((ℛ k q).right l)) ⊗ₜ[k] 1) =
      comulOuter k H ((ℛ k q).left l) * ((1 ⊗ₜ[k] antipode k ((ℛ k q).right l)) ⊗ₜ[k] 1) *
        ((T p ⊗ₜ[k] 1) ⊗ₜ[k] 1) := by
    intro l
    rw [mul_assoc]
    simp
  rw [← (ℛ k q).eq]
  simp only [tmul_sum, map_sum, unstraighten_tmul, collapse_tmul, h2]
  rw [← Finset.sum_mul, h1, Finset.sum_mul]
  simp

variable {T}

/-- `∑ (h₂ * T h₁ ⊗ h₄ * S h₅) ⊗ h₃ = (1 ⊗ 1) ⊗ h` for an inverse `T` of the antipode. -/
private theorem unstraighten_comul (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (h : H) :
    unstraighten T (comul.lTensor H (comul h)) = (1 ⊗ₜ[k] 1) ⊗ₜ[k] h := by
  have h1 : unstraighten T ∘ₗ comul.lTensor H = collapse T ∘ₗ comul.lTensor H :=
    TensorProduct.ext' fun p q => unstraighten_tmul_comul T p q
  have h2 : LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ T.rTensor H ∘ₗ
      comul = Algebra.linearMap k H ∘ₗ counit := by
    ext x
    have h4 := sum_mul_antipodeInv hT hT' _ _ _ (ℛ k x).eq
    simp only [LinearMap.comp_apply]
    rw [← (ℛ k x).eq]
    simpa [map_sum] using h4
  have h3 : collapse T ∘ₗ comul.lTensor H ∘ₗ comul =
      TensorProduct.mk k (H ⊗[k] H) H (1 ⊗ₜ[k] 1) := by
    unfold collapse
    rw [LinearMap.comp_assoc, coassoc_symm, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
    simp only [LinearMap.comp_assoc]
    rw [h2, ← LinearMap.comp_assoc, LinearMap.rTensor_comp]
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  calc unstraighten T (comul.lTensor H (comul h))
      = (collapse T ∘ₗ comul.lTensor H ∘ₗ comul) h := congr($h1 (comul h))
    _ = (1 ⊗ₜ[k] 1) ⊗ₜ[k] h := by rw [h3]; rfl

end Outer

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The multiplication map `h ⊗ f ↦ (1 ⊗ h) (f ⊗ 1)` from `H ⊗ H⋆` to the Drinfeld double. -/
def mulInrInl : H ⊗[k] Dual k H →ₗ[k] Carrier k H :=
  TensorProduct.lift ((LinearMap.mul k (Carrier k H)).compl₁₂ (inr k H) (inl k H))

@[simp]
theorem mulInrInl_tmul (h : H) (f : Dual k H) :
    mulInrInl k H (h ⊗ₜ[k] f) = inr k H h * inl k H f :=
  rfl

/-- Every element of the Drinfeld double is a sum of products `(1 ⊗ h) (f ⊗ 1)`. -/
theorem mulInrInl_surjective : Function.Surjective (mulInrInl k H) := by
  have hT := antipodeInv_antipode k H
  have hT' := antipode_antipodeInv k H
  have key : ∀ (f : Dual k H) (h : H),
      (f ⊗ₜ[k] h : Dual k H ⊗[k] H) ∈ LinearMap.range (mulInrInl k H) := by
    intro f h
    let Λ : H ⊗[k] (H ⊗[k] H) →ₗ[k] DrinfeldDouble k H :=
      LinearMap.applyₗ (f ⊗ₜ[k] (1 : H)) ∘ₗ (tripleAct k hT hT').toLinearMap ∘ₗ
        unstraighten (antipodeInv k H)
    have hΛ : ∀ X, Λ X = tripleAct k hT hT' (unstraighten (antipodeInv k H) X) (f ⊗ₜ[k] 1) :=
      fun X => rfl
    have h1 : Λ (Coalgebra.comul.lTensor H (Coalgebra.comul h)) = f ⊗ₜ[k] h := by
      rw [hΛ, unstraighten_comul hT hT', tripleAct_tmul_apply, ← Algebra.TensorProduct.one_def,
        map_one, mul_one]
      rfl
    have h2 : ∀ X, Λ X ∈ LinearMap.range (mulInrInl k H) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add X Y hX hY => rw [map_add]; exact add_mem hX hY
      | tmul p Y =>
        induction Y using TensorProduct.induction_on with
        | zero => rw [tmul_zero, map_zero]; exact zero_mem _
        | add X Y hX hY => rw [tmul_add, map_add]; exact add_mem hX hY
        | tmul a c =>
          refine ⟨a ⊗ₜ[k] biTranslate k hT hT'
            (antipodeInv k H p ⊗ₜ[k] HopfAlgebra.antipode k c) f, ?_⟩
          rw [mulInrInl_tmul, inr_mul_inl, hΛ, unstraighten_tmul, map_mul, Module.End.mul_apply,
            tripleAct_tmul_apply, mul_one]
    rw [← h1]
    exact h2 _
  have h3 : ∀ z : Dual k H ⊗[k] H, z ∈ LinearMap.range (mulInrInl k H) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul f h => exact key f h
  exact fun z => h3 z

/-- The products `(1 ⊗ h) (f ⊗ 1)` give a linear isomorphism from `H ⊗ H⋆` to the Drinfeld
double. -/
theorem mulInrInl_bijective : Function.Bijective (mulInrInl k H) := by
  have hfin : Module.finrank k (H ⊗[k] Dual k H) = Module.finrank k (DrinfeldDouble k H) := by
    change _ = Module.finrank k (Dual k H ⊗[k] H)
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, mul_comm]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
    (mulInrInl_surjective k H), mulInrInl_surjective k H⟩

/-- The Drinfeld double of a finite-dimensional Hopf algebra is factorizable: its canonical
R-matrix `R` is a universal R-matrix and the Drinfeld–Reshetikhin map `f ↦ (id ⊗ f) (R₂₁ R)`
is bijective. -/
theorem isFactorizable_rMatrix : IsFactorizable k (rMatrix k H) := by
  classical
  refine ⟨isUniversalRMatrix_rMatrix k H, ?_⟩
  have b := Module.finBasis k H
  let e : Module.Basis (Fin (Module.finrank k H)) k (Dual k H) :=
    b.dualBasis.map (Dual.linearEquiv k H).symm
  have he : ∀ i, e i = (Dual.linearEquiv k H).symm (b.coord i) := fun i => by simp [e]
  let B₁ : Module.Basis (Fin (Module.finrank k H) × Fin (Module.finrank k H)) k
      (DrinfeldDouble k H) := e.tensorProduct b
  let B₂ : Module.Basis (Fin (Module.finrank k H) × Fin (Module.finrank k H)) k
      (DrinfeldDouble k H) :=
    (b.tensorProduct e).map (LinearEquiv.ofBijective (mulInrInl k H) (mulInrInl_bijective k H))
  have hB₁ : ∀ i j, B₁ (i, j) = (e i ⊗ₜ[k] b j : Dual k H ⊗[k] H) := fun i j =>
    Module.Basis.tensorProduct_apply e b i j
  have hB₂ : ∀ i j, B₂ (i, j) = inr k H (b i) * inl k H (e j) := fun i j => by
    simp [B₂, Module.Basis.tensorProduct_apply]
  have hQ : TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (rMatrix k H) *
      rMatrix k H = ∑ x, B₁ x ⊗ₜ[k] B₂ x := by
    rw [rMatrix_eq_sum k H b]
    simp only [map_sum, TensorProduct.comm_tmul]
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, inl_mul_inr, hB₁, hB₂, he, he]
  change Function.Bijective (contractSnd k
    (TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (rMatrix k H) * rMatrix k H))
  rw [hQ]
  exact bijective_contractSnd_sum_basis B₁ B₂

end DrinfeldDouble

end Hopf
