/-
Representations of the Drinfeld double as compatible pairs of representations of a Hopf algebra
and of its dual.
-/
import Canon.Lemmas.Hopf.DoubleInduction

/-!
# Representations of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field `k` and let `A` be a `k`-algebra. An
algebra map out of the Drinfeld double `D(H)` is the same thing as a pair of algebra maps `ρ` on
`H` and `φ` on the linear forms that satisfies the commutation relation in its symmetric form
`∑ ρ h₁ * φ (f (h₂ * ·)) = ∑ φ (f (· * h₁)) * ρ h₂`. No inverse of the antipode occurs in this
form, which is the one that the half-braidings of the category of representations produce.

## Main definitions

* `Hopf.DrinfeldDouble.inrAlgHom`, `Hopf.DrinfeldDouble.inlAlgHom`: the two subalgebras.
* `Hopf.DrinfeldDouble.Crossed ρ φ`: the symmetric commutation relation.
* `Hopf.DrinfeldDouble.liftAlgHom`: the algebra map out of the double given by such a pair.

## Main results

* `Hopf.DrinfeldDouble.crossed_comp`: the restrictions of an algebra map satisfy the relation.
* `Hopf.DrinfeldDouble.algHom_ext'`: an algebra map is determined by its two restrictions.
-/

open TensorProduct Coalgebra HopfAlgebra

noncomputable section

namespace Hopf

namespace DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The inclusion of `H` into its Drinfeld double as a map of algebras. -/
def inrAlgHom : H →ₐ[k] DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inr k H) (inr_one k H) fun h x => (inr_mul_inr k H h x).symm

variable (k H) in
/-- The inclusion of the linear forms into the Drinfeld double as a map of algebras. -/
def inlAlgHom : Dual k H →ₐ[k] DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inl k H) (inl_one k H) fun f g => (inl_mul_inl k H f g).symm

/-- The inclusion of the linear forms is `inl`. -/
@[simp]
theorem inlAlgHom_apply (f : Dual k H) : inlAlgHom k H f = inl k H f :=
  rfl

variable {A : Type*} [Semiring A] [Algebra k A]

/-- A pair of algebra maps on `H` and on the linear forms is crossed if
`∑ ρ h₁ * φ (f (h₂ * ·)) = ∑ φ (f (· * h₁)) * ρ h₂` for all `h` and `f`. -/
def Crossed (ρ : H →ₐ[k] A) (φ : Dual k H →ₐ[k] A) : Prop :=
  ∀ (h : H) (f : Dual k H),
    ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) * φ (Hopf.translate k ((ℛ k h).right i) 1 f) =
      ∑ i ∈ (ℛ k h).index, φ (Hopf.translate k 1 ((ℛ k h).left i) f) * ρ ((ℛ k h).right i)

/-- The two restrictions of an algebra map out of the Drinfeld double are crossed. -/
theorem crossed_comp (σ : DrinfeldDouble k H →ₐ[k] A) :
    Crossed (σ.comp (inrAlgHom k H)) (σ.comp (inlAlgHom k H)) := by
  intro h f
  simp only [AlgHom.comp_apply, ← map_mul, ← map_sum]
  exact congrArg σ (sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq)

/-- A bilinear map `B` on `H` and the linear forms is determined by the values
`∑ B h₁ (f (h₂ * ·))`, because `a ⊗ 1 = ∑ a₁ ⊗ a₂ * S⁻¹ a₃` reversed. -/
theorem ext_of_sum_translate {M : Type*} [AddCommMonoid M] [Module k M]
    {B B' : H →ₗ[k] Dual k H →ₗ[k] M}
    (hB : ∀ (h : H) (f : Dual k H),
      ∑ i ∈ (ℛ k h).index, B ((ℛ k h).left i) (Hopf.translate k ((ℛ k h).right i) 1 f) =
        ∑ i ∈ (ℛ k h).index, B' ((ℛ k h).left i) (Hopf.translate k ((ℛ k h).right i) 1 f)) :
    B = B' := by
  set T := antipodeInv k H
  have hT := antipodeInv_antipode k H
  have hT' := antipode_antipodeInv k H
  -- `a₁ ⊗ a₂ ↦ T a₂ * a₁`
  let τ : H ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ T.rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap
  have hτ : τ ∘ₗ Coalgebra.comul = Algebra.linearMap k H ∘ₗ Coalgebra.counit := by
    ext x
    have := sum_antipodeInv_mul hT hT' (ℛ k x).index _ _ (ℛ k x).eq
    simp only [LinearMap.comp_apply, ← (ℛ k x).eq, map_sum]
    simpa [τ, T] using this
  -- `a₁ ⊗ a₂ ⊗ a₃ ↦ a₁ ⊗ T a₃ * a₂` sends the iterated coproduct of `a` to `a ⊗ 1`
  have key : ∀ a : H, τ.lTensor H ((TensorProduct.assoc k H H H)
      (Coalgebra.comul.rTensor H (Coalgebra.comul a))) = a ⊗ₜ[k] 1 := by
    intro a
    rw [Coalgebra.coassoc_apply, ← LinearMap.lTensor_comp_apply, hτ, LinearMap.lTensor_comp_apply,
      lTensor_counit_comul, LinearMap.lTensor_tmul]
    simp
  refine LinearMap.ext fun a => LinearMap.ext fun g => ?_
  -- evaluate both maps on `a₁ ⊗ c ↦ B a₁ (g (c * ·))`
  let ev : (H →ₗ[k] Dual k H →ₗ[k] M) → H ⊗[k] H →ₗ[k] M := fun B₀ =>
    TensorProduct.lift (B₀.compl₂
      ({ toFun := fun c => Hopf.translate k c 1 g
         map_add' := fun c c' => by ext y; simp [add_mul]
         map_smul' := fun r c => by ext y; simp } : H →ₗ[k] Dual k H))
  have hev : ∀ (B₀ : H →ₗ[k] Dual k H →ₗ[k] M) (x c : H),
      ev B₀ (x ⊗ₜ[k] c) = B₀ x (Hopf.translate k c 1 g) := fun _ _ _ => rfl
  have hval : ∀ B₀ : H →ₗ[k] Dual k H →ₗ[k] M, B₀ a g =
      ev B₀ (τ.lTensor H ((TensorProduct.assoc k H H H)
        (Coalgebra.comul.rTensor H (Coalgebra.comul a)))) := by
    intro B₀
    rw [key, hev]
    congr 1
    ext y
    simp
  have hexp : ∀ B₀ : H →ₗ[k] Dual k H →ₗ[k] M, B₀ a g = ∑ i ∈ (ℛ k a).index,
      ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
        B₀ ((ℛ k ((ℛ k a).left i)).left j) (Hopf.translate k ((ℛ k ((ℛ k a).left i)).right j) 1
          (Hopf.translate k (T ((ℛ k a).right i)) 1 g)) := by
    intro B₀
    rw [hval B₀]
    conv_lhs => rw [← (ℛ k a).eq]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, ← (ℛ k ((ℛ k a).left i)).eq, sum_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hev, τ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    congr 1
    ext y
    simp [mul_assoc]
  rw [hexp B, hexp B']
  exact Finset.sum_congr rfl fun i _ => hB _ _

/-- The map `f ⊗ h ↦ φ f * ρ h` of a crossed pair is multiplicative on `(1 ⊗ h) (f ⊗ 1)`. -/
theorem Crossed.doubleLift_inr_mul_inl {ρ : H →ₐ[k] A} {φ : Dual k H →ₐ[k] A}
    (hρφ : Crossed ρ φ) (h : H) (f : Dual k H) :
    doubleLift φ ρ (inr k H h * inl k H f) = ρ h * φ f := by
  let L : DrinfeldDouble k H →ₗ[k] A := doubleLift φ ρ
  let B : H →ₗ[k] Dual k H →ₗ[k] A :=
    (((LinearMap.mul k (DrinfeldDouble k H)).comp (inr k H)).compl₂ (inl k H)).compr₂ L
  let B' : H →ₗ[k] Dual k H →ₗ[k] A :=
    ((LinearMap.mul k A).comp ρ.toLinearMap).compl₂ φ.toLinearMap
  have hBB : B = B' := by
    refine ext_of_sum_translate fun h f => ?_
    change ∑ i ∈ (ℛ k h).index,
        L (inr k H ((ℛ k h).left i) * inl k H (Hopf.translate k ((ℛ k h).right i) 1 f)) =
      ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) * φ (Hopf.translate k ((ℛ k h).right i) 1 f)
    rw [hρφ h f, ← map_sum, sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inl_mul_inr]
    exact doubleLift_tmul φ ρ _ _
  exact congr($hBB h f)

/-- The algebra map `f ⊗ h ↦ φ f * ρ h` out of the Drinfeld double given by a crossed pair. -/
def liftAlgHom (ρ : H →ₐ[k] A) (φ : Dual k H →ₐ[k] A) (hρφ : Crossed ρ φ) :
    DrinfeldDouble k H →ₐ[k] A :=
  AlgHom.ofLinearMap (doubleLift φ ρ)
    ((doubleLift_tmul φ ρ 1 1).trans (by rw [map_one, map_one, one_mul]))
    (fun s t => by
      have hmul : ∀ x y : DrinfeldDouble k H, x * y =
          doubleMul k (antipodeInv_antipode k H) (antipode_antipodeInv k H) x y := fun x y => by
        rw [mul_def, mul_eq_doubleMul]; rfl
      rw [hmul]
      refine doubleLift_doubleMul (antipodeInv_antipode k H) (antipode_antipodeInv k H) φ ρ
        (fun h f => ?_) s t
      have := hρφ.doubleLift_inr_mul_inl h f
      rwa [hmul] at this)

/-- The lifted map on the linear forms. -/
@[simp]
theorem liftAlgHom_inl (ρ : H →ₐ[k] A) (φ : Dual k H →ₐ[k] A) (hρφ : Crossed ρ φ)
    (f : Dual k H) : liftAlgHom ρ φ hρφ (inl k H f) = φ f :=
  (doubleLift_tmul φ ρ f 1).trans (by rw [map_one, mul_one])

/-- The lifted map on `H`. -/
@[simp]
theorem liftAlgHom_inr (ρ : H →ₐ[k] A) (φ : Dual k H →ₐ[k] A) (hρφ : Crossed ρ φ)
    (h : H) : liftAlgHom ρ φ hρφ (inr k H h) = ρ h :=
  (doubleLift_tmul φ ρ 1 h).trans (by rw [map_one, one_mul])

/-- An algebra map out of the Drinfeld double is determined by its restrictions to `H` and to the
linear forms. -/
theorem algHom_ext' {σ σ' : DrinfeldDouble k H →ₐ[k] A}
    (hr : ∀ h, σ (inr k H h) = σ' (inr k H h)) (hl : ∀ f, σ (inl k H f) = σ' (inl k H f)) :
    σ = σ' :=
  AlgHom.ext fun z => induction_inl_mul_inr k H (p := fun z => σ z = σ' z) (by simp only [map_zero])
    (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun f h => by simp only [map_mul, hr, hl]) z

end DrinfeldDouble

end Hopf
