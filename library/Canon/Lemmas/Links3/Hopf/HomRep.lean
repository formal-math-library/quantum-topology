/-
Linear maps between representations of a Hopf algebra: values and the adjunction with the tensor
product.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.Antipode
import Canon.Published3.Hopf.HomRep

/-!
# Linear maps between representations of a Hopf algebra

* `Published3.homRep_apply`: the action as a sum over an expression of the coproduct.
* `Published3.isRepHom_lift_iff`: homomorphisms out of a tensor product of two representations are
  homomorphisms from the first one to the linear maps out of the second one.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Published3

variable {R A U V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The action on a linear map, for an expression `Δ a = ∑ lᵢ ⊗ rᵢ` of the coproduct. -/
theorem homRep_apply (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) {a : A} {ι : Type*}
    {s : Finset ι} {l r : ι → A} (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul a) (f : V →ₗ[R] W) :
    homRep ρ σ a f = ∑ i ∈ s, σ (l i) ∘ₗ f ∘ₗ ρ (antipode R (r i)) := by
  rw [homRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← h, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by ext; simp [precompRep]

/-- Composition with a homomorphism of representations commutes with the action on linear maps. -/
theorem comp_homRep {X : Type*} [AddCommMonoid X] [Module R X] (ρ : A →ₐ[R] Module.End R V)
    {σ : A →ₐ[R] Module.End R W} {χ : A →ₐ[R] Module.End R X} {g : W →ₗ[R] X}
    (hg : Hopf.IsRepHom σ χ g) (a : A) (f : V →ₗ[R] W) :
    g ∘ₗ homRep ρ σ a f = homRep ρ χ a (g ∘ₗ f) := by
  ext v
  simp [homRep_apply _ _ (ℛ R a).eq, hg.apply]

/-- The elements `∑ a₁ ⊗ S(a₂) a₃` and `a ⊗ 1` are equal. -/
theorem sum_lTensor_antipode_comul_mul (a : A) : ∑ i ∈ (ℛ R a).index,
    (antipode R).lTensor A (comul ((ℛ R a).left i)) * 1 ⊗ₜ[R] (ℛ R a).right i = a ⊗ₜ[R] 1 := by
  have h : toConv ((antipode R).lTensor A ∘ₗ comul) =
      toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap *
        toConv ((Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ
          antipode R) := by
    ext b
    rw [(ℛ R b).convMul_apply]
    simp [← (ℛ R b).eq]
  have := congr(($h * toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap) a)
  rw [mul_assoc, Hopf.toConv_comp_antipode_mul, mul_one, (ℛ R a).convMul_apply] at this
  exact this

/-- The elements `∑ a₁ ⊗ a₂ S(a₃)` and `a ⊗ 1` are equal. -/
theorem sum_comul_mul_antipode (a : A) : ∑ i ∈ (ℛ R a).index,
    comul ((ℛ R a).left i) * 1 ⊗ₜ[R] antipode R ((ℛ R a).right i) = a ⊗ₜ[R] 1 := by
  have h : toConv (comul : A →ₗ[R] A ⊗[R] A) =
      toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap *
        toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap := by
    ext b
    rw [(ℛ R b).convMul_apply]
    simp [← (ℛ R b).eq]
  have := congr(($h * toConv ((Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ
    antipode R)) a)
  rw [mul_assoc, Hopf.toConv_mul_comp_antipode, mul_one, (ℛ R a).convMul_apply] at this
  exact this

/-- The linear map `b ⊗ c ↦ p b ∘ ρ c`. -/
private def twist (ρ : A →ₐ[R] Module.End R V) (p : A →ₗ[R] V →ₗ[R] W) :
    A ⊗[R] A →ₗ[R] V →ₗ[R] W :=
  TensorProduct.lift ((LinearMap.llcomp R V V W ∘ₗ p).compl₂ ρ.toLinearMap)

private theorem twist_tmul (ρ : A →ₐ[R] Module.End R V) (p : A →ₗ[R] V →ₗ[R] W) (b c : A) :
    twist ρ p (b ⊗ₜ c) = p b ∘ₗ ρ c :=
  rfl

private theorem twist_mul (ρ : A →ₐ[R] Module.End R V) (p : A →ₗ[R] V →ₗ[R] W) (x : A ⊗[R] A)
    (c : A) : twist ρ p (x * 1 ⊗ₜ c) = twist ρ p x ∘ₗ ρ c := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, LinearMap.add_comp]
  | tmul a b => ext; simp [twist_tmul]

private theorem twist_comul_eq_iff (ρ : A →ₐ[R] Module.End R V) (p q : A →ₗ[R] V →ₗ[R] W) :
    (∀ a, twist ρ p (comul a) = q a) ↔
      ∀ a, p a = twist ρ q ((antipode R).lTensor A (comul a)) := by
  constructor
  · intro h a
    have h1 := congrArg (twist ρ p) (sum_comul_mul_antipode (R := R) a)
    simp only [map_sum, twist_mul, h] at h1
    rw [← (ℛ R a).eq]
    simpa [twist_tmul, Module.End.one_eq_id] using h1.symm
  · intro h a
    have h1 := congrArg (twist ρ q) (sum_lTensor_antipode_comul_mul (R := R) a)
    simp only [map_sum, twist_mul, ← h] at h1
    rw [← (ℛ R a).eq]
    simpa [twist_tmul, Module.End.one_eq_id] using h1

/-- **The adjunction of tensor products and linear maps.** A linear map out of the tensor product of
two representations is a homomorphism if and only if the corresponding map to the linear maps out of
the second representation is one. -/
theorem isRepHom_lift_iff (τ : A →ₐ[R] Module.End R U) (ρ : A →ₐ[R] Module.End R V)
    (σ : A →ₐ[R] Module.End R W) (F : U →ₗ[R] V →ₗ[R] W) :
    Hopf.IsRepHom (Hopf.tensorRep τ ρ) σ (TensorProduct.lift F) ↔
      Hopf.IsRepHom τ (homRep ρ σ) F := by
  have h1 (a : A) (u : U) (v : V) : TensorProduct.lift F (Hopf.tensorRep τ ρ a (u ⊗ₜ v)) =
      twist ρ (F ∘ₗ LinearMap.applyₗ u ∘ₗ τ.toLinearMap) (comul a) v := by
    rw [Hopf.tensorRep_eq_sum, ← (ℛ R a).eq]
    simp [twist_tmul]
  have h2 (a : A) (u : U) : homRep ρ σ a (F u) =
      twist ρ ((LinearMap.llcomp R V W W).flip (F u) ∘ₗ σ.toLinearMap)
        ((antipode R).lTensor A (comul a)) := by
    rw [homRep_apply ρ σ (ℛ R a).eq, ← (ℛ R a).eq]
    simp [twist_tmul]
    rfl
  have key (u : U) := twist_comul_eq_iff ρ (F ∘ₗ LinearMap.applyₗ u ∘ₗ τ.toLinearMap)
    ((LinearMap.llcomp R V W W).flip (F u) ∘ₗ σ.toLinearMap)
  constructor
  · exact fun h a => LinearMap.ext fun u => ((key u).1 (fun b => LinearMap.ext fun v =>
      (h1 b u v).symm.trans (LinearMap.congr_fun (h b) _)) a).trans (h2 a u).symm
  · exact fun h a => TensorProduct.ext' fun u v => (h1 a u v).trans (LinearMap.congr_fun
      ((key u).2 (fun b => (LinearMap.congr_fun (h b) u).trans (h2 b u)) a) v)

end Published3
