import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Published2.FrobeniusExtension.Reciprocity

/-!
# Frobenius systems and Frobenius reciprocity

The proofs pass the data of a Frobenius extension one by one: a bimodule map `E` and two finite
families in duality with respect to it. Such data are the same thing as an official Frobenius
system, whose families are indexed by an initial segment of the natural numbers. The two forms of
Frobenius reciprocity in the proofs are the official one.

## Main definitions and results

* `frobeniusSystem`: the Frobenius system of the data in the proofs.
* `coinduceEquiv_eq`, `frobeniusEquiv_eq`: the two forms of Frobenius reciprocity.
-/

open CategoryTheory TensorProduct ModuleCat.Algebra Subfactor

universe w u

namespace Published2.Links.FrobeniusExtension

variable {k : Type w} [CommRing k]

section System

variable {C B : Type*} [Ring C] [Ring B] [Algebra k C] [Algebra k B] (g : C →ₐ[k] B) (E : B →ₗ[k] C)
  {ι : Type*} [Fintype ι] (x y : ι → B)

/-- The official Frobenius system of a map `E : B → C` of bimodules and of finite families `x` and
`y` in `B` with `∑ x i * E (y i * b) = b = ∑ E (b * x i) * y i`, as the proofs use them. -/
noncomputable def frobeniusSystem (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b) : FrobeniusSystem g where
  E := E
  map_mul_mul s a t := by rw [hE₂, hE₁]
  n := Fintype.card ι
  x := x ∘ (Fintype.equivFin ι).symm
  y := y ∘ (Fintype.equivFin ι).symm
  sum_mul_map a := ((Fintype.equivFin ι).symm.sum_comp fun i => x i * g (E (y i * a))).trans (hx a)
  sum_map_mul a := ((Fintype.equivFin ι).symm.sum_comp fun i => g (E (a * x i)) * y i).trans (hy a)

end System

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
  (g : C →ₐ[k] B) (E : B →ₗ[k] C) {ι : Type*} [Fintype ι] (x y : ι → B)
  (V : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (W : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ))
  (hE₁ : ∀ c b, E (g c * b) = c * E b) (hE₂ : ∀ b c, E (b * g c) = E b * c)
  (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b) (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)

/-- Frobenius reciprocity in the proofs, for maps from a restricted bimodule `V` to `W` and from `V`
to the induced bimodule `W ⊗ B`, is the official one of the Frobenius system of the data. -/
theorem coinduceEquiv_eq :
    bimodTensor.coinduceEquiv g E x y V W hE₁ hE₂ hx hy =
      (frobeniusSystem g E x y hE₁ hE₂ hx hy).reciprocity V W := by
  ext φ v
  exact (bimodTensor.coinduce_apply g E x y V W hx hy φ v).trans
    ((Fintype.equivFin ι).symm.sum_comp fun i => bimodTensor.tmul
      (FrobeniusSystem.ofRestrict φ (((1 : A) ⊗ₜ[k] MulOpposite.op (x i)) • v))
      (algBimod.equiv g (AlgHom.id k B) (y i))).symm

/-- Frobenius reciprocity in the proofs, for maps from `V ⊗ B` to `W` and from `V` to `W ⊗ B`, is
the official one after the isomorphism of `V ⊗ B` with the restriction of `V`. -/
theorem frobeniusEquiv_eq :
    bimodTensor.frobeniusEquiv g E x y V W hE₁ hE₂ hx hy =
      (Linear.homCongr k (bimodTensor.restrictRightIso V g) (Iso.refl W)).trans
        ((frobeniusSystem g E x y hE₁ hE₂ hx hy).reciprocity V W) := by
  rw [← coinduceEquiv_eq]
  rfl

end Published2.Links.FrobeniusExtension
