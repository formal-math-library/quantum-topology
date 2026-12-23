/-
One-dimensional representations of a Hopf algebra given by characters.
-/
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.RepIso
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Representations given by characters

A character of an algebra `A` over a field `k`, that is, a homomorphism of algebras `χ : A → k`,
gives the representation `Hopf.FDRep.ofChar χ` of `A` on `k` in which `a` acts as multiplication
by `χ a`. Two of these are isomorphic only when the characters are equal. For a bialgebra the
tensor product of the representations of `χ` and `ψ` is the representation of the convolution
product of `χ` and `ψ`, and the trivial representation is that of the counit; for a Hopf algebra
the dual of the representation of `χ` is the representation of `χ ∘ S`.

The characters of a group algebra `k[G]` are the homomorphisms from `G` to the multiplicative
monoid of `k`, and their convolution product is the pointwise product. The evaluations at the
points of a finite monoid `G` are characters of the bialgebra of functions on `G`, and the
convolution product of the evaluations at `g` and `h` is the evaluation at `g * h`.
-/

namespace Hopf.FDRep

universe u v

open CategoryTheory MonoidalCategory TensorProduct

section Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- The one-dimensional representation of a character `χ`: the algebra acts on the ground field,
`a` as multiplication by `χ a`. -/
abbrev ofChar (χ : A →ₐ[k] k) : FDRep k A where
  V := k
  ρ := (Algebra.lmul k k).comp χ

/-- In the representation of a character `χ`, `a` acts as multiplication by `χ a`. -/
theorem ofChar_ρ_apply (χ : A →ₐ[k] k) (a : A) (x : k) : (ofChar χ).ρ a x = χ a * x :=
  rfl

/-- The representations of two characters are isomorphic exactly when the characters are
equal. -/
theorem nonempty_iso_ofChar_iff {χ ψ : A →ₐ[k] k} : Nonempty (ofChar χ ≅ ofChar ψ) ↔ χ = ψ := by
  refine ⟨fun ⟨e⟩ => AlgHom.ext fun a => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  let f : k ≃ₗ[k] k := linearEquivOfIso e
  have h : f (χ a * 1) = ψ a * f 1 := (isRepHom_linearEquivOfIso e).apply a (1 : k)
  have h1 : f 1 ≠ 0 := fun h0 => one_ne_zero (f.injective (h0.trans (map_zero f).symm))
  have h2 : f (χ a * 1) = χ a * f 1 := f.map_smul (χ a) 1
  exact mul_right_cancel₀ h1 (h2.symm.trans h)

end Algebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The representation of the counit is the trivial representation. -/
theorem ofChar_one : ofChar (1 : WithConv (A →ₐ[k] k)).ofConv = trivial k A :=
  rfl

/-- On the tensor product of the representations of two characters `χ` and `ψ`, an element `t`
of `A ⊗ A` acts, after the identification of `k ⊗ k` with `k`, as multiplication by the image of
`t` under `χ ⊗ ψ`. -/
theorem lid_extTensorRep_ofChar (χ ψ : A →ₐ[k] k) (t : A ⊗[k] A) (x y : k) :
    TensorProduct.lid k k (extTensorRep (ofChar χ).ρ (ofChar ψ).ρ t (x ⊗ₜ[k] y)) =
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map χ ψ t) * (x * y) := by
  induction t with
  | zero => simp
  | tmul a b =>
    rw [extTensorRep_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, ofChar_ρ_apply,
      ofChar_ρ_apply, smul_eq_mul]
    ring
  | add s t hs ht => rw [map_add, LinearMap.add_apply, map_add, hs, ht, map_add, map_add, add_mul]

/-- The tensor product of the representations of two characters is the representation of their
convolution product. -/
noncomputable def ofCharTensorIso (χ ψ : WithConv (A →ₐ[k] k)) :
    ofChar χ.ofConv ⊗ ofChar ψ.ofConv ≅ ofChar (χ * ψ).ofConv :=
  isoOfLinearEquiv (M := tensor (ofChar χ.ofConv) (ofChar ψ.ofConv)) (N := ofChar (χ * ψ).ofConv)
    (TensorProduct.lid k k) fun a => TensorProduct.ext' fun x y =>
      lid_extTensorRep_ofChar χ.ofConv ψ.ofConv (Coalgebra.comul a) x y

end Bialgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The composite `χ ∘ S` of a character of a Hopf algebra with the antipode, which is again a
character because the ground field is commutative. -/
noncomputable def charAntipode (χ : A →ₐ[k] k) : A →ₐ[k] k :=
  AlgHom.ofLinearMap (χ.toLinearMap ∘ₗ HopfAlgebra.antipode k) (by simp)
    fun a b => by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm]

/-- The value of `χ ∘ S`. -/
theorem charAntipode_apply (χ : A →ₐ[k] k) (a : A) :
    charAntipode χ a = χ (HopfAlgebra.antipode k a) :=
  rfl

/-- The dual of the representation of a character `χ` is the representation of `χ ∘ S`. -/
noncomputable def ofCharDualIso (χ : A →ₐ[k] k) : dual (ofChar χ) ≅ ofChar (charAntipode χ) :=
  isoOfLinearEquiv (M := dual (ofChar χ)) (N := ofChar (charAntipode χ))
    (LinearMap.ringLmapEquivSelf k k k) fun a => LinearMap.ext fun (φ : k →ₗ[k] k) =>
      (φ.map_smul (χ (HopfAlgebra.antipode k a)) (1 : k) :)

open WithConv in
/-- The convolution product of a character `χ` with `χ ∘ S` is the counit. -/
theorem convMul_charAntipode (χ : A →ₐ[k] k) : toConv χ * toConv (charAntipode χ) = 1 := by
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
  have h := LinearMap.algHom_comp_convMul_distrib χ (toConv LinearMap.id)
    (toConv (HopfAlgebra.antipode k (A := A)))
  rw [LinearMap.id_mul_antipode] at h
  refine WithConv.ext (Eq.trans ?_ (h.symm.trans ?_))
  · rfl
  · ext a
    simp [LinearMap.convOne_def]

end Hopf

section GroupAlgebra

variable (k : Type u) [Field k] (G : Type v) [Group G]

open WithConv

/-- The convolution product of the characters of a group algebra that two homomorphisms from the
group to the field determine is the character of their pointwise product. -/
theorem monoidAlgebraLift_convMul (φ ψ : G →* k) :
    (toConv (MonoidAlgebra.lift k k G φ) * toConv (MonoidAlgebra.lift k k G ψ) :
        WithConv (MonoidAlgebra k G →ₐ[k] k)) =
      toConv (MonoidAlgebra.lift k k G (φ * ψ)) := by
  apply WithConv.ext
  apply (MonoidAlgebra.lift k k G).symm.injective
  refine MonoidHom.ext fun g => ?_
  rw [MonoidAlgebra.lift_symm_apply, MonoidAlgebra.lift_symm_apply, AlgHom.convMul_apply]
  simp

/-- The character of a group algebra that the trivial homomorphism determines is the counit. -/
theorem monoidAlgebraLift_one :
    (toConv (MonoidAlgebra.lift k k G 1) : WithConv (MonoidAlgebra k G →ₐ[k] k)) = 1 := by
  apply WithConv.ext
  apply (MonoidAlgebra.lift k k G).symm.injective
  refine MonoidHom.ext fun g => ?_
  rw [MonoidAlgebra.lift_symm_apply, MonoidAlgebra.lift_symm_apply]
  simp

variable {k G} in
/-- The composite with the antipode of the character of a group algebra that a homomorphism `φ`
determines has the value `φ g⁻¹` at a group element `g`. -/
theorem charAntipode_monoidAlgebraLift_single (φ : G →* k) (g : G) :
    charAntipode (MonoidAlgebra.lift k k G φ) (MonoidAlgebra.single g 1) = φ g⁻¹ := by
  rw [charAntipode_apply]
  simp

end GroupAlgebra

section FunctionAlgebra

variable (k : Type u) [Field k] (G : Type v) [Monoid G] [Fintype G] [DecidableEq G]

open WithConv

attribute [local instance] Hadic.FunctionMonoid.bialgebra in
/-- In the bialgebra of functions on a finite monoid, the convolution product of the evaluations
at two points is the evaluation at their product. -/
theorem evalAlgHom_convMul (g h : G) :
    toConv (Pi.evalAlgHom k (fun _ : G => k) g) * toConv (Pi.evalAlgHom k (fun _ : G => k) h) =
      toConv (Pi.evalAlgHom k (fun _ : G => k) (g * h)) := by
  apply WithConv.ext
  refine AlgHom.ext fun f => ?_
  exact (AlgHom.convMul_apply _ _ f).trans (Hadic.FunctionMonoid.lift_eval_comul f g h)

omit [Monoid G] [Fintype G] in
/-- The evaluations at two different points are different characters of the algebra of
functions. -/
theorem evalAlgHom_injective :
    Function.Injective fun g : G => Pi.evalAlgHom k (fun _ : G => k) g := fun g h e => by
  by_contra hne
  have h1 := congrArg (fun χ : (G → k) →ₐ[k] k => χ (Pi.single g 1)) e
  simp [hne] at h1

end FunctionAlgebra

section FunctionGroup

variable (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra in
/-- In the Hopf algebra of functions on a finite group, the composite of the evaluation at a
point with the antipode is the evaluation at the inverse. -/
theorem charAntipode_evalAlgHom (g : G) :
    charAntipode (Pi.evalAlgHom k (fun _ : G => k) g) = Pi.evalAlgHom k (fun _ : G => k) g⁻¹ :=
  AlgHom.ext fun _ => rfl

end FunctionGroup

end Hopf.FDRep
