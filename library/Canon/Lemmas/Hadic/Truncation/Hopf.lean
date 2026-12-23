/-
The truncations of a topological Hopf algebra over a power series ring are Hopf algebras over the
truncated power series.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Truncation.Tensor
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Truncations of a topological Hopf algebra

Let `A` be an algebra over `k⟦X⟧`, `h = X`, with a coproduct `Δ : A → A ⊗̂ A` into the completed
tensor square, a counit `ε : A → k⟦X⟧` and an antipode `S`.  Modulo `hⁿ` the completed tensor
square becomes the algebraic tensor square of `A / hⁿ A` over `k⟦X⟧ / (Xⁿ)`, so `Δ`, `ε` and `S`
induce on `A / hⁿ A` a coproduct, a counit and an antipode in the algebraic sense.  The axioms
`Hadic.IsBialgebra` and `Hadic.IsAntipode` give the axioms of a bialgebra and of a Hopf algebra
over `k⟦X⟧ / (Xⁿ)` (`Hadic.Truncation.bialgebra`, `Hadic.Truncation.hopfAlgebra`).  As a
separated algebra embeds in the product of its truncations, identities of Hopf algebras can be
carried over to topological Hopf algebras through these structures.

The structures depend on `Δ`, `ε` and `S`; they are definitions, to be installed where needed.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace Truncation

variable (k : Type*) [CommRing k] (n : ℕ) {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The coproduct of `A / hⁿ A` induced by a coproduct `Δ : A → A ⊗̂ A`, as a map of
`k⟦X⟧`-algebras. -/
noncomputable def comulAux (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    Truncation k A n →ₐ[k⟦X⟧] Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n :=
  Ideal.Quotient.liftₐ (powIdeal k A n) ((tensorMk k n A A).comp Δ) fun a ha => by
    obtain ⟨y, rfl⟩ := (mem_powIdeal k A).1 ha
    rw [map_smul]
    exact pow_smul_eq_zero_of_isScalarTower k n _

/-- The coproduct of `A / hⁿ A` induced by a coproduct `Δ : A → A ⊗̂ A`: the class of `a` goes
to the reduction of `Δ a`. -/
noncomputable def comul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    Truncation k A n →ₐ[TruncatedSeries k n]
      Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n :=
  AlgHom.extendScalarsOfSurjective (algebraMap_truncatedSeries_surjective k n) (comulAux k n Δ)

/-- The coproduct of the truncation on the class of `a`. -/
theorem comul_mk (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (a : A) :
    comul k n Δ (mk k A n a) = tensorMk k n A A (Δ a) :=
  rfl

/-- The counit of `A / hⁿ A` induced by a counit `ε : A → k⟦X⟧`, as a map of `k⟦X⟧`-algebras. -/
noncomputable def counitAux (ε : A →ₐ[k⟦X⟧] k⟦X⟧) :
    Truncation k A n →ₐ[k⟦X⟧] TruncatedSeries k n :=
  Ideal.Quotient.liftₐ (powIdeal k A n) ((Algebra.ofId k⟦X⟧ (TruncatedSeries k n)).comp ε)
    fun a ha => by
      obtain ⟨y, rfl⟩ := (mem_powIdeal k A).1 ha
      rw [map_smul]
      exact pow_smul_eq_zero_of_isScalarTower k n _

/-- The counit of `A / hⁿ A` induced by a counit `ε : A → k⟦X⟧`: the class of `a` goes to the
class of `ε a`. -/
noncomputable def counit (ε : A →ₐ[k⟦X⟧] k⟦X⟧) :
    Truncation k A n →ₐ[TruncatedSeries k n] TruncatedSeries k n :=
  AlgHom.extendScalarsOfSurjective (algebraMap_truncatedSeries_surjective k n) (counitAux k n ε)

/-- The counit of the truncation on the class of `a`. -/
theorem counit_mk (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (a : A) :
    counit k n ε (mk k A n a) = algebraMap k⟦X⟧ (TruncatedSeries k n) (ε a) :=
  rfl

/-- The map of `A / hⁿ A` induced by a `k⟦X⟧`-linear map `S : A → A`, over `k⟦X⟧`. -/
noncomputable def mapAux (S : A →ₗ[k⟦X⟧] A) : Truncation k A n →ₗ[k⟦X⟧] Truncation k A n :=
  (Submodule.liftQ ((powIdeal k A n).restrictScalars k⟦X⟧) ((mk k A n).toLinearMap ∘ₗ S)
    fun a ha => by
      obtain ⟨y, rfl⟩ := (mem_powIdeal k A).1 ha
      rw [LinearMap.mem_ker, map_smul]
      exact pow_smul k A n _) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k⟦X⟧ (powIdeal k A n)).symm.toLinearMap

/-- The map of `A / hⁿ A` induced by a `k⟦X⟧`-linear map `S : A → A`: the class of `a` goes to
the class of `S a`. -/
noncomputable def map (S : A →ₗ[k⟦X⟧] A) :
    Truncation k A n →ₗ[TruncatedSeries k n] Truncation k A n :=
  (mapAux k n S).extendScalarsOfSurjective (algebraMap_truncatedSeries_surjective k n)

/-- The induced map on the class of `a`. -/
theorem map_mk (S : A →ₗ[k⟦X⟧] A) (a : A) : map k n S (mk k A n a) = mk k A n (S a) :=
  rfl

/-- `Δₙ ⊗ id` after the reduction is the reduction of `Δ ⊗̂ id`. -/
theorem comul_rTensor_tensorMk (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (z : completedTensor k A A) :
    (comul k n Δ).toLinearMap.rTensor (Truncation k A n) (tensorMk k n A A z) =
      tensorHom k n (tensorMk k n A A) (mk k A n)
        (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z) :=
  (map_tensorHom k n _ _ _ _ _ _ (fun a => comul_mk k n Δ a) (fun _ => rfl) z).trans
    (tensorHom_completedTensorMap k n (tensorMk k n A A) (mk k A n) Δ (AlgHom.id k⟦X⟧ A) z).symm

/-- `id ⊗ Δₙ` after the reduction is the reduction of `id ⊗̂ Δ`. -/
theorem comul_lTensor_tensorMk (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (z : completedTensor k A A) :
    (comul k n Δ).toLinearMap.lTensor (Truncation k A n) (tensorMk k n A A z) =
      tensorHom k n (mk k A n) (tensorMk k n A A)
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ z) :=
  (map_tensorHom k n _ _ _ _ _ _ (fun _ => rfl) (fun b => comul_mk k n Δ b) z).trans
    (tensorHom_completedTensorMap k n (mk k A n) (tensorMk k n A A) (AlgHom.id k⟦X⟧ A) Δ z).symm

/-- The associativity map on `x ⊗̂ c`, reduced. -/
theorem tensorHom_completedTensorAssoc_tmul (x : completedTensor k A A) (c : A) :
    tensorHom k n (mk k A n) (tensorMk k n A A) (completedTensorAssoc k A (tmul k x c)) =
      TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation k A n) (tensorMk k n A A x ⊗ₜ[TruncatedSeries k n] mk k A n c) :=
  linearMap_comp_tensorHom_ext k n (mk k A n) (mk k A n)
    ((tensorHom k n (mk k A n) (tensorMk k n A A)).toLinearMap ∘ₗ
      (completedTensorAssoc k A).toLinearMap ∘ₗ tmulLeft k c)
    (((TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
      (Truncation k A n)).toLinearMap ∘ₗ
        (TensorProduct.mk (TruncatedSeries k n) (Truncation k A n ⊗[TruncatedSeries k n]
          Truncation k A n) (Truncation k A n)).flip (mk k A n c)).restrictScalars k⟦X⟧)
    (fun a b =>
      (congrArg (tensorHom k n (mk k A n) (tensorMk k n A A))
        (completedTensorAssoc_tmul k A a b c)).trans
        ((tensorHom_tmul k n (mk k A n) (tensorMk k n A A) a (tmul k b c)).trans
          (congrArg (fun t => mk k A n a ⊗ₜ[TruncatedSeries k n] t) (tensorMk_tmul k n b c)))) x

/-- The associativity map of the completed tensor product reduces to the associativity map of the
tensor product. -/
theorem assoc_tensorHom (w : completedTensor k (completedTensor k A A) A) :
    TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation k A n) (tensorHom k n (tensorMk k n A A) (mk k A n) w) =
      tensorHom k n (mk k A n) (tensorMk k n A A) (completedTensorAssoc k A w) :=
  (linearMap_comp_tensorHom_ext k n (tensorMk k n A A) (mk k A n)
    ((tensorHom k n (mk k A n) (tensorMk k n A A)).toLinearMap ∘ₗ
      (completedTensorAssoc k A).toLinearMap)
    ((TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
      (Truncation k A n)).toLinearMap.restrictScalars k⟦X⟧)
    (fun x c => tensorHom_completedTensorAssoc_tmul k n x c) w).symm

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- Coassociativity of the coproduct of the truncation, on the class of `a`. -/
theorem assoc_comul_rTensor_comul_mk (hΔ : IsCoassociative k A Δ) (a : A) :
    TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation k A n) ((comul k n Δ).toLinearMap.rTensor (Truncation k A n)
          (comul k n Δ (mk k A n a))) =
      (comul k n Δ).toLinearMap.lTensor (Truncation k A n) (comul k n Δ (mk k A n a)) :=
  (congrArg (TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
      (Truncation k A n)) (comul_rTensor_tensorMk k n Δ (Δ a))).trans
    ((assoc_tensorHom k n _).trans
      ((congrArg (tensorHom k n (mk k A n) (tensorMk k n A A)) (hΔ.apply k a)).trans
        (comul_lTensor_tensorMk k n Δ (Δ a)).symm))

/-- The left counit law of the truncation, on the class of `a`. -/
theorem counit_rTensor_comul_mk (h : IsBialgebra k Δ ε) (a : A) :
    (counit k n ε).toLinearMap.rTensor (Truncation k A n) (comul k n Δ (mk k A n a)) =
      (1 : TruncatedSeries k n) ⊗ₜ[TruncatedSeries k n] mk k A n a :=
  (map_tensorHom k n _ _ _ _ _ _ (fun a => counit_mk k n ε a) (fun _ => rfl) (Δ a)).trans
    ((tensorHom_completedTensorMap k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) ε
      (AlgHom.id k⟦X⟧ A) (Δ a)).symm.trans
      ((congrArg (tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n))
        (h.counit_comul a)).trans
        ((tensorHom_tmul k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) 1 a).trans
          (congrArg (fun t => t ⊗ₜ[TruncatedSeries k n] mk k A n a)
            (map_one (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)))))))

/-- The right counit law of the truncation, on the class of `a`. -/
theorem counit_lTensor_comul_mk (h : IsBialgebra k Δ ε) (a : A) :
    (counit k n ε).toLinearMap.lTensor (Truncation k A n) (comul k n Δ (mk k A n a)) =
      mk k A n a ⊗ₜ[TruncatedSeries k n] (1 : TruncatedSeries k n) :=
  (map_tensorHom k n _ _ _ _ _ _ (fun _ => rfl) (fun a => counit_mk k n ε a) (Δ a)).trans
    ((tensorHom_completedTensorMap k n (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n))
      (AlgHom.id k⟦X⟧ A) ε (Δ a)).symm.trans
      ((congrArg (tensorHom k n (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)))
        (h.comul_counit a)).trans
        ((tensorHom_tmul k n (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) a 1).trans
          (congrArg (fun t => mk k A n a ⊗ₜ[TruncatedSeries k n] t)
            (map_one (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)))))))

/-- The coalgebra structure of `A / hⁿ A` over the truncated power series induced by a
coproduct and a counit of `A` that satisfy the bialgebra axioms. -/
@[reducible] noncomputable def coalgebra (h : IsBialgebra k Δ ε) :
    Coalgebra (TruncatedSeries k n) (Truncation k A n) where
  comul := (comul k n Δ).toLinearMap
  counit := (counit k n ε).toLinearMap
  coassoc := LinearMap.ext fun z => by
    obtain ⟨a, rfl⟩ := mk_surjective k A n z
    exact assoc_comul_rTensor_comul_mk k n h.coassoc a
  rTensor_counit_comp_comul := LinearMap.ext fun z => by
    obtain ⟨a, rfl⟩ := mk_surjective k A n z
    exact counit_rTensor_comul_mk k n h a
  lTensor_counit_comp_comul := LinearMap.ext fun z => by
    obtain ⟨a, rfl⟩ := mk_surjective k A n z
    exact counit_lTensor_comul_mk k n h a

/-- The bialgebra structure of `A / hⁿ A` over the truncated power series induced by a
coproduct and a counit of `A` that satisfy the bialgebra axioms. -/
@[reducible] noncomputable def bialgebra (h : IsBialgebra k Δ ε) :
    Bialgebra (TruncatedSeries k n) (Truncation k A n) :=
  letI := coalgebra k n h
  Bialgebra.mk' (TruncatedSeries k n) (Truncation k A n) (map_one (counit k n ε))
    (fun {a b} => map_mul (counit k n ε) a b) (map_one (comul k n Δ))
    (fun {a b} => map_mul (comul k n Δ) a b)

section Antipode

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The class of `∑ f(z₁) z₂`, for `z = ∑ z₁ ⊗̂ z₂` in `A ⊗̂ A`, is computed in the truncation
from the reduction of `z`. -/
theorem mk_mulMap_id (f : A →ₗ[k⟦X⟧] A) (z : completedTensor k A A) :
    mk k A n (mulMap k f LinearMap.id z) =
      LinearMap.mul' (TruncatedSeries k n) (Truncation k A n)
        ((map k n f).rTensor (Truncation k A n) (tensorMk k n A A z)) :=
  linearMap_comp_tensorHom_ext k n (mk k A n) (mk k A n)
    ((mk k A n).toLinearMap ∘ₗ mulMap k f LinearMap.id)
    ((LinearMap.mul' (TruncatedSeries k n) (Truncation k A n) ∘ₗ
      (map k n f).rTensor (Truncation k A n)).restrictScalars k⟦X⟧)
    (fun a b => (congrArg (mk k A n)
      (completionLinearLift_toCompletion k
        (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f LinearMap.id) (a ⊗ₜ[k⟦X⟧] b))).trans
      (map_mul (mk k A n) (f a) b)) z

/-- The class of `∑ z₁ f(z₂)`, for `z = ∑ z₁ ⊗̂ z₂` in `A ⊗̂ A`, is computed in the truncation
from the reduction of `z`. -/
theorem mk_id_mulMap (f : A →ₗ[k⟦X⟧] A) (z : completedTensor k A A) :
    mk k A n (mulMap k LinearMap.id f z) =
      LinearMap.mul' (TruncatedSeries k n) (Truncation k A n)
        ((map k n f).lTensor (Truncation k A n) (tensorMk k n A A z)) :=
  linearMap_comp_tensorHom_ext k n (mk k A n) (mk k A n)
    ((mk k A n).toLinearMap ∘ₗ mulMap k LinearMap.id f)
    ((LinearMap.mul' (TruncatedSeries k n) (Truncation k A n) ∘ₗ
      (map k n f).lTensor (Truncation k A n)).restrictScalars k⟦X⟧)
    (fun a b => (congrArg (mk k A n)
      (completionLinearLift_toCompletion k
        (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map LinearMap.id f) (a ⊗ₜ[k⟦X⟧] b))).trans
      (map_mul (mk k A n) a (f b))) z

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The class of `ε(a) • 1` in the truncation. -/
theorem mk_algebraMap_counit (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (a : A) :
    mk k A n (algebraMap k⟦X⟧ A (ε a)) =
      algebraMap (TruncatedSeries k n) (Truncation k A n) (counit k n ε (mk k A n a)) :=
  ((mk k A n).commutes (ε a)).trans
    (IsScalarTower.algebraMap_apply k⟦X⟧ (TruncatedSeries k n) (Truncation k A n) (ε a))

variable {S : A →ₗ[k⟦X⟧] A}

/-- The Hopf algebra structure of `A / hⁿ A` over the truncated power series induced by the
coproduct, the counit and the antipode of a topological Hopf algebra `A`. -/
@[reducible] noncomputable def hopfAlgebra (h : IsAntipode k Δ ε S) :
    HopfAlgebra (TruncatedSeries k n) (Truncation k A n) :=
  letI := bialgebra k n h.isBialgebra
  { antipode := map k n S
    mul_antipode_rTensor_comul := LinearMap.ext fun z => by
      obtain ⟨a, rfl⟩ := mk_surjective k A n z
      exact ((mk_mulMap_id k n S (Δ a)).symm.trans
        (congrArg (mk k A n) (h.mul_comul a).1)).trans (mk_algebraMap_counit k n ε a)
    mul_antipode_lTensor_comul := LinearMap.ext fun z => by
      obtain ⟨a, rfl⟩ := mk_surjective k A n z
      exact ((mk_id_mulMap k n S (Δ a)).symm.trans
        (congrArg (mk k A n) (h.mul_comul a).2)).trans (mk_algebraMap_counit k n ε a) }

end Antipode

end Truncation

end Hadic
