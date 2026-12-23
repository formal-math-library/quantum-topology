/-
A topological bialgebra over a power series ring is one whose truncations are bialgebras.
-/
import Canon.Lemmas.Hadic.Truncation.Hopf
import Canon.Lemmas.Hadic.Truncation.Separation

/-!
# Topological bialgebras and their truncations

A coproduct `A → A ⊗̂ A` and a counit of an algebra over `k⟦X⟧` satisfy the axioms of a bialgebra
exactly when they do so modulo every power of `h = X`, where the tensor products are algebraic.

## Main results

* `Hadic.isBialgebra_iff_truncation`
-/

open PowerSeries TensorProduct

namespace Hadic

open Truncation

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The tensor product of the truncations maps to the truncation of the completed tensor product. -/
private theorem exists_linearMap_tensorMk (n : ℕ) :
    ∃ G : Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n →ₗ[TruncatedSeries k n]
      Truncation k (completedTensor k A A) n,
      ∀ z, G (tensorMk k n A A z) = mk k (completedTensor k A A) n z := by
  let φ : Truncation k (A ⊗[k⟦X⟧] A) n →ₐ[k⟦X⟧] Truncation k (completedTensor k A A) n :=
    Ideal.Quotient.liftₐ (powIdeal k (A ⊗[k⟦X⟧] A) n)
      ((mk k (completedTensor k A A) n).comp (toCompletion k (A ⊗[k⟦X⟧] A))) fun a ha => by
        obtain ⟨y, rfl⟩ := (mem_powIdeal k (A ⊗[k⟦X⟧] A)).1 ha
        rw [map_smul]
        exact pow_smul_eq_zero_of_isScalarTower k n _
  let G := φ.toLinearMap.extendScalarsOfSurjective (algebraMap_truncatedSeries_surjective k n) ∘ₗ
    tensorClassLift k n A A
  refine ⟨G, fun z => (linearMap_comp_tensorHom_ext k n (mk k A n) (mk k A n)
    (mk k (completedTensor k A A) n).toLinearMap (G.restrictScalars k⟦X⟧) (fun a b => ?_) z).symm⟩
  rfl

/-- Elements of a triple product are determined by their reductions. -/
private theorem eq_of_forall_tensorHom_eq {w w' : completedTensor k A (completedTensor k A A)}
    (h : ∀ n, tensorHom k n (mk k A n) (tensorMk k n A A) w =
      tensorHom k n (mk k A n) (tensorMk k n A A) w') : w = w' := by
  refine eq_of_forall_tensorMk_eq k fun n => ?_
  refine (exists_linearMap_tensorMk (k := k) (A := A) n).elim fun G hG => ?_
  have key (w : completedTensor k A (completedTensor k A A)) :
      TensorProduct.map LinearMap.id G (tensorHom k n (mk k A n) (tensorMk k n A A) w) =
        tensorHom k n (mk k A n) (mk k (completedTensor k A A) n) w :=
    map_tensorHom k n LinearMap.id G (mk k A n) (tensorMk k n A A) (mk k A n)
      (mk k (completedTensor k A A) n) (fun _ => rfl) hG w
  exact (key w).symm.trans ((congrArg _ (h n)).trans (key w'))

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- Coassociativity may be checked on the truncations. -/
private theorem isCoassociative_of_truncation (h : ∀ n a,
    TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation k A n) ((comul k n Δ).toLinearMap.rTensor (Truncation k A n)
          (tensorMk k n A A (Δ a))) =
      (comul k n Δ).toLinearMap.lTensor (Truncation k A n) (tensorMk k n A A (Δ a))) :
    IsCoassociative k A Δ := by
  have e (a : A) : completedTensorAssoc k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ a)) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ a) :=
    eq_of_forall_tensorHom_eq fun n => (assoc_tensorHom k n _).symm.trans ((congrArg _
      (comul_rTensor_tensorMk k n Δ (Δ a)).symm).trans ((h n a).trans
        (comul_lTensor_tensorMk k n Δ (Δ a))))
  exact AlgHom.ext e

/-- The left counit law may be checked on the truncations. -/
private theorem counit_comul_of_truncation {a : A} (h : ∀ n,
    (counit k n ε).toLinearMap.rTensor (Truncation k A n) (tensorMk k n A A (Δ a)) =
      (1 : TruncatedSeries k n) ⊗ₜ[TruncatedSeries k n] mk k A n a) :
    completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ a) = tmul k 1 a := by
  refine eq_of_forall_tensorMk_eq k fun n => ?_
  have key (w : completedTensor k k⟦X⟧ A) :
      TensorProduct.map (Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n))
          LinearMap.id (tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) w) =
        tensorHom k n (mk k k⟦X⟧ n) (mk k A n) w :=
    map_tensorHom k n (Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n)) LinearMap.id
      (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) (mk k k⟦X⟧ n) (mk k A n)
      (fun r => (scalarHom_algebraMap (k := k) (A := k⟦X⟧) (n := n) r).trans
        ((mk k k⟦X⟧ n).commutes r).symm) (fun _ => rfl) w
  have h1 : tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n)
      (completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ a)) =
        tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) (tmul k 1 a) := by
    rw [tensorHom_completedTensorMap, tensorHom_tmul, map_one]
    exact (map_tensorHom k n (counit k n ε).toLinearMap LinearMap.id (mk k A n) (mk k A n)
      ((Algebra.ofId k⟦X⟧ (TruncatedSeries k n)).comp ε) (mk k A n) (fun a => counit_mk k n ε a)
      (fun _ => rfl) (Δ a)).symm.trans (h n)
  exact (key _).symm.trans ((congrArg _ h1).trans (key _))

/-- The right counit law may be checked on the truncations. -/
private theorem comul_counit_of_truncation {a : A} (h : ∀ n,
    (counit k n ε).toLinearMap.lTensor (Truncation k A n) (tensorMk k n A A (Δ a)) =
      mk k A n a ⊗ₜ[TruncatedSeries k n] (1 : TruncatedSeries k n)) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ a) = tmul k a 1 := by
  refine eq_of_forall_tensorMk_eq k fun n => ?_
  have key (w : completedTensor k A k⟦X⟧) :
      TensorProduct.map LinearMap.id (Algebra.linearMap (TruncatedSeries k n)
          (Truncation k k⟦X⟧ n)) (tensorHom k n (mk k A n)
            (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) w) =
        tensorHom k n (mk k A n) (mk k k⟦X⟧ n) w :=
    map_tensorHom k n LinearMap.id (Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n))
      (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (mk k A n) (mk k k⟦X⟧ n) (fun _ => rfl)
      (fun r => (scalarHom_algebraMap (k := k) (A := k⟦X⟧) (n := n) r).trans
        ((mk k k⟦X⟧ n).commutes r).symm) w
  have h1 : tensorHom k n (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n))
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ a)) =
        tensorHom k n (mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (tmul k a 1) := by
    rw [tensorHom_completedTensorMap, tensorHom_tmul, map_one]
    exact (map_tensorHom k n LinearMap.id (counit k n ε).toLinearMap (mk k A n) (mk k A n)
      (mk k A n) ((Algebra.ofId k⟦X⟧ (TruncatedSeries k n)).comp ε) (fun _ => rfl)
      (fun a => counit_mk k n ε a) (Δ a)).symm.trans (h n)
  exact (key _).symm.trans ((congrArg _ h1).trans (key _))

/-- **A topological bialgebra** is an algebra over `k⟦X⟧` with a coproduct and a counit, maps of
algebras, that make every truncation `A / hⁿ A` a coalgebra over `k⟦X⟧ / (Xⁿ)`. -/
theorem isBialgebra_iff_truncation :
    IsBialgebra k Δ ε ↔ ∀ n, ∃ C : Coalgebra (TruncatedSeries k n) (Truncation k A n),
      C.comul = (comul k n Δ).toLinearMap ∧ C.counit = (counit k n ε).toLinearMap := by
  constructor
  · intro h n
    exact ⟨coalgebra k n h, rfl, rfl⟩
  · intro h
    refine ⟨isCoassociative_of_truncation fun n a => ?_,
      fun a => counit_comul_of_truncation fun n => ?_,
      fun a => comul_counit_of_truncation fun n => ?_⟩
    · obtain ⟨C, h1, -⟩ := h n
      have h2 := LinearMap.congr_fun C.coassoc (mk k A n a)
      rw [h1] at h2
      exact h2
    · obtain ⟨C, h1, h2⟩ := h n
      have h3 := LinearMap.congr_fun C.rTensor_counit_comp_comul (mk k A n a)
      rw [h1, h2] at h3
      exact h3
    · obtain ⟨C, h1, h2⟩ := h n
      have h3 := LinearMap.congr_fun C.lTensor_counit_comp_comul (mk k A n a)
      rw [h1, h2] at h3
      exact h3

end Hadic
