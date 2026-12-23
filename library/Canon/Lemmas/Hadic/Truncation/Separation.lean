/-
Elements of a completed tensor product are determined by their reductions modulo the powers
of `h`.
-/
import Canon.Lemmas.Hadic.Truncation.Tensor

/-!
# Separation of the completed tensor product by its truncations

For two algebras `A` and `B` over `k⟦X⟧`, the reduction
`Hadic.Truncation.tensorMk : A ⊗̂ B → A / hⁿ A ⊗ B / hⁿ B` of the completed tensor product
modulo `hⁿ` determines the `n`-th component of an element of `A ⊗̂ B`: the canonical map
`(A ⊗ B) / hⁿ (A ⊗ B) → A / hⁿ A ⊗ B / hⁿ B` has a left inverse, which sends the tensor of the
classes of `a` and `b` to the class of `a ⊗ b`.  Hence an identity in `A ⊗̂ B` may be checked
modulo every power of `h`.

## Main definitions

* `Hadic.Truncation.tensorClass`: the class of `a ⊗ b` modulo `hⁿ`, as a function of the
  classes of `a` and `b`.
* `Hadic.Truncation.tensorClassLift`: the linear map
  `A / hⁿ A ⊗ B / hⁿ B → (A ⊗ B) / hⁿ (A ⊗ B)` that it gives.

## Main results

* `Hadic.Truncation.tensorClassLift_tensorMk`: the `n`-th component of an element of `A ⊗̂ B` is
  the image of its reduction modulo `hⁿ`.
* `Hadic.Truncation.eq_of_forall_tensorMk_eq`: two elements of `A ⊗̂ B` with the same reduction
  modulo every power of `h` are equal.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace Truncation

variable (k : Type*) [CommRing k] (n : ℕ) (A B : Type*) [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The class of `a ⊗ b` modulo `hⁿ`, as a function of the classes of `a` and `b` modulo
`hⁿ`. -/
noncomputable def tensorClass (p : Truncation k A n) (q : Truncation k B n) :
    Truncation k (A ⊗[k⟦X⟧] B) n :=
  Quotient.liftOn₂' p q (fun a b => mk k (A ⊗[k⟦X⟧] B) n (a ⊗ₜ[k⟦X⟧] b))
    fun a₁ b₁ a₂ b₂ ha hb => by
      obtain ⟨y, hy⟩ := (mem_powIdeal k A).1 ((Submodule.quotientRel_def _).1 ha)
      obtain ⟨y', hy'⟩ := (mem_powIdeal k B).1 ((Submodule.quotientRel_def _).1 hb)
      rw [← sub_eq_zero, ← map_sub]
      refine (mk_eq_zero_iff k).2 ⟨y ⊗ₜ[k⟦X⟧] b₁ + a₂ ⊗ₜ[k⟦X⟧] y', ?_⟩
      rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, hy, hy',
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

variable {A B} in
/-- The function `tensorClass` on the classes of `a` and `b` is the class of `a ⊗ b`. -/
theorem tensorClass_mk (a : A) (b : B) :
    tensorClass k n A B (mk k A n a) (mk k B n b) = mk k (A ⊗[k⟦X⟧] B) n (a ⊗ₜ[k⟦X⟧] b) :=
  rfl

/-- The linear map `A / hⁿ A ⊗ B / hⁿ B → (A ⊗ B) / hⁿ (A ⊗ B)` that sends the tensor of the
classes of `a` and `b` to the class of `a ⊗ b`; the tensor product on the left is taken over
the truncated power series. -/
noncomputable def tensorClassLift :
    Truncation k A n ⊗[TruncatedSeries k n] Truncation k B n →ₗ[TruncatedSeries k n]
      Truncation k (A ⊗[k⟦X⟧] B) n :=
  TensorProduct.lift (LinearMap.mk₂ (TruncatedSeries k n) (tensorClass k n A B)
    (fun p p' q => by
      obtain ⟨a, rfl⟩ := mk_surjective k A n p
      obtain ⟨a', rfl⟩ := mk_surjective k A n p'
      obtain ⟨b, rfl⟩ := mk_surjective k B n q
      rw [← map_add, tensorClass_mk, tensorClass_mk, tensorClass_mk, TensorProduct.add_tmul,
        map_add])
    (fun c p q => by
      obtain ⟨r, rfl⟩ := algebraMap_truncatedSeries_surjective k n c
      obtain ⟨a, rfl⟩ := mk_surjective k A n p
      obtain ⟨b, rfl⟩ := mk_surjective k B n q
      rw [algebraMap_smul, algebraMap_smul, ← map_smul, tensorClass_mk, tensorClass_mk,
        ← map_smul, TensorProduct.smul_tmul'])
    (fun p q q' => by
      obtain ⟨a, rfl⟩ := mk_surjective k A n p
      obtain ⟨b, rfl⟩ := mk_surjective k B n q
      obtain ⟨b', rfl⟩ := mk_surjective k B n q'
      rw [← map_add, tensorClass_mk, tensorClass_mk, tensorClass_mk, TensorProduct.tmul_add,
        map_add])
    (fun c p q => by
      obtain ⟨r, rfl⟩ := algebraMap_truncatedSeries_surjective k n c
      obtain ⟨a, rfl⟩ := mk_surjective k A n p
      obtain ⟨b, rfl⟩ := mk_surjective k B n q
      rw [algebraMap_smul, algebraMap_smul, ← map_smul, tensorClass_mk, tensorClass_mk,
        ← map_smul, TensorProduct.tmul_smul]))

variable {A B}

/-- The `n`-th component of an element of the completed tensor product `A ⊗̂ B` is the image of
its reduction modulo `hⁿ` under `tensorClassLift`. -/
theorem tensorClassLift_tensorMk (z : completedTensor k A B) :
    tensorClassLift k n A B (tensorMk k n A B z) = z.1 n := by
  let φ : completedTensor k A B →ₗ[k⟦X⟧] Truncation k (A ⊗[k⟦X⟧] B) n :=
    (LinearMap.proj n).comp (completion k (A ⊗[k⟦X⟧] B)).val.toLinearMap
  exact (linearMap_comp_tensorHom_ext k n (mk k A n) (mk k B n) φ
    ((tensorClassLift k n A B).restrictScalars k⟦X⟧) (fun a b => by
      rw [LinearMap.restrictScalars_apply, tensorClassLift, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, tensorClass_mk]
      rfl) z).symm

/-- Two elements of a completed tensor product with the same reduction modulo every power of
`h` are equal. -/
theorem eq_of_forall_tensorMk_eq {x y : completedTensor k A B}
    (h : ∀ n, tensorMk k n A B x = tensorMk k n A B y) : x = y :=
  completion_ext k _ fun n => by
    rw [← tensorClassLift_tensorMk, ← tensorClassLift_tensorMk, h n]

end Truncation

end Hadic
