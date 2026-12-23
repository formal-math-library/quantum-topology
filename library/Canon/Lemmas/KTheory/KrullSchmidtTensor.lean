/-
Classes of direct sums of outer products in the tensor product of two Grothendieck groups.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.Shift
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Krull–Schmidt and the tensor product of two Grothendieck groups

Let `C₁`, `C₂` be additive categories with shifts by `ℤ`, so that their split Grothendieck
groups are modules over `ℤ[T;T⁻¹]`, and let `F : C₁ → C₂ → C₃` be an operation on objects with
values in an additive category that is additive in both variables up to isomorphism, such as the
outer tensor product of graded modules over two graded algebras.  Suppose that every object of
`C₁` and of `C₂` is a finite direct sum of objects with local endomorphism rings, that `F P Q`
has a local endomorphism ring when `P` and `Q` have, and that `F P Q ≅ F P' Q'` for such objects
only if `P ≅ P'⟦r⟧` and `Q ≅ Q'⟦-r⟧` for some `r`.

* `CategoryTheory.exists_equiv_of_iso_biproduct_of_isLocalRing_of_fintype`: uniqueness in the
  Krull–Schmidt theorem for families indexed by finite types.
* `KTheory.SplitK0.of_tmul_of_eq_of_iso_shift`: `[P⟦r⟧] ⊗ [Q⟦-r⟧] = [P] ⊗ [Q]` over `ℤ[T;T⁻¹]`.
* `KTheory.SplitK0.sum_of_tmul_of_eq_of_iso_biproduct`: if the direct sums of the
  `F (M a) (N a)` and of the `F (M' b) (N' b)` are isomorphic, then
  `∑ a, [M a] ⊗ [N a] = ∑ b, [M' b] ⊗ [N' b]` in `K₀(C₁) ⊗ K₀(C₂)` over `ℤ[T;T⁻¹]`: the class
  `∑ a, [M a] ⊗ [N a]` of an object of the form `⨁ a, F (M a) (N a)` is well defined.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- Uniqueness in the Krull–Schmidt theorem for families indexed by finite types: if two
finite families of objects with local endomorphism rings have isomorphic direct sums, the
families agree up to a bijection of the indices and isomorphism of the members. -/
theorem exists_equiv_of_iso_biproduct_of_isLocalRing_of_fintype {ι κ : Type} [Fintype ι]
    [Fintype κ] (S : ι → C) (T : κ → C) (hS : ∀ i, IsLocalRing (End (S i)))
    (hT : ∀ j, IsLocalRing (End (T j))) (φ : (⨁ S) ≅ ⨁ T) :
    ∃ e : ι ≃ κ, ∀ i, Nonempty (S i ≅ T (e i)) := by
  obtain ⟨e, he⟩ := exists_equiv_of_iso_biproduct_of_isLocalRing
    (S ∘ (Fintype.equivFin ι).symm) (T ∘ (Fintype.equivFin κ).symm) (fun i => hS _)
    (fun j => hT _) (biproduct.reindex (Fintype.equivFin ι).symm S ≪≫ φ ≪≫
      (biproduct.reindex (Fintype.equivFin κ).symm T).symm)
  refine ⟨(Fintype.equivFin ι).trans (e.trans (Fintype.equivFin κ).symm), fun i => ?_⟩
  obtain ⟨f⟩ := he (Fintype.equivFin ι i)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at f
  exact ⟨f⟩

end CategoryTheory

namespace KTheory.SplitK0

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasFiniteBiproducts C₁]
  [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasFiniteBiproducts C₂]
  [HasShift C₂ ℤ] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasFiniteBiproducts C₃]

/-- In the tensor product over `ℤ[T;T⁻¹]` of two split Grothendieck groups, the tensor of the
classes of `P` and `Q` does not change when `P` is shifted by `r` and `Q` by `-r`. -/
theorem of_tmul_of_eq_of_iso_shift {P P' : C₁} {Q Q' : C₂} {r : ℤ} (e₁ : P ≅ P'⟦r⟧)
    (e₂ : Q ≅ Q'⟦-r⟧) :
    of P ⊗ₜ[LaurentPolynomial ℤ] of Q = of P' ⊗ₜ[LaurentPolynomial ℤ] of Q' := by
  rw [of_iso e₁, of_iso e₂, ← T_smul_of, ← T_smul_of, TensorProduct.smul_tmul, smul_smul,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_smul]

/-- The tensor-class computation for families with local endomorphism rings: if `F P Q` has a
local endomorphism ring and determines `P` and `Q` up to opposite shifts, two finite families
`(P x, Q x)`, `(P' y, Q' y)` with isomorphic direct sums of the `F (P x) (Q x)` and of the
`F (P' y) (Q' y)` have the same sum of tensors of classes. -/
theorem sum_of_tmul_of_eq_of_iso_biproduct_of_isLocalRing (F : C₁ → C₂ → C₃)
    (hloc : ∀ (P : C₁) (Q : C₂), IsLocalRing (End P) → IsLocalRing (End Q) →
      IsLocalRing (End (F P Q)))
    (hpair : ∀ (P P' : C₁) (Q Q' : C₂), IsLocalRing (End P) → IsLocalRing (End P') →
      IsLocalRing (End Q) → IsLocalRing (End Q') → Nonempty (F P Q ≅ F P' Q') →
      ∃ r : ℤ, Nonempty (P ≅ P'⟦r⟧) ∧ Nonempty (Q ≅ Q'⟦-r⟧))
    {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → C₁) (Q : ι → C₂) (P' : κ → C₁) (Q' : κ → C₂)
    (hP : ∀ x, IsLocalRing (End (P x))) (hQ : ∀ x, IsLocalRing (End (Q x)))
    (hP' : ∀ y, IsLocalRing (End (P' y))) (hQ' : ∀ y, IsLocalRing (End (Q' y)))
    (e : (⨁ fun x => F (P x) (Q x)) ≅ ⨁ fun y => F (P' y) (Q' y)) :
    ∑ x, of (P x) ⊗ₜ[LaurentPolynomial ℤ] of (Q x) =
      ∑ y, of (P' y) ⊗ₜ[LaurentPolynomial ℤ] of (Q' y) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_iso_biproduct_of_isLocalRing_of_fintype
    (fun x => F (P x) (Q x)) (fun y => F (P' y) (Q' y)) (fun x => hloc _ _ (hP x) (hQ x))
    (fun y => hloc _ _ (hP' y) (hQ' y)) e
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  obtain ⟨r, ⟨e₁⟩, ⟨e₂⟩⟩ := hpair _ _ _ _ (hP x) (hP' (σ x)) (hQ x) (hQ' (σ x)) (hσ x)
  exact of_tmul_of_eq_of_iso_shift e₁ e₂

/-- Splitting the factors: for an operation `F` on objects that is additive in both variables
up to isomorphism and a finite family `(M a, N a)` of pairs whose members are finite direct sums
of objects with local endomorphism rings, the direct sum of the `F (M a) (N a)` is a direct sum
of objects `F (P x) (Q x)` with `P x`, `Q x` of local endomorphism ring, and the sum of the
tensors of classes is unchanged. -/
theorem exists_isLocalRing_family_of_biproduct (F : C₁ → C₂ → C₃)
    (hcongr : ∀ {M M' : C₁} {N N' : C₂}, (M ≅ M') → (N ≅ N') → Nonempty (F M N ≅ F M' N'))
    (hadd : ∀ {m n : ℕ} (S : Fin m → C₁) (T : Fin n → C₂),
      Nonempty (F (⨁ S) (⨁ T) ≅ ⨁ fun x : Fin m × Fin n => F (S x.1) (T x.2)))
    (hdec₁ : ∀ X : C₁, ∃ (n : ℕ) (S : Fin n → C₁),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hdec₂ : ∀ X : C₂, ∃ (n : ℕ) (S : Fin n → C₂),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    {m : ℕ} (M : Fin m → C₁) (N : Fin m → C₂) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → C₁) (Q : ι → C₂),
      (∀ x, IsLocalRing (End (P x))) ∧ (∀ x, IsLocalRing (End (Q x))) ∧
      Nonempty ((⨁ fun a => F (M a) (N a)) ≅ ⨁ fun x => F (P x) (Q x)) ∧
      ∑ a, of (M a) ⊗ₜ[LaurentPolynomial ℤ] of (N a) =
        ∑ x, of (P x) ⊗ₜ[LaurentPolynomial ℤ] of (Q x) := by
  choose p P hP eM using fun a => hdec₁ (M a)
  choose q Q hQ eN using fun a => hdec₂ (N a)
  refine ⟨Σ a : Fin m, Fin (p a) × Fin (q a), inferInstance, fun x => P x.1 x.2.1,
    fun x => Q x.1 x.2.2, fun x => hP _ _, fun x => hQ _ _, ⟨?_⟩, ?_⟩
  · exact biproduct.mapIso (fun a => (hcongr (eM a).some (eN a).some).some ≪≫
        (hadd (P a) (Q a)).some) ≪≫
      biproductBiproductIso (fun a : Fin m => Fin (p a) × Fin (q a))
        (fun a x => F (P a x.1) (Q a x.2))
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [of_iso (eM a).some, of_iso (eN a).some, of_biproduct, of_biproduct, TensorProduct.sum_tmul,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.tmul_sum _ _ _

/-- **Classes of direct sums of outer products.** Let `F` be an operation on the objects of
two additive categories with shifts, with values in an additive category, additive in both
variables up to isomorphism, such
that every object of the two categories is a finite direct sum of objects with local
endomorphism rings, `F P Q` has a local endomorphism ring when `P` and `Q` have, and
`F P Q ≅ F P' Q'` for such objects only if `P ≅ P'⟦r⟧` and `Q ≅ Q'⟦-r⟧` for some `r`. If the
direct sums of the `F (M a) (N a)` and of the `F (M' b) (N' b)` are isomorphic, for two finite
families of pairs of objects, then `∑ a, [M a] ⊗ [N a] = ∑ b, [M' b] ⊗ [N' b]` in the tensor
product over `ℤ[T;T⁻¹]` of the two split Grothendieck groups. -/
theorem sum_of_tmul_of_eq_of_iso_biproduct (F : C₁ → C₂ → C₃)
    (hcongr : ∀ {M M' : C₁} {N N' : C₂}, (M ≅ M') → (N ≅ N') → Nonempty (F M N ≅ F M' N'))
    (hadd : ∀ {m n : ℕ} (S : Fin m → C₁) (T : Fin n → C₂),
      Nonempty (F (⨁ S) (⨁ T) ≅ ⨁ fun x : Fin m × Fin n => F (S x.1) (T x.2)))
    (hdec₁ : ∀ X : C₁, ∃ (n : ℕ) (S : Fin n → C₁),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hdec₂ : ∀ X : C₂, ∃ (n : ℕ) (S : Fin n → C₂),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hloc : ∀ (P : C₁) (Q : C₂), IsLocalRing (End P) → IsLocalRing (End Q) →
      IsLocalRing (End (F P Q)))
    (hpair : ∀ (P P' : C₁) (Q Q' : C₂), IsLocalRing (End P) → IsLocalRing (End P') →
      IsLocalRing (End Q) → IsLocalRing (End Q') → Nonempty (F P Q ≅ F P' Q') →
      ∃ r : ℤ, Nonempty (P ≅ P'⟦r⟧) ∧ Nonempty (Q ≅ Q'⟦-r⟧))
    {m n : ℕ} (M : Fin m → C₁) (N : Fin m → C₂) (M' : Fin n → C₁) (N' : Fin n → C₂)
    (e : (⨁ fun a => F (M a) (N a)) ≅ ⨁ fun b => F (M' b) (N' b)) :
    ∑ a, of (M a) ⊗ₜ[LaurentPolynomial ℤ] of (N a) =
      ∑ b, of (M' b) ⊗ₜ[LaurentPolynomial ℤ] of (N' b) := by
  obtain ⟨ι, _, P, Q, hP, hQ, ⟨e₁⟩, h₁⟩ :=
    exists_isLocalRing_family_of_biproduct F hcongr hadd hdec₁ hdec₂ M N
  obtain ⟨κ, _, P', Q', hP', hQ', ⟨e₂⟩, h₂⟩ :=
    exists_isLocalRing_family_of_biproduct F hcongr hadd hdec₁ hdec₂ M' N'
  rw [h₁, h₂]
  exact sum_of_tmul_of_eq_of_iso_biproduct_of_isLocalRing F hloc hpair P Q P' Q' hP hQ hP' hQ'
    (e₁.symm ≪≫ e ≪≫ e₂)

end KTheory.SplitK0
