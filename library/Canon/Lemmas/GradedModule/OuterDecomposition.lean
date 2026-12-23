import Canon.Lemmas.CategoryTheory.KrullSchmidt.Retract
import Canon.Lemmas.GradedModule.OuterLocal
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.GradedModule.OuterShift
import Canon.Lemmas.GradedModule.RetractRegular
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.GradedModule.TensorGradingLaurentian
import Canon.Lemmas.KTheory.AmbientKrullSchmidt

/-!
# Projective graded modules over a tensor product of graded algebras

Let `A` and `B` be graded algebras over a field `k` that are bounded below with
finite-dimensional pieces and split. Every finitely generated projective graded module over
`A ⊗ B` is a finite direct sum of outer tensor products `M ⊠ N` of finitely generated
projective graded modules over `A` and over `B` with local endomorphism rings.

The module is a finite direct sum of modules with local endomorphism rings, each of which is a
retract of a sum of shifts of the regular module `A ⊗ B = A ⊠ B`. A shift of the regular module
is a direct sum of outer products of modules with local endomorphism rings, and such an outer
product has a local endomorphism ring, so that the exchange property applies.

## Main results

* `CategoryTheory.exists_retract_of_retract_biproduct_of_isLocalRing`: an object with local
  endomorphism ring that is a retract of a finite direct sum is a retract of a summand.
* `GradedModuleCatB.exists_iso_shift_regular_biproduct_outer`: the decomposition of the shifts
  of the regular module of `A ⊗ B`.
* `GradedModuleCatB.exists_iso_biproduct_outer`: the decomposition of a finitely generated
  projective graded module over `A ⊗ B`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object with local endomorphism ring that is a retract of a finite direct sum is a retract
of one of the summands. -/
theorem exists_retract_of_retract_biproduct_of_isLocalRing [HasFiniteBiproducts C] {n : ℕ}
    (Z : Fin n → C) {X : C} (hX : IsLocalRing (End X)) (i : X ⟶ ⨁ Z) (p : (⨁ Z) ⟶ X)
    (h : i ≫ p = 𝟙 X) : ∃ (j : Fin n) (i' : X ⟶ Z j) (p' : Z j ⟶ X), i' ≫ p' = 𝟙 X := by
  have hsum : ∑ j, (i ≫ biproduct.π Z j) ≫ biproduct.ι Z j ≫ p = 𝟙 X := by
    have h1 : i ≫ 𝟙 (⨁ Z) ≫ p = 𝟙 X := by rw [Category.id_comp, h]
    rw [← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  have hiso : IsIso (∑ j, (i ≫ biproduct.π Z j) ≫ biproduct.ι Z j ≫ p) := by
    rw [hsum]
    infer_instance
  obtain ⟨j, -, hj⟩ := exists_isIso_of_isIso_sum_of_isLocalRing hX Finset.univ _ hiso
  exact ⟨j, i ≫ biproduct.π Z j,
    (biproduct.ι Z j ≫ p) ≫ inv ((i ≫ biproduct.π Z j) ≫ biproduct.ι Z j ≫ p),
    by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ]

/-- A shift of the regular module over `A ⊗ B` is a finite direct sum of outer products of
finitely generated projectives with local endomorphism rings. -/
theorem exists_iso_shift_regular_biproduct_outer (hfinA : ∀ m, Module.Finite k (𝒜 m))
    (hfinB : ∀ m, Module.Finite k (ℬ m)) (d : ℤ) :
    ∃ (a b : ℕ) (P : Fin a → GradedModuleCatB 𝒜) (Q : Fin b → GradedModuleCatB ℬ),
      (∀ i, isFGProjective 𝒜 (P i)) ∧ (∀ j, isFGProjective ℬ (Q j)) ∧
      (∀ i, IsLocalRing (End (P i))) ∧ (∀ j, IsLocalRing (End (Q j))) ∧
      Nonempty ((regular (Submodule.tensorGrading 𝒜 ℬ)).shift d ≅
        ⨁ fun p : Fin a × Fin b => outer (P p.1) (Q p.2)) := by
  obtain ⟨a, P, hP, hlocP, ⟨eP⟩⟩ := exists_iso_biproduct_of_isFGProjective hfinA
    ((isFGProjective_shift_iff d (regular 𝒜)).2 isFGProjective_regular)
  obtain ⟨b, Q, hQ, hlocQ, ⟨eQ⟩⟩ := exists_iso_biproduct_of_isFGProjective hfinB
    ((isFGProjective_shift_iff 0 (regular ℬ)).2 isFGProjective_regular)
  obtain ⟨e₁⟩ := nonempty_outer_regular_iso (𝒜 := 𝒜) (ℬ := ℬ)
  obtain ⟨e₂⟩ := nonempty_outer_shift_iso (regular 𝒜) (regular ℬ) d 0
  obtain ⟨e₃⟩ := nonempty_outer_iso eP eQ
  obtain ⟨e₄⟩ := nonempty_outer_biproduct_iso P Q
  rw [add_zero] at e₂
  exact ⟨a, b, P, Q, hP, hQ, hlocP, hlocQ,
    ⟨((CategoryTheory.shiftFunctor _ d).mapIso e₁).symm ≪≫ e₂.symm ≪≫ e₃ ≪≫ e₄⟩⟩

/-- **Every finitely generated projective graded module over `A ⊗ B` is a finite direct sum of
outer products** of finitely generated projectives with local endomorphism rings, over split
Laurentian algebras. -/
theorem exists_iso_biproduct_outer (hA : IsSplit k 𝒜) (hB : IsSplit k ℬ)
    (hbddA : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥) (hfinA : ∀ m, Module.Finite k (𝒜 m))
    (hbddB : ∃ m₀ : ℤ, ∀ m < m₀, ℬ m = ⊥) (hfinB : ∀ m, Module.Finite k (ℬ m))
    (Y : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (hY : isFGProjective (Submodule.tensorGrading 𝒜 ℬ) Y) :
    ∃ (n : ℕ) (M : Fin n → GradedModuleCatB 𝒜) (N : Fin n → GradedModuleCatB ℬ),
      (∀ a, isFGProjective 𝒜 (M a)) ∧ (∀ a, isFGProjective ℬ (N a)) ∧
      (∀ a, IsLocalRing (End (M a))) ∧ (∀ a, IsLocalRing (End (N a))) ∧
      Nonempty (Y ≅ ⨁ fun a => outer (M a) (N a)) := by
  obtain ⟨n, S, hS, hlocS, ⟨eY⟩⟩ := exists_iso_biproduct_of_isFGProjective
    (tensorGrading_laurentian hbddA hfinA hbddB hfinB).2 hY
  have key : ∀ c : Fin n, ∃ (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ),
      isFGProjective 𝒜 M ∧ isFGProjective ℬ N ∧ IsLocalRing (End M) ∧ IsLocalRing (End N) ∧
      Nonempty (S c ≅ outer M N) := by
    intro c
    obtain ⟨m, d, i, p, hip⟩ := exists_retract_biproduct_shift_regular (S c) (hS c)
    obtain ⟨j, i', p', hip'⟩ :=
      exists_retract_of_retract_biproduct_of_isLocalRing _ (hlocS c) i p hip
    obtain ⟨a, b, P, Q, hP, hQ, hlocP, hlocQ, ⟨e⟩⟩ :=
      exists_iso_shift_regular_biproduct_outer hfinA hfinB (d j)
    have e' := e ≪≫ (biproduct.reindex finProdFinEquiv.symm
      (fun p : Fin a × Fin b => outer (P p.1) (Q p.2))).symm
    obtain ⟨l, ⟨f⟩⟩ := exists_iso_of_retract_biproduct_of_isLocalRing _
      (fun l => isLocalRing_end_outer hA hB hbddA hfinA hbddB hfinB (hP _) (hQ _) (hlocP _)
        (hlocQ _)) (hlocS c) (i' ≫ e'.hom) (e'.inv ≫ p')
      (by rw [Category.assoc, e'.hom_inv_id_assoc, hip'])
    exact ⟨_, _, hP _, hQ _, hlocP _, hlocQ _, ⟨f⟩⟩
  choose M N hM hN hlocM hlocN hiso using key
  exact ⟨n, M, N, hM, hN, hlocM, hlocN,
    ⟨eY ≪≫ biproduct.mapIso fun c => (hiso c).some⟩⟩

end GradedModuleCatB
