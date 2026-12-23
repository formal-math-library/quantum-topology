/-
The degrees of a connected separable algebra of a graded category.
-/
import Canon.Lemmas.Bimod.GradedCopairing

/-!
# The degrees of a connected separable algebra of a graded category

Let `A` be a connected algebra of a category graded by a finite group `G`, with a central copairing
`b` such that `μ(b) = η`.  The degrees in which `A` has a non-zero part form a subgroup `H` of `G`,
and `μ(b_h) = η / |H|` for the part `b_h` of `b` whose first factor has degree `h`, for `h` in `H`
(`exists_subgroup_copairing`).
-/

universe w x v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonObj

namespace FurtherProofs.StrongFrobenius

open TensorCat TensorCat.Grading

variable {k : Type w} [Field k] {G : Type x} [Group G] [DecidableEq G] [Finite G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (γ : Grading G C) {A : C} [MonObj A]

/-- The degrees in which a connected algebra with a central copairing `b` with `μ(b) = η` has a
non-zero part form a subgroup `H`, and `μ(b_h) = η / |H|` for `h` in `H`. -/
theorem exists_subgroup_copairing (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) {b : 𝟙_ C ⟶ A ⊗ A}
    (hb : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hμ : b ≫ μ[A] = η[A]) :
    ∃ H : Subgroup G, (∀ g, g ∈ H ↔ γ.proj g A ≠ 0) ∧ (Nat.card H : k) ≠ 0 ∧
      ∀ h ∈ H, b ≫ γ.proj h A ▷ A ≫ μ[A] = (Nat.card H : k)⁻¹ • η[A] := by
  let _ : Fintype G := Fintype.ofFinite G
  have hη := one_ne_zero_of_finrank_eq_one (k := k) A hconn
  choose c hc using fun j : G =>
    exists_eq_smul_one_of_finrank_eq_one A hconn hη (b ≫ γ.proj j A ▷ A ≫ μ[A])
  have hsum := γ.sum_coeff_of_copairing hμ hη hc
  have hmul : ∀ {i : G}, γ.proj i A ≠ 0 → ∀ j, c j = c (i * j) := fun hi j =>
    γ.coeff_eq_of_proj_ne_zero hb hc hi j
  have hne : ∀ {i : G}, c i ≠ 0 → γ.proj i A ≠ 0 := fun {i} hi h0 => by
    have h := hc i
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero] at h
    exact (smul_ne_zero hi hη) h.symm
  have hne' : ∀ {i : G}, c i ≠ 0 → γ.proj i⁻¹ A ≠ 0 := fun {i} hi h0 => by
    have h := hc i
    rw [← Category.assoc, γ.comp_whiskerRight_proj, h0, MonoidalPreadditive.tensor_zero, comp_zero,
      zero_comp] at h
    exact (smul_ne_zero hi hη) h.symm
  have h1 : c 1 ≠ 0 := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have h := hmul (hne' hj) j
    rw [inv_mul_cancel] at h
    exact h ▸ hj
  have heq : ∀ {i : G}, γ.proj i A ≠ 0 → c i = c 1 := fun {i} hi => by
    rw [hmul hi 1, mul_one]
  let H : Subgroup G :=
    { carrier := {g | γ.proj g A ≠ 0}
      mul_mem' := fun {i j} hi hj => hne (by rw [← hmul hi j, heq hj]; exact h1)
      one_mem' := hne h1
      inv_mem' := fun {i} hi => hne (by
        rw [hmul hi i⁻¹, mul_inv_cancel]
        exact h1) }
  have hcard : (Nat.card H : k) * c 1 = 1 := by
    classical
    rw [← hsum, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi => ?_) fun h =>
      (heq h.2).symm
    by_contra hci
    exact hi ⟨⟨i, hne hci⟩, rfl⟩
  refine ⟨H, fun g => Iff.rfl, left_ne_zero_of_mul_eq_one hcard, fun h hh => ?_⟩
  rw [hc, heq hh, eq_inv_of_mul_eq_one_right hcard]

end FurtherProofs.StrongFrobenius
