/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Morphisms.Birational
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Birational morphisms of affine schemes, and disjoint unions

A homomorphism of domains which becomes an isomorphism after one element is inverted gives a
birational morphism. So the normalisation of the cuspidal cubic is birational. The disjoint union
of `Y` with a non-empty scheme over `Y` is never birational over `Y`, although it is an isomorphism
over every open set that the second scheme misses.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Polynomial

namespace FurtherNotions.BirationalMorphism

section Affine

variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] (φ : A →+* B)

/-- A homomorphism of domains gives a birational morphism if it becomes an isomorphism after one
element is inverted. -/
theorem isBirational_specMap {a : A} (ha : φ a ≠ 0)
    (h : Function.Bijective (Localization.awayMap φ a)) :
    (Spec.map (CommRingCat.ofHom φ)).IsBirational := by
  have ha' : a ≠ 0 := fun h => ha (by rw [h, map_zero])
  refine ⟨PrimeSpectrum.basicOpen a, ?_, ?_, ?_⟩
  · exact (PrimeSpectrum.basicOpen a).isOpen.dense ⟨⊥, fun h => ha' h⟩
  · have : PreirreducibleSpace (Spec (CommRingCat.of B)) :=
      inferInstanceAs (PreirreducibleSpace (PrimeSpectrum B))
    exact (Opens.isOpen _).dense ⟨(⊥ : PrimeSpectrum B), fun h => ha h⟩
  · refine (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
      (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom φ) a)).2 ?_
    have : IsIso (CommRingCat.ofHom (Localization.awayMap φ a)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 h
    exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap φ a))))

/-- An inclusion of domains gives a birational morphism if the elements of the larger one are
fractions whose denominators are powers of one element of the smaller one. -/
theorem isBirational_of_forall_exists (hφ : Function.Injective φ) {a : A} (ha : a ≠ 0)
    (h : ∀ b, ∃ (c : A) (n : ℕ), φ c = φ a ^ n * b) :
    (Spec.map (CommRingCat.ofHom φ)).IsBirational := by
  refine isBirational_specMap φ (a := a) (fun h => ha (hφ (h.trans (map_zero φ).symm)))
    ⟨Localization.awayMap_injective_iff.2 fun b hb => ⟨0, ?_⟩,
      Localization.awayMap_surjective_iff.2 h⟩
  rw [hφ (hb.trans (map_zero φ).symm), mul_zero]

end Affine

section Cusp

variable (k : Type u) [Field k]

/-- The polynomials in `t²` and `t³` are those without a linear term. -/
theorem mem_adjoin_iff (p : k[X]) : p ∈ Algebra.adjoin k {X ^ 2, X ^ 3} ↔ p.coeff 1 = 0 := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp [coeff_X_pow]
    | algebraMap r => simp [algebraMap_eq]
    | add x y _ _ hx hy => rw [coeff_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [mul_coeff_one, hx, hy]; simp
  · intro hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine sum_mem fun i hi => ?_
    have hi1 : i ≠ 1 := fun h => (mem_support_iff.1 hi) (h ▸ hp)
    obtain ⟨a, b, rfl⟩ : ∃ a b, i = 2 * a + 3 * b := by
      rcases i.even_or_odd' with ⟨c, rfl | rfl⟩
      · exact ⟨c, 0, by ring⟩
      · exact ⟨c - 1, 1, by omega⟩
    rw [pow_add, pow_mul, pow_mul, ← smul_eq_C_mul]
    exact Subalgebra.smul_mem _ (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _)) _

/-- The normalisation `𝔸¹ → Spec k[t², t³]` of the cuspidal cubic is birational. -/
theorem isBirational_normalisation : (Spec.map (CommRingCat.ofHom
    (algebraMap (Algebra.adjoin k {(X : k[X]) ^ 2, X ^ 3}) k[X]))).IsBirational := by
  refine isBirational_of_forall_exists _ Subtype.val_injective
    (a := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩)
    (fun h => pow_ne_zero 2 X_ne_zero (congrArg Subtype.val h)) fun p =>
      ⟨⟨X ^ 2 * p, (mem_adjoin_iff k _).2 (by rw [coeff_X_pow_mul']; simp)⟩, 1, ?_⟩
  rw [pow_one]; rfl

/-- The normalisation `𝔸¹ → Spec k[t², t³]` of the cuspidal cubic is not an isomorphism. -/
theorem not_isIso_normalisation : ¬ IsIso (Spec.map (CommRingCat.ofHom
    (algebraMap (Algebra.adjoin k {(X : k[X]) ^ 2, X ^ 3}) k[X]))) := by
  set φ := CommRingCat.ofHom (algebraMap (Algebra.adjoin k {(X : k[X]) ^ 2, X ^ 3}) k[X])
  intro (h : IsIso (Scheme.Spec.map φ.op))
  have := Spec.fullyFaithful.isIso_of_isIso_map φ.op
  have := isIso_of_op φ
  obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso φ).2 (X : k[X])
  have h1 := (mem_adjoin_iff k _).1 p.2
  rw [show (p : k[X]) = X from hp, coeff_X_one] at h1
  exact one_ne_zero h1

end Cusp

section DisjointUnion

variable {P Y : Scheme.{u}} (g : P ⟶ Y)

/-- Adding to `Y` a scheme over `Y` changes nothing over an open set that the scheme misses. -/
theorem isIso_restrict_coprodDesc {V : Y.Opens} (hV : ∀ p, g p ∉ V) :
    IsIso (coprod.desc (𝟙 Y) g ∣_ V) := by
  have h : IsIso ((coprod.inl : Y ⟶ Y ⨿ P) ∣_ coprod.desc (𝟙 Y) g ⁻¹ᵁ V) := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨fun ⟨x, hx⟩ => ?_⟩⟩
    rcases (isCompl_range_inl_inr Y P).codisjoint.top_le (Set.mem_univ x) with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨⟨y, hx⟩, Subtype.ext (morphismRestrict_base_coe ..)⟩
    · refine (hV p ?_).elim
      change coprod.desc (𝟙 Y) g (coprod.inr (X := Y) p) ∈ V at hx
      rwa [← Scheme.Hom.comp_apply, coprod.inr_desc] at hx
  have h' : IsIso ((coprod.inl ≫ coprod.desc (𝟙 Y) g) ∣_ V) := by
    rw [coprod.inl_desc]; infer_instance
  rw [morphismRestrict_comp] at h'
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h h'

/-- The disjoint union of `Y` and a non-empty scheme over `Y` is not birational over `Y`. -/
theorem not_isBirational_coprodDesc [Nonempty P] : ¬ (coprod.desc (𝟙 Y) g).IsBirational := by
  rintro ⟨V, -, hd, hi⟩
  obtain ⟨x, ⟨p, rfl⟩, hx⟩ := hd.inter_open_nonempty _
    (coprod.inr : P ⟶ Y ⨿ P).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  have hp : coprod.desc (𝟙 Y) g (coprod.inr (X := Y) p) = g p := by
    rw [← Scheme.Hom.comp_apply, coprod.inr_desc]
  have hq : coprod.desc (𝟙 Y) g (coprod.inl (Y := P) (g p)) = g p := by
    rw [← Scheme.Hom.comp_apply, coprod.inl_desc]; rfl
  have hy : coprod.inl (Y := P) (g p) ∈ coprod.desc (𝟙 Y) g ⁻¹ᵁ V := by
    change coprod.desc (𝟙 Y) g _ ∈ V
    rw [hq, ← hp]; exact hx
  refine inl_ne_inr Y P (g p) p (congrArg Subtype.val
    ((coprod.desc (𝟙 Y) g ∣_ V).isOpenEmbedding.injective
      (a₁ := ⟨_, hy⟩) (a₂ := ⟨_, hx⟩) (Subtype.ext ?_)))
  exact (morphismRestrict_base_coe _ V ⟨_, hy⟩).trans
    ((hq.trans hp.symm).trans (morphismRestrict_base_coe _ V ⟨_, hx⟩).symm)

end DisjointUnion

end FurtherNotions.BirationalMorphism
