/-
Finite colimits of semisimple categories.
-/
import Canon.Lemmas.FurtherProofs.CatC.SimpleBasis
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Colimits of semisimple categories

A semisimple category is the category of finite-dimensional vector spaces, one for every simple
object: a morphism is known by what it does to the morphisms out of the simple objects, and these
may be moved by any linear maps.

## Main results

* `FurtherProofs.CatC.IsSimpleBasis.exists_comp_eq`: morphisms with given values.
* `FurtherProofs.CatC.IsSimpleBasis.hasFiniteColimits`: a semisimple category with finitely many
  simple objects and finite sums has finite colimits.
-/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace FurtherProofs.CatC.IsSimpleBasis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {σ : Type w} {s : σ → C}
  (hs : IsSimpleBasis s)

include hs

/-- Morphisms that agree on the simple objects are equal. -/
theorem hom_ext {x y : C} {f g : x ⟶ y} (h : ∀ r (a : s r ⟶ x), a ≫ f = a ≫ g) : f = g := by
  obtain ⟨n, t, i, p, -, -, hx⟩ := hs.exists_sum x
  rw [← Category.id_comp f, ← Category.id_comp g, ← hx, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => by rw [Category.assoc, Category.assoc, h]

/-- Linear maps between the morphisms out of the simple objects come from a morphism. -/
theorem exists_comp_eq {x y : C} (φ : ∀ r, (s r ⟶ x) →ₗ[ℂ] (s r ⟶ y)) :
    ∃ g : x ⟶ y, ∀ r (a : s r ⟶ x), a ≫ g = φ r a := by
  obtain ⟨n, t, i, p, -, -, hx⟩ := hs.exists_sum x
  have hφ : ∀ {r r' : σ} (b : s r ⟶ s r') (a : s r' ⟶ x), b ≫ φ r' a = φ r (b ≫ a) := by
    intro r r' b a
    by_cases hr : r = r'
    · subst hr
      obtain ⟨z, rfl⟩ := hs.exists_smul r b
      simp
    · simp [hs.eq_zero r r' hr b]
  refine ⟨∑ k, p k ≫ φ (t k) (i k), fun r a => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun k _ => by rw [← Category.assoc, hφ],
    ← map_sum]
  simp only [Category.assoc, ← Preadditive.comp_sum, hx, Category.comp_id]

/-- The morphisms out of the simple objects are finite-dimensional. -/
theorem finite_hom (r : σ) (x : C) : Module.Finite ℂ (s r ⟶ x) := by
  classical
  obtain ⟨n, t, i, p, -, -, hx⟩ := hs.exists_sum x
  let b : Fin n → (s r ⟶ x) := fun k => if h : r = t k then eqToHom (congrArg s h) ≫ i k else 0
  refine ⟨⟨Finset.univ.image b, top_unique fun a _ => ?_⟩⟩
  rw [← Category.comp_id a, ← hx, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases h : r = t k
  · subst h
    obtain ⟨z, hz⟩ := hs.exists_smul _ (a ≫ p k)
    have hb : b k = i k := by simp [b]
    rw [← Category.assoc, hz, Linear.smul_comp, Category.id_comp, ← hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [← Category.assoc, hs.eq_zero r _ h (a ≫ p k), zero_comp]
    exact Submodule.zero_mem _

/-- **Semisimple categories with finitely many simple objects have finite colimits.** -/
theorem hasFiniteColimits [Finite σ] [HasFiniteCoproducts C] : HasFiniteColimits C := by
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := C)
  have : HasCokernels C := ⟨fun {x y} f => by
    have := hs.finite_hom
    let R : ∀ r, Submodule ℂ (s r ⟶ y) := fun r => LinearMap.range (Linear.rightComp ℂ (s r) f)
    let β := fun r => Module.finBasis ℂ ((s r ⟶ y) ⧸ R r)
    let K := Σ r, Fin (Module.finrank ℂ ((s r ⟶ y) ⧸ R r))
    choose l hl using fun k : K => (R k.1).mkQ_surjective (β k.1 k.2)
    let z := ∐ fun k : K => s k.1
    let ι : ∀ k : K, s k.1 ⟶ z := Sigma.ι fun k : K => s k.1
    let m : z ⟶ y := Sigma.desc l
    have hm : ∀ k, ι k ≫ m = l k := fun k => Sigma.ι_desc _ _
    obtain ⟨q, hq⟩ := hs.exists_comp_eq fun r =>
      ∑ j, (((β r).coord j) ∘ₗ (R r).mkQ).smulRight (ι ⟨r, j⟩)
    replace hq : ∀ r (a : s r ⟶ y), a ≫ q = ∑ j, (β r).coord j ((R r).mkQ a) • ι ⟨r, j⟩ :=
      fun r a => (hq r a).trans (by simp)
    have hmq : m ≫ q = 𝟙 z := Sigma.hom_ext _ _ fun k => by
      change ι k ≫ m ≫ q = ι k ≫ 𝟙 z
      rw [← Category.assoc, hm, hq, hl]
      exact (by simp [Finsupp.single_apply] : _ = ι ⟨k.1, k.2⟩).trans (Category.comp_id _).symm
    have hfq : f ≫ q = 0 := hs.hom_ext fun r a => by
      have h0 : (R r).mkQ (a ≫ f) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
      rw [← Category.assoc, hq, h0]
      simp
    refine ⟨⟨CokernelCofork.ofπ q hfq, CokernelCofork.IsColimit.ofπ q hfq (fun t _ => m ≫ t)
      (fun t ht => hs.hom_ext fun r a => ?_) fun t ht g hg => ?_⟩⟩
    · have hd : (R r).mkQ (a - ∑ j, (β r).coord j ((R r).mkQ a) • l ⟨r, j⟩) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        refine ((β r).sum_repr _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [map_smul, hl ⟨r, j⟩]
        rfl
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hd
      have h0 : (a - ∑ j, (β r).coord j ((R r).mkQ a) • l ⟨r, j⟩) ≫ t = 0 := by
        rw [← hb]
        change (b ≫ f) ≫ t = 0
        rw [Category.assoc, ht, comp_zero]
      rw [Preadditive.sub_comp, sub_eq_zero] at h0
      rw [h0, ← Category.assoc, hq, ← Category.assoc]
      simp only [Preadditive.sum_comp, Linear.smul_comp, hm]
    · rw [← hg, ← Category.assoc, hmq, Category.id_comp]⟩
  have := Preadditive.hasCoequalizers_of_hasCokernels (C := C)
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end FurtherProofs.CatC.IsSimpleBasis
