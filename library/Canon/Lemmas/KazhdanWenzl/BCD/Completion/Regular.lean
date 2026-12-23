import Canon.Lemmas.TensorCat.EndRing
import Canon.Lemmas.LinearGenerators.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Regularity from the generators

Let the family `G` generate the linear category `E` under finite sums and summands. If the
endomorphisms of each member are regular and composition pairs the morphisms between two members
without kernel, then all morphisms of `E` are regular: `f ≫ g ≫ f = f` for some `g`, as soon as
`E` has binary biproducts and finite-dimensional spaces of morphisms.

* `CategoryTheory.GeneratesSummands.jacobson_end_eq_bot`: the radical of every endomorphism ring
  vanishes.
* `CategoryTheory.GeneratesSummands.exists_comp_comp_eq`: every morphism is regular.
-/

universe w v u t

namespace CategoryTheory

open Limits

namespace GeneratesSummands

variable {E : Type u} [Category.{v} E] [Preadditive E] {J : Type t} {G : J → E}

/-- An element of the radical of an endomorphism ring has no nonzero entries between the members of
a generating family with regular endomorphisms and nondegenerate composition, so it vanishes. -/
theorem jacobson_end_eq_bot (h : GeneratesSummands G)
    (hreg : ∀ (i : J) (a : G i ⟶ G i), ∃ b, a ≫ b ≫ a = a)
    (hnd : ∀ {i j : J} (f : G i ⟶ G j), f ≠ 0 → ∃ g : G j ⟶ G i, f ≫ g ≠ 0) (Z : E) :
    Ring.jacobson (End Z) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  change (x : Z ⟶ Z) = 0
  -- all entries of `x` between members vanish
  have hentry : ∀ (i j : J) (s : G i ⟶ Z) (p : Z ⟶ G j), s ≫ x ≫ p = 0 := by
    intro i j s p
    by_contra hne
    obtain ⟨g, hg⟩ := hnd _ hne
    obtain ⟨b, hb⟩ := hreg i ((s ≫ x ≫ p) ≫ g)
    obtain ⟨w, hw⟩ : ∃ w : Z ⟶ G i, p ≫ g ≫ b = w := ⟨_, rfl⟩
    have hc : (s ≫ x ≫ w) ≫ (s ≫ x ≫ w) = s ≫ x ≫ w := by
      have := congrArg (fun t => t ≫ b) hb
      rw [← hw]
      simpa only [Category.assoc] using this
    -- `y` lies in the radical and satisfies `y ^ 3 = y ^ 2`
    obtain ⟨y, hy⟩ : ∃ y : End Z, (x ≫ w ≫ s : Z ⟶ Z) = y := ⟨_, rfl⟩
    have hyJ : y ∈ Ring.jacobson (End Z) := by
      rw [← hy]
      exact Ideal.mul_mem_left (Ring.jacobson (End Z)) (show End Z from w ≫ s) hx
    have hcube : y * (y * y) = y * y := by
      rw [← hy]
      simp only [End.mul_def, Category.assoc] at hc ⊢
      rw [reassoc_of% hc]
    have hsq : y * y = 0 := by
      rw [← Ideal.jacobson_bot] at hyJ
      obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hyJ (-1)
      have hz' : z * (1 - y) = 1 := by
        rw [Submodule.mem_bot, sub_eq_zero] at hz
        refine Eq.trans ?_ hz
        rw [mul_sub, mul_one, mul_neg, mul_one, neg_mul, neg_add_eq_sub]
      calc y * y = z * (1 - y) * (y * y) := by rw [hz', one_mul]
        _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hcube, sub_self, mul_zero]
    have hzero : s ≫ x ≫ w = 0 := by
      calc s ≫ x ≫ w = (s ≫ x ≫ w) ≫ (s ≫ x ≫ w) ≫ (s ≫ x ≫ w) := by rw [hc, hc]
        _ = s ≫ ((x ≫ w ≫ s) ≫ (x ≫ w ≫ s)) ≫ x ≫ w := by simp only [Category.assoc]
        _ = 0 := by
          rw [hy]
          have : (y ≫ y : Z ⟶ Z) = 0 := hsq
          rw [this, zero_comp, comp_zero]
    refine hg ?_
    rw [← hb]
    have : ((s ≫ x ≫ p) ≫ g) ≫ b = 0 := by simpa only [Category.assoc, ← hw] using hzero
    rw [← Category.assoc, this, zero_comp]
  obtain ⟨n, j, p, s, hps⟩ := h Z
  calc (x : Z ⟶ Z) = (∑ a, p a ≫ s a) ≫ (x : Z ⟶ Z) ≫ ∑ b, p b ≫ s b := by
        rw [hps, Category.id_comp, Category.comp_id]
    _ = ∑ a, ∑ b, p a ≫ (s a ≫ (x : Z ⟶ Z) ≫ p b) ≫ s b := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [hentry, zero_comp, comp_zero]

variable (k : Type w) [Field k] [Linear k E] [HasBinaryBiproducts E]

/-- A linear category with binary biproducts and finite-dimensional spaces of morphisms has only
regular morphisms if a generating family has regular endomorphisms and nondegenerate
composition. -/
theorem exists_comp_comp_eq (h : GeneratesSummands G)
    (hfin : ∀ X Y : E, Module.Finite k (X ⟶ Y))
    (hreg : ∀ (i : J) (a : G i ⟶ G i), ∃ b, a ≫ b ≫ a = a)
    (hnd : ∀ {i j : J} (f : G i ⟶ G j), f ≠ 0 → ∃ g : G j ⟶ G i, f ≫ g ≠ 0)
    {X Y : E} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have : Module.Finite k (End (X ⊞ Y)) := hfin _ _
  have : IsArtinianRing (End (X ⊞ Y)) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (End (X ⊞ Y)) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (jacobson_end_eq_bot h hreg hnd _)
  obtain ⟨b, hb⟩ := TensorCat.exists_mul_mul_eq_of_isSemisimpleRing (R := End (X ⊞ Y))
    (biprod.fst ≫ f ≫ biprod.inr)
  refine ⟨biprod.inr ≫ b ≫ biprod.fst, ?_⟩
  have h2 := congrArg (fun t : X ⊞ Y ⟶ X ⊞ Y => biprod.inl ≫ t ≫ biprod.snd) hb
  simp only [End.mul_def, Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd,
    Category.comp_id] at h2
  simpa only [Category.assoc] using h2

end GeneratesSummands

end CategoryTheory
