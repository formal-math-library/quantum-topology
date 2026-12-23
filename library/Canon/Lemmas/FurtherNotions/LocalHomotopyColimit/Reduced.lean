/-
Coefficients that vanish if the cuts in a blob are removed.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Chains
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Reduced coefficients

## Main definitions

* `FurtherNotions.LocalHocolim.reduce E`: the product over the blobs `B` of `E` of the differences of
  the identity and the removal of the cuts in `B`.
-/

open CategoryTheory FurtherProofs.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  {F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {E : Finset (Blob C)} {B : Blob C}
  {w : Total F}

/-- The product of the differences of the identity and the removal of the cuts in a blob. -/
def reduce (E : Finset (Blob C)) : Total F →ₗ[K] Total F :=
  ∑ T ∈ E.powerset, (-1 : K) ^ T.card • glue (⋃ B ∈ T, B.interior)

theorem reduce_apply (E : Finset (Blob C)) (w : Total F) :
    reduce E w = ∑ T ∈ E.powerset, (-1 : K) ^ T.card • glue (⋃ B ∈ T, B.interior) w := by
  rw [reduce, LinearMap.sum_apply]
  rfl

theorem reduce_empty (w : Total F) : reduce ∅ w = w := by
  rw [reduce_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
    one_smul]
  exact glue_eq_self fun _ _ => by simp

theorem reduce_insert (hB : B ∉ E) (w : Total F) :
    reduce (insert B E) w = reduce E w - glue B.interior (reduce E w) := by
  rw [reduce_apply, Finset.sum_powerset_insert hB, reduce_apply, map_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun T hT => ?_)
  rw [Finset.card_insert_of_notMem fun h => hB (Finset.mem_powerset.1 hT h), pow_succ, mul_neg_one,
    neg_smul, map_smul, glue_glue, Finset.set_biUnion_insert, Set.union_comm]

theorem reduce_glue (U : Set C) (w : Total F) : reduce E (glue U w) = glue U (reduce E w) := by
  rw [reduce_apply, reduce_apply, map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [map_smul, glue_comm]

theorem reduce_inner (w : Total F) : reduce E (inner w) = inner (reduce E w) := by
  rw [reduce_apply, reduce_apply, map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [map_smul, inner_glue]

theorem reduce_sign (w : Total F) : reduce E (sign w) = sign (reduce E w) := by
  rw [reduce_apply, reduce_apply, map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [map_smul, sign_glue]

theorem reduce_erase (hB : B ∈ E) (w : Total F) :
    reduce E w = reduce (E.erase B) w - glue B.interior (reduce (E.erase B) w) := by
  rw [← reduce_insert (Finset.notMem_erase B E), Finset.insert_erase hB]

theorem glue_reduce (hB : B ∈ E) (w : Total F) : glue B.interior (reduce E w) = 0 := by
  rw [reduce_erase hB, map_sub, glue_self, sub_self]

theorem reduce_eq_self (h : ∀ B ∈ E, glue B.interior w = 0) : reduce E w = w := by
  induction E using Finset.induction_on with
  | empty => exact reduce_empty w
  | insert B E hB ih =>
    rw [Finset.forall_mem_insert] at h
    rw [reduce_insert hB, ih h.2, h.1, sub_zero]

/-- The components with a cut in each blob stay. -/
theorem reduce_apply_of_forall {i : Cuts C × ℕ} (h : ∀ B ∈ E, ∃ t ∈ i.1.1, t ∈ B.interior)
    (w : Total F) : reduce E w i = w i := by
  induction E using Finset.induction_on with
  | empty => rw [reduce_empty]
  | insert B E hB ih =>
    rw [Finset.forall_mem_insert] at h
    have h0 : glue B.interior (reduce E w) i = 0 := by
      by_contra h0
      obtain ⟨t, ht, htB⟩ := h.1
      exact glue_mem_supportedOn (p := fun _ => True) (p' := fun i => ∀ t ∈ i.1.1, t ∉ B.interior)
        (fun _ _ _ _ _ ht => (mem_outside.1 ht).2) (fun _ _ => trivial) i h0 t ht htB
    rw [reduce_insert hB, DFinsupp.sub_apply, ih h.2, h0, sub_zero]

/-- Components without cuts in some blob become zero. -/
theorem reduce_eq_zero (hw : w ∈ supportedOn F fun i => ∃ B ∈ E, ∀ t ∈ i.1.1, t ∉ B.interior) :
    reduce E w = 0 := by
  refine (Submodule.mem_bot K).1 (map_mem_of_mem_supportedOn (fun i ⟨B, hB, h⟩ a => ?_) hw)
  rw [Submodule.mem_bot, reduce_erase hB, ← reduce_glue,
    glue_eq_self (single_mem_supportedOn h a), sub_self]

end FurtherNotions.LocalHocolim

end
