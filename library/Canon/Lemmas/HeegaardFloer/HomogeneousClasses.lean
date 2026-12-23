/-
Homogeneous classes in the homology of a graded endomorphism.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.DirectSum.Basic

/-!
# Homogeneous classes

Let `δ` lower the degree of the basis of a free module by one and commute with `U`.  A cycle is
the sum of its homogeneous parts, each of which is a cycle, so the pieces decompose the homology.
Over a domain a class that no scalar kills has a homogeneous part with the same property.

## Main results

* `HeegaardFloer.PolynomialHomology.isInternal_homologyPiece`.
* `HeegaardFloer.PolynomialHomology.eq_zero_of_sum_eq_zero`.
* `HeegaardFloer.PolynomialHomology.exists_mem_piece_forall_C_smul_ne_zero`.
-/

open scoped Polynomial DirectSum
open Polynomial FloerAnalysis.PolynomialHomology

noncomputable section

namespace HeegaardFloer.PolynomialHomology

variable {R : Type*} [CommRing R] {B : Type*} {U δ : Module.End R (B →₀ R)} {gr : B → ℤ}

/-- The endomorphism `δ` has degree `-1` for `gr`. -/
def LowersByOne (δ : Module.End R (B →₀ R)) (gr : B → ℤ) : Prop :=
  ∀ b b', δ (Finsupp.single b 1) b' ≠ 0 → gr b' = gr b - 1

open Classical in
/-- An endomorphism of degree `-1` commutes with taking the part of a degree. -/
theorem LowersByOne.map_filter (hδ : LowersByOne δ gr) (v : B →₀ R) (k : ℤ) :
    δ (v.filter fun b => gr b = k) = (δ v).filter fun b => gr b = k - 1 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single b r =>
    ext b'
    have hb : δ (Finsupp.single b r) b' ≠ 0 → gr b' = gr b - 1 := fun h => hδ b b' fun h0 => h <| by
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, h0, smul_zero]
    rw [Finsupp.filter_apply]
    by_cases h1 : gr b = k
    · rw [Finsupp.filter_single_of_pos (fun b => gr b = k) h1]
      split_ifs with h2
      · rfl
      · by_contra h
        exact h2 (by rw [hb h]; omega)
    · rw [Finsupp.filter_single_of_neg (fun b => gr b = k) h1, map_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      split_ifs with h2
      · by_contra h
        exact h1 (by have := hb (Ne.symm h); omega)
      · rfl

open Classical in
/-- The part of degree `k` of a cycle is a cycle. -/
theorem LowersByOne.filter_cycle (hδ : LowersByOne δ gr) {v : B →₀ R} (hv : δ v = 0) (k : ℤ) :
    δ (v.filter fun b => gr b = k) = 0 := by
  rw [hδ.map_filter, hv, Finsupp.filter_zero]

/-- The part of degree `k` of a finitely supported function lies in degree `k`. -/
theorem filter_mem_supported (v : B →₀ R) (k : ℤ) [DecidablePred fun b => gr b = k] :
    (v.filter fun b => gr b = k) ∈ Finsupp.supported R R {b | gr b = k} :=
  (Finsupp.mem_supported' R _).2 fun _ hb => Finsupp.filter_apply_neg _ _ hb

/-- The class of a sum of cycles. -/
theorem cycleClass_sum {ι : Type*} (h : Commute U δ) (s : Finset ι) (v : ι → B →₀ R)
    (hv : ∀ i, δ (v i) = 0) :
    ∑ i ∈ s, cycleClass h (v i) (hv i) =
      cycleClass h (∑ i ∈ s, v i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hv i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ((cycleClass_eq_zero h).2 (zero_mem _)).symm
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    rfl

open Classical in
/-- **The pieces are independent**: homogeneous classes of different degrees with sum zero are
zero. -/
theorem eq_zero_of_sum_eq_zero (h : Commute U δ) (hδ : LowersByOne δ gr) {s : Finset ℤ}
    {x : ℤ → polynomialHomology U δ} (hx : ∀ j ∈ s, x j ∈ homologyPiece U δ gr j)
    (hsum : ∑ j ∈ s, x j = 0) {k : ℤ} (hk : k ∈ s) : x k = 0 := by
  have hrep : ∀ j, ∃ (v : B →₀ R) (hv : δ v = 0),
      v ∈ Finsupp.supported R R {b | gr b = j} ∧ (j ∈ s → cycleClass h v hv = x j) := fun j => by
    by_cases hj : j ∈ s
    · obtain ⟨v, hv, hs, e⟩ := exists_of_mem_piece h (hx j hj)
      exact ⟨v, hv, hs, fun _ => e⟩
    · exact ⟨0, map_zero δ, zero_mem _, fun h' => absurd h' hj⟩
  choose v hv hs hcl using hrep
  rw [← hcl k hk, cycleClass_eq_zero]
  have h0 : ∑ j ∈ s, cycleClass h (v j) (hv j) = 0 :=
    (Finset.sum_congr rfl fun j hj => hcl j hj).trans hsum
  rw [cycleClass_sum, cycleClass_eq_zero] at h0
  obtain ⟨u, hu⟩ := h0
  refine ⟨u.filter fun b => gr b = k + 1, ?_⟩
  rw [hδ.map_filter, hu, add_sub_cancel_right]
  ext b
  by_cases hb : gr b = k
  · rw [Finsupp.filter_apply_pos (fun b => gr b = k) _ hb, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem k hk]
    exact fun j _ hj => (Finsupp.mem_supported' R _).1 (hs j) b fun e => hj (e.symm.trans hb)
  · rw [Finsupp.filter_apply_neg (fun b => gr b = k) _ hb]
    exact ((Finsupp.mem_supported' R _).1 (hs k) b hb).symm

open Classical in
/-- **Every class is the sum of homogeneous ones.** -/
theorem exists_sum_homogeneous (h : Commute U δ) (hδ : LowersByOne δ gr)
    (x : polynomialHomology U δ) :
    ∃ (s : Finset ℤ) (y : ℤ → polynomialHomology U δ),
      (∀ j, y j ∈ homologyPiece U δ gr j) ∧ ∑ j ∈ s, y j = x := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h x
  refine ⟨v.support.image gr, fun j => cycleClass h _ (hδ.filter_cycle hv j),
    fun j => cycleClass_mem_piece h (filter_mem_supported v j), ?_⟩
  rw [cycleClass_sum]
  congr 1
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : b ∈ v.support
  · rw [Finset.sum_eq_single_of_mem (gr b) (Finset.mem_image_of_mem gr hb)
      fun j _ hj => Finsupp.filter_apply_neg (fun b => gr b = j) _ (Ne.symm hj)]
    exact Finsupp.filter_apply_pos (fun b' => gr b' = gr b) _ rfl
  · rw [Finsupp.notMem_support_iff.1 hb]
    exact Finset.sum_eq_zero fun j _ => by simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.1 hb]

/-- **The homology is the direct sum of its pieces.** -/
theorem isInternal_homologyPiece (h : Commute U δ) (hδ : LowersByOne δ gr) :
    DirectSum.IsInternal (homologyPiece U δ gr) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hf
    refine DFinsupp.ext fun k => ?_
    by_cases hk : k ∈ DFinsupp.support f
    · exact Subtype.ext (eq_zero_of_sum_eq_zero h hδ (x := fun j => (f j : polynomialHomology U δ))
        (fun j _ => (f j).2) hf hk)
    · exact DFinsupp.notMem_support_iff.1 hk
  · intro x
    obtain ⟨s, y, hy, rfl⟩ := exists_sum_homogeneous h hδ x
    exact ⟨∑ j ∈ s, DirectSum.of (fun k => homologyPiece U δ gr k) j ⟨y j, hy j⟩, by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => DirectSum.coeAddMonoidHom_of _ _ _⟩

/-- A scalar keeps the degree of a class. -/
theorem C_smul_mem_piece (h : Commute U δ) (r : R) {k : ℤ} {x : polynomialHomology U δ}
    (hx : x ∈ homologyPiece U δ gr k) : C r • x ∈ homologyPiece U δ gr k := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h hx
  rw [C_smul_cycleClass h r v hv]
  exact cycleClass_mem_piece h (Submodule.smul_mem _ r hs)

/-- **A class that no scalar kills has a homogeneous part that no scalar kills.** -/
theorem exists_mem_piece_forall_C_smul_ne_zero [_root_.IsDomain R] (h : Commute U δ)
    (hδ : LowersByOne δ gr) {x : polynomialHomology U δ} (hx : ∀ r : R, r ≠ 0 → C r • x ≠ 0) :
    ∃ (k : ℤ) (y : polynomialHomology U δ), y ∈ homologyPiece U δ gr k ∧
      ∀ r : R, r ≠ 0 → C r • y ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨s, y, hy, rfl⟩ := exists_sum_homogeneous h hδ x
  choose r hr hkill using fun j => hno j (y j) (hy j)
  refine hx (∏ j ∈ s, r j) (Finset.prod_ne_zero_iff.2 fun j _ => hr j) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.prod_erase_mul s r hj, map_mul, mul_smul, hkill, smul_zero]

end HeegaardFloer.PolynomialHomology

end
