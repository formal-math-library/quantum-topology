import Canon.Lemmas.FurtherTheory.Webster.DotMonomials
import Canon.Lemmas.KLR.NilHeckeDual
import Canon.Lemmas.KLR.NilHeckeCorner

/-!
# The nilHecke ring with a truncated dot

Let all `n` strands have one colour. Where the `n`-th power of the first dot vanishes, an element
between two copies of the crossing `τ_{w_0}` of all strands is a multiple of `τ_{w_0}`: the
cyclotomic nilHecke ring of weight `n` is a matrix ring over the ground ring.

## Main results

* `FurtherTheory.Webster.exists_map_longCross_mul_eq_smul`: the line.
-/

universe u v

namespace FurtherTheory.Webster

open KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I} {i : I} (hi : ∀ x ∈ ν, x = i) {B : Type*} [Ring B] [Algebra k B]

include hi

/-- After the crossing of all strands an element is a polynomial in the dots. -/
theorem longCross_mul_mem_span (y : KLRAlgebra Q ν) :
    longCross Q ν * y ∈ Submodule.span k (Set.range fun l : List (Fin (Multiset.card ν)) =>
      longCross Q ν * (l.map (dotSum Q)).prod) := by
  have h : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (hi x hx).trans (hi y hy).symm
  have hy : y ∈ Submodule.span k {x | ∃ w ∈ crossWords Q ν (Multiset.card ν),
      ∃ (l : List (Fin (Multiset.card ν))) (i : Seq ν),
        x = w * ((l.map (dotSum Q)).prod * idem Q i)} := by
    rw [span_crossWords_mul_dotWord]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, l, i, rfl⟩ := hz
    rcases eq_one_or_longCross_mul_eq_zero Q h _ hw with rfl | h0
    · exact Submodule.subset_span ⟨l, by rw [one_mul, idem_eq_one_of_forall_eq Q h, mul_one]⟩
    · rw [← mul_assoc, h0, zero_mul]
      exact Submodule.zero_mem _
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [mul_add]
    exact Submodule.add_mem _ hz hz'
  | smul r z _ hz =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hz

variable (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]

/-- **Where the `n`-th power of the first dot of `n` strands vanishes**, the crossing of all strands
gives a line between two of its copies. -/
theorem exists_map_longCross_mul_eq_smul (hpos : 0 < c i i) (f : KLRAlgebra Q ν →ₙₐ[k] B)
    (hf : 0 < Multiset.card ν → f (dotAt Q ν 0 ^ Multiset.card ν) = 0) (b : KLRAlgebra Q ν) :
    ∃ r : k, f (longCross Q ν * b * longCross Q ν) = r • f (longCross Q ν) := by
  have h : ∀ x ∈ ν, ∀ y ∈ ν, x = y := fun x hx y hy => (hi x hx).trans (hi y hy).symm
  have hb := longCross_mul_mem_span Q hi b
  generalize longCross Q ν * b = y at hb ⊢
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, rfl⟩ := hz
    rcases le_or_gt l.length ((Multiset.card ν).choose 2) with hl | hl
    · have h1 : (l.map (dotSum Q)).prod * longCross Q ν ∈ grading c Q ν
          ((l.length - (Multiset.card ν).choose 2) * c i i) := by
        have h2 : (l.map (dotSum Q)).prod ∈ grading c Q ν (l.length * c i i) := by
          clear hl
          induction l with
          | nil => simpa using one_mem_grading c Q ν
          | cons a l ih =>
            have := mul_mem_grading c Q ν (dotSum_mem_grading_of_forall_eq Q c hi a) ih
            rw [List.map_cons, List.prod_cons, List.length_cons]
            convert this using 2
            push_cast
            ring
        convert mul_mem_grading c Q ν h2 (longCross_mem_grading Q c hi) using 2
        rw [Nat.choose_two_right, ← Finset.sum_range_id, Nat.cast_sum]
        ring
      have h2 := longCross_mul_of_mem_grading Q h c (fun x hx => by rwa [hi x hx]) h1
      have h3 : (l.length : ℤ) - (Multiset.card ν).choose 2 ≤ 0 := by omega
      obtain ⟨a, ha⟩ : ∃ a : k, longCross Q ν * ((l.map (dotSum Q)).prod * longCross Q ν) =
          a • longCross Q ν := by
        rcases h3.lt_or_eq with h3 | h3
        · exact ⟨0, by rw [h2.1 (mul_neg_of_neg_of_pos h3 hpos), zero_smul]⟩
        · exact h2.2 (by rw [h3, zero_mul])
      exact ⟨a, by rw [mul_assoc (longCross Q ν), ha, map_smul]⟩
    · have h1 := map_mul_dots_mul_eq_zero (isNilHecke Q h) (f : KLRAlgebra Q ν →ₙ+* B) hf
        (M := longCross Q ν) (N := longCross Q ν)
        (fun a ha => by
          rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1), longCross_mul_crossSum Q h])
        (fun a ha => by
          rw [crossAt_of_lt Q (by omega : a < Multiset.card ν - 1), crossSum_mul_longCross Q h])
        (l.map Fin.val) (fun a ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
          exact b.isLt) (by rwa [List.length_map])
      have h2 : (l.map Fin.val).map (dotAt Q ν) = l.map (dotSum Q) := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => dotAt_val Q a
      rw [h2] at h1
      exact ⟨0, by rw [zero_smul]; exact h1⟩
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨r, hr⟩ := hz
    obtain ⟨r', hr'⟩ := hz'
    exact ⟨r + r', by rw [add_mul, map_add, hr, hr', add_smul]⟩
  | smul r z _ hz =>
    obtain ⟨r', hr⟩ := hz
    exact ⟨r * r', by rw [smul_mul_assoc, map_smul, hr, mul_smul]⟩

end FurtherTheory.Webster
