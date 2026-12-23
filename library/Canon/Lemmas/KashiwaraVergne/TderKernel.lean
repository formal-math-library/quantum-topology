import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.Homogeneous

/-!
# The differential has no kernel on tangential derivations in two variables

The first half of the theorem of Alekseev and Torossian on the cohomology of the tangential
derivations (Theorem 3.1 of their paper): a tuple `v = (a, b)` in `KV.tder K 2` that is
homogeneous of degree `m ≥ 2` and has `d v = 0` is zero (`KV.eq_zero_of_dTwo_eq_zero`).

The member `0` of `d v` is `-a(x + y, z) + a(x, y + z) - a(x, y)`. On a word in the letters
`y`, `z` that contains `z`, its coefficient is the coefficient of `a` on the corresponding word
in `x`, `y`, up to sign and up to the coefficient of `a` on a power of `y`; and a Lie series
has coefficient zero on the powers `x ^ m`, `y ^ m` with `m ≥ 2`. Hence `a = 0`. In the same
way the member `2`, which is `b(y, z) - b(x + y, z) + b(x, y + z)`, read on the words in the
letters `x`, `y` that contain `x`, gives `b = 0`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The coefficient, in a series with sums of variables substituted, of a word all of whose
letters `e i` are strands on which `s` is defined, with values `g i`: the coefficient of the
word of these values. -/
private theorem coeff_map_subst_strandSum {m n p : ℕ} {s : Fin n → Option (Fin m)}
    {e : Fin p → Fin n} {g : Fin p → Fin m} (h : ∀ i, s (e i) = some (g i)) (f : Ass K (Fin m))
    (u : List (Fin p)) : coeff (u.map e) (subst (strandSum K s) f) = coeff (u.map g) f := by
  rw [Ass.coeff_subst_strandSum, if_pos, List.filterMap_map]
  · have hs : s ∘ e = fun i => some (g i) := funext h
    rw [hs, List.filterMap_eq_map']
  · intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    rw [h j]
    rfl

/-- In a series with sums of variables substituted, a word that contains a strand on which `s`
is not defined has coefficient zero. -/
private theorem coeff_subst_strandSum_of_mem {m n : ℕ} {s : Fin n → Option (Fin m)} {i : Fin n}
    (hi : s i = none) {w : List (Fin n)} (hw : i ∈ w) (f : Ass K (Fin m)) :
    coeff w (subst (strandSum K s) f) = 0 := by
  rw [Ass.coeff_subst_strandSum, if_neg]
  intro h
  simpa [hi] using h i hw

/-- A word in two letters that does not contain the letter `j` is a power of the other
letter. -/
private theorem eq_replicate_of_not_mem {i j : Fin 2} (hij : i ≠ j) {u : List (Fin 2)}
    (hu : j ∉ u) : u = List.replicate u.length i := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun k hk => ?_⟩
  have hkj : k ≠ j := fun h => hu (h ▸ hk)
  omega

/-- Theorem 3.1, `H^2`: the differential has no kernel on `tder_2` in degrees `≥ 2`. -/
theorem eq_zero_of_dTwo_eq_zero {m : ℕ} (hm : 2 ≤ m) {v : Fin 2 → Ass K (Fin 2)}
    (hv : v ∈ tder K 2) (hh : v ∈ tupleHom K 2 m) (hd : dTwo v = 0) : v = 0 := by
  rw [mem_tder_iff] at hv
  rw [mem_tupleHom_iff] at hh
  rw [dTwo_apply] at hd
  have h0 := congrFun hd 0
  have h2 := congrFun hd 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h0 h2
  rw [ins_apply_of_eq_none v (s := ![none, some 0, some 1]) (i := 0) rfl,
    ins_apply_of_eq_some v (s := ![some 0, some 0, some 1]) (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some v (s := ![some 0, some 1, some 1]) (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some v (s := ![some 0, some 1, none]) (i := 0) (l := 0) rfl] at h0
  rw [ins_apply_of_eq_some v (s := ![none, some 0, some 1]) (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some v (s := ![some 0, some 0, some 1]) (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some v (s := ![some 0, some 1, some 1]) (i := 2) (l := 1) rfl,
    ins_apply_of_eq_none v (s := ![some 0, some 1, none]) (i := 2) rfl] at h2
  have hid : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext i
    fin_cases i <;> rfl
  have hc0 : (![0, 0] : Fin 2 → Fin 2) = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  have hc1 : (![1, 1] : Fin 2 → Fin 2) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  funext k
  apply Ass.ext
  intro u
  rw [Pi.zero_apply, map_zero]
  by_cases hu : u.length = m
  swap
  · exact Ass.mem_homPart_iff_coeff.mp (hh k) u hu
  fin_cases k
  · -- the member `v 0`: read the member `0` of `d v` on the words in the last two letters
    by_cases h1 : (1 : Fin 2) ∈ u
    · have e1 : ∀ i : Fin 2, (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (![1, 2] i) =
          some (![0, 1] i) := by decide
      have e2 : ∀ i : Fin 2, (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (![1, 2] i) =
          some (![1, 1] i) := by decide
      have h := congrArg (coeff (u.map ![1, 2])) h0
      rw [zero_sub, map_sub, map_add, map_neg, map_zero, coeff_map_subst_strandSum e1,
        coeff_map_subst_strandSum e2,
        coeff_subst_strandSum_of_mem (i := 2) rfl (List.mem_map.mpr ⟨1, h1, rfl⟩),
        hid, List.map_id, hc1, List.map_const', sub_zero,
        coeff_replicate_of_mem_lie (hv 0).1 1 (by omega), add_zero, neg_eq_zero] at h
      exact h
    · rw [eq_replicate_of_not_mem (i := 0) (by decide) h1]
      exact coeff_replicate_of_mem_lie (hv 0).1 0 (by omega)
  · -- the member `v 1`: read the member `2` of `d v` on the words in the first two letters
    by_cases h1 : (0 : Fin 2) ∈ u
    · have e1 : ∀ i : Fin 2, (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (![0, 1] i) =
          some (![0, 0] i) := by decide
      have e2 : ∀ i : Fin 2, (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (![0, 1] i) =
          some (![0, 1] i) := by decide
      have h := congrArg (coeff (u.map ![0, 1])) h2
      rw [sub_zero, map_add, map_sub, map_zero, coeff_map_subst_strandSum e1,
        coeff_map_subst_strandSum e2,
        coeff_subst_strandSum_of_mem (i := 0) rfl (List.mem_map.mpr ⟨0, h1, rfl⟩),
        hid, List.map_id, hc0, List.map_const', zero_sub,
        coeff_replicate_of_mem_lie (hv 1).1 0 (by omega), neg_zero, zero_add] at h
      exact h
    · rw [eq_replicate_of_not_mem (i := 1) (by decide) h1]
      exact coeff_replicate_of_mem_lie (hv 1).1 1 (by omega)

end KV
