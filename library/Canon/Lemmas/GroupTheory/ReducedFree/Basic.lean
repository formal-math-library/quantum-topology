/-
Magnus coefficients at words without repeated letters, and the reduced free group.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Subword
import Canon.GroupTheory.ReducedFreeGroup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The relations of the reduced free group and the Magnus expansion

In the reduced free group every generator commutes with all its conjugates.  This file records
that the relations `⁅x_i, g x_i g⁻¹⁆` and the deep terms of the lower central series have trivial
Magnus coefficients at all words without repeated letters, together with rules for computing
such coefficients.

## Main definitions and results

* `FreeGroup.nodupTrivial X`: the elements with trivial coefficients at words without repeats.
* `FreeGroup.reducedRelators_le_nodupTrivial`, `FreeGroup.lowerCentralSeries_le_nodupTrivial`.
* `FreeGroup.magnusSubwordCoeff_conj_append`: the coefficient at `v ++ [i]` of `g x_i g⁻¹`.
-/

open scoped List commutatorElement

namespace FreeGroup

variable {X : Type*}

/-- The elements of a free group whose Magnus coefficients vanish at all nonempty words without
repeated letters. -/
def nodupTrivial (X : Type*) : Subgroup (FreeGroup X) :=
  ⨅ u : {u : List X // u.Nodup}, magnusCongruenceSubgroup 0 u.1

instance nodupTrivial_normal : (nodupTrivial X).Normal :=
  Subgroup.normal_iInf_normal fun _ => magnusCongruenceSubgroup_normal 0 _

/-- Membership in `nodupTrivial`. -/
theorem mem_nodupTrivial_iff {g : FreeGroup X} :
    g ∈ nodupTrivial X ↔ ∀ v : List X, v.Nodup → v ≠ [] → magnusSubwordCoeff v g = 0 := by
  simp only [nodupTrivial, Subgroup.mem_iInf, Subtype.forall, mem_magnusCongruenceSubgroup,
    zero_dvd_iff]
  exact ⟨fun h v hv => h v hv v (List.Sublist.refl v),
    fun h u hu v hv => h v (hu.sublist hv)⟩

/-- The coefficient of a word in an inverse, through the coefficients of shorter prefixes. -/
theorem magnusSubwordCoeff_inv {v : List X} (hv : v ≠ []) (g : FreeGroup X) :
    magnusSubwordCoeff v g⁻¹ = -∑ i ∈ Finset.range v.length,
      magnusSubwordCoeff (v.take i) g⁻¹ * magnusSubwordCoeff (v.drop i) g := by
  have h := magnusCoeff_mul v g⁻¹ g
  rw [inv_mul_cancel, magnusCoeff_one hv, Finset.sum_range_succ, List.take_length,
    List.drop_length, magnusCoeff_nil, mul_one] at h
  linarith

/-- The elements of the normal closure of `x` have no coefficient at words without `x`. -/
theorem magnusSubwordCoeff_eq_zero_of_mem_normalClosure {x : X} {g : FreeGroup X}
    (hg : g ∈ Subgroup.normalClosure {of x}) {v : List X} (hv : v ≠ []) (hx : x ∉ v) :
    magnusSubwordCoeff v g = 0 := by
  classical
  have hle : Subgroup.normalClosure {of x} ≤ magnusCongruenceSubgroup 0 v := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    refine mem_magnusCongruenceSubgroup.2 fun w hw hw0 => ?_
    rw [magnusCoeff_of, if_neg hw0, if_neg]
    rintro rfl
    exact hx (hw.subset (List.mem_singleton_self x))
  exact zero_dvd_iff.1 (mem_magnusCongruenceSubgroup.1 (hle hg) v (List.Sublist.refl v) hv)

/-- At a nonempty word without repeated letters the coefficient is additive on the normal closure
of a generator. -/
theorem magnusSubwordCoeff_mul_of_mem_normalClosure {x : X} {a b : FreeGroup X}
    (ha : a ∈ Subgroup.normalClosure {of x}) (hb : b ∈ Subgroup.normalClosure {of x})
    {v : List X} (hv : v.Nodup) (hv0 : v ≠ []) :
    magnusSubwordCoeff v (a * b) = magnusSubwordCoeff v a + magnusSubwordCoeff v b := by
  obtain ⟨n, hn⟩ : ∃ n, v.length = n + 1 :=
    ⟨v.length - 1, (Nat.succ_pred (by simpa using hv0)).symm⟩
  rw [magnusCoeff_mul, hn, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero]
  · rw [List.take_zero, List.drop_zero, ← hn, List.take_length, List.drop_length,
      magnusCoeff_nil, magnusCoeff_nil]
    ring
  · intro i hi
    rw [Finset.mem_range] at hi
    by_cases hx : x ∈ v.take (i + 1)
    · have hx' : x ∉ v.drop (i + 1) := fun h => by
        rw [← List.take_append_drop (i + 1) v] at hv
        exact List.disjoint_of_nodup_append hv hx h
      rw [magnusSubwordCoeff_eq_zero_of_mem_normalClosure hb (fun h => by
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega) hx', mul_zero]
    · rw [magnusSubwordCoeff_eq_zero_of_mem_normalClosure ha (fun h => by
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega) hx, zero_mul]

/-- The relations of the reduced free group have trivial coefficients at words without repeated
letters. -/
theorem reducedRelators_le_nodupTrivial :
    Subgroup.normalClosure (reducedRelators X) ≤ nodupTrivial X := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨⟨i, g⟩, rfl⟩
  refine mem_nodupTrivial_iff.2 fun v hv hv0 => ?_
  let N := Subgroup.normalClosure {of i}
  have hi : of i ∈ N := Subgroup.subset_normalClosure rfl
  have hgi : g * of i * g⁻¹ ∈ N := Subgroup.normalClosure_normal.conj_mem _ hi g
  set c := g * of i * g⁻¹
  have hz : ⁅of i, c⁆ ∈ N := by
    rw [commutatorElement_def]
    exact N.mul_mem (N.mul_mem (N.mul_mem hi hgi) (N.inv_mem hi)) (N.inv_mem hgi)
  have h := magnusSubwordCoeff_mul_of_mem_normalClosure hz (N.mul_mem hgi hi) hv hv0
  rw [show ⁅of i, c⁆ * (c * of i) = of i * c by rw [commutatorElement_def]; group,
    magnusSubwordCoeff_mul_of_mem_normalClosure hi hgi hv hv0,
    magnusSubwordCoeff_mul_of_mem_normalClosure hgi hi hv hv0] at h
  linarith

/-- The term of index `n` of the lower central series has trivial coefficients at words without
repeated letters, if there are at most `n` letters. -/
theorem lowerCentralSeries_le_nodupTrivial [Fintype X] {n : ℕ} (hn : Fintype.card X ≤ n) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n ≤ nodupTrivial X :=
  le_iInf fun u => lowerCentralSeries_le_magnusCongruenceSubgroup
    ((u.2.length_le_card).trans hn)

/-- The coefficient of `v ++ [x]` in a conjugate of `x`, for a word `v` without `x`. -/
theorem magnusSubwordCoeff_conj_append {x : X} {v : List X} (hx : x ∉ v) (g : FreeGroup X) :
    magnusSubwordCoeff (v ++ [x]) (g * of x * g⁻¹) = magnusSubwordCoeff v g := by
  classical
  have h1 : magnusSubwordCoeff (v ++ [x]) (g * of x * g⁻¹) -
      magnusSubwordCoeff (v ++ [x]) (g * g⁻¹) = magnusSubwordCoeff v g := by
    have hlen : (v ++ [x]).length = v.length + 1 := by simp
    rw [magnusCoeff_mul, magnusCoeff_mul, hlen, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [← hlen, List.take_length, List.drop_length, magnusCoeff_nil, magnusCoeff_mul_of]
      simp
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [magnusCoeff_mul_of, if_neg, add_zero, sub_self]
      intro h
      rw [List.take_append_of_le_length (by omega)] at h
      exact hx (List.mem_of_mem_take (List.mem_of_getLast? h))
  rwa [mul_inv_cancel, magnusCoeff_one (by simp), sub_zero] at h1

/-- A word with a letter outside `S` has coefficient zero in an element generated by `S`. -/
theorem magnusSubwordCoeff_eq_zero_of_mem_closure {S : Set X} {g : FreeGroup X}
    (hg : g ∈ Subgroup.closure (of '' S)) {v : List X} {x : X} (hx : x ∉ S) (hv : x ∈ v) :
    magnusSubwordCoeff v g = 0 := by
  classical
  induction hg using Subgroup.closure_induction generalizing v with
  | mem z hz =>
    obtain ⟨s, hs, rfl⟩ := hz
    rw [magnusCoeff_of, if_neg (List.ne_nil_of_mem hv), if_neg]
    rintro rfl
    exact hx (List.mem_singleton.1 hv ▸ hs)
  | one => exact magnusCoeff_one (List.ne_nil_of_mem hv)
  | mul a b _ _ ha hb =>
    rw [magnusCoeff_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← List.take_append_drop i v, List.mem_append] at hv
    rcases hv with h | h
    · rw [ha h, zero_mul]
    · rw [hb h, mul_zero]
  | inv a _ ha =>
    induction hn : v.length using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      rw [magnusSubwordCoeff_inv (List.ne_nil_of_mem hv), neg_eq_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← List.take_append_drop i v, List.mem_append] at hv
      rcases hv with h | h
      · rw [ih _ (by simp only [List.length_take]; omega) h rfl, zero_mul]
      · rw [ha h, mul_zero]

/-- The endomorphism of a free group that kills the letter `x` and keeps the others. -/
def killLetter [DecidableEq X] (x : X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun j => if j = x then 1 else of j

/-- Killing a letter changes an element by the normal closure of that letter. -/
theorem killLetter_inv_mul_mem [DecidableEq X] (x : X) (g : FreeGroup X) :
    (killLetter x g)⁻¹ * g ∈ Subgroup.normalClosure {of x} := by
  let N := Subgroup.normalClosure {of x}
  have hcomp : (QuotientGroup.mk' N).comp (killLetter x) = QuotientGroup.mk' N := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    change ((killLetter x (of j) : FreeGroup X) : FreeGroup X ⧸ N) =
      ((of j : FreeGroup X) : _ ⧸ N)
    rw [show killLetter x (of j) = if j = x then 1 else of j from lift_apply_of]
    split_ifs with hj
    · rw [hj, QuotientGroup.eq, inv_one, one_mul]
      exact Subgroup.subset_normalClosure rfl
    · rfl
  exact QuotientGroup.eq.1 (DFunLike.congr_fun hcomp g)

/-- Killing the letter `x` lands in the subgroup generated by the other letters of the support. -/
theorem killLetter_mem_closure [DecidableEq X] {S : Set X} {x : X} {g : FreeGroup X}
    (hg : g ∈ Subgroup.closure (of '' S)) :
    killLetter x g ∈ Subgroup.closure (of '' (S \ {x})) := by
  refine (Subgroup.map_le_iff_le_comap.2 ?_) (Subgroup.mem_map_of_mem (killLetter x) hg)
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨j, hj, rfl⟩
  simp only [SetLike.mem_coe, Subgroup.mem_comap, killLetter, lift_apply_of]
  split_ifs with h
  · exact one_mem _
  · exact Subgroup.subset_closure ⟨j, ⟨hj, h⟩, rfl⟩

/-- Elements that differ by the normal closure of `x` have the same coefficients at words
without `x`. -/
theorem magnusSubwordCoeff_eq_of_inv_mul_mem {x : X} {g h : FreeGroup X}
    (hgh : g⁻¹ * h ∈ Subgroup.normalClosure {of x}) {v : List X} (hx : x ∉ v) :
    magnusSubwordCoeff v g = magnusSubwordCoeff v h := by
  conv_rhs => rw [← mul_inv_cancel_left g h, magnusCoeff_mul, Finset.sum_range_succ,
    List.take_length, List.drop_length, magnusCoeff_nil, mul_one]
  rw [Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [magnusSubwordCoeff_eq_zero_of_mem_normalClosure hgh (fun h => by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega) fun h => hx (List.mem_of_mem_drop h), mul_zero]

end FreeGroup
