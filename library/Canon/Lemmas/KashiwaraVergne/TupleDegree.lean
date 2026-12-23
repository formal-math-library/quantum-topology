import Canon.Lemmas.KashiwaraVergne.Homogeneous
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# Tuples of series: coface maps and degrees

Tangential derivations of the algebra of noncommutative formal series in `n` variables are given
by tuples of `n` series.  This file relates the maps `KV.ins s` of tuples, attached to partial
maps `s` of strands, to the bracket `KV.tbr` of tuples, to the space `KV.tder K n` and to the
degrees of tuples:

* `KV.ins_mem_tder`, `KV.ins_tbr`, `KV.ins_ins`: the maps `ins s` preserve `tder`, are
  compatible with the bracket of tuples, and compose as the partial maps of strands do;
* `KV.ins_mem_tupleDegGE`, `KV.ins_mem_tupleHom`: they keep starting degrees and homogeneous
  tuples;
* `KV.homTuple_mem_tupleHom`, `KV.homTuple_mem_tder`, `KV.sub_homTuple_mem_tupleDegGE`: the part
  of degree `d` of a tuple;
* `KV.tupleHom_le_tupleDegGE`, `KV.tupleDegGE_antitone`, `KV.tder_le_tupleDegGE_one`,
  `KV.eq_zero_of_forall_mem_tupleDegGE`, `KV.tbr_mem_tupleDegGE`: the filtration of tuples by
  the starting degree.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

variable {m n p : ℕ}

/-! ### The sums of new variables -/

/-- The sums of new variables attached to a partial map of strands are Lie series. -/
theorem strandSum_mem_lie (s : Fin n → Option (Fin m)) (l : Fin m) :
    strandSum K s l ∈ lie K (Fin n) :=
  Submodule.sum_mem (lie K (Fin n)).toSubmodule fun i _ => gen_mem_lie i

/-- The sums of new variables attached to a partial map of strands are homogeneous of degree
one. -/
theorem strandSum_mem_homPart (s : Fin n → Option (Fin m)) (l : Fin m) :
    strandSum K s l ∈ homPart K (Fin n) 1 :=
  Submodule.sum_mem _ fun i _ => Ass.gen_mem_homPart i

/-- Substituting the sums of new variables of `t` in the sums of new variables of `s` gives the
sums of new variables of the composite partial map. -/
theorem subst_strandSum_strandSum (t : Fin p → Option (Fin n)) (s : Fin n → Option (Fin m))
    (l : Fin m) :
    subst (strandSum K t) (strandSum K s l) = strandSum K (fun i => (t i).bind s) l := by
  have h1 : ∀ j : Fin n, subst (strandSum K t) (gen j) = strandSum K t j := fun j =>
    subst_gen_of_coeff_nil (coeff_nil_strandSum t j)
  simp only [strandSum, map_sum]
  simp only [← strandSum.eq_1, h1]
  simp only [strandSum, Finset.sum_filter]
  have h2 : ∀ j : Fin n,
      (if s j = some l then ∑ i, if t i = some j then (gen i : Ass K (Fin p)) else 0 else 0) =
        ∑ i, if s j = some l then (if t i = some j then (gen i : Ass K (Fin p)) else 0)
          else 0 := fun j => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ht : t i with _ | j
  · simp
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-! ### The maps of tuples attached to partial maps of strands -/

/-- The maps of tuples attached to partial maps of strands preserve the tuples of tangential
derivations of the free Lie algebra. -/
theorem ins_mem_tder (s : Fin n → Option (Fin m)) {a : Fin m → Ass K (Fin m)}
    (ha : a ∈ tder K m) : ins s a ∈ tder K n := by
  rw [mem_tder_iff] at ha ⊢
  intro i
  rcases h : s i with _ | j
  · rw [ins_apply_of_eq_none a h]
    exact ⟨(lie K (Fin n)).zero_mem, map_zero _⟩
  · rw [ins_apply_of_eq_some a h]
    refine ⟨Ass.subst_mem_lie (strandSum_mem_lie s) (ha j).1, ?_⟩
    rw [Ass.coeff_subst_strandSum, if_pos (by simp [h])]
    simpa [h] using (ha j).2

/-- The maps of tuples attached to partial maps of strands are compatible with the bracket of
tuples. -/
theorem ins_tbr (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (tbr a b) = tbr (ins s a) (ins s b) := by
  funext i
  rcases h : s i with _ | j
  · simp [tbr, ins_apply_of_eq_none _ h]
  · simp only [tbr, ins_apply_of_eq_some _ h, map_add, map_sub, subst_mul, tupleDer_ins_subst]

/-- The maps of tuples attached to partial maps of strands compose as the partial maps do. -/
theorem ins_ins (t : Fin p → Option (Fin n)) (s : Fin n → Option (Fin m))
    (a : Fin m → Ass K (Fin m)) : ins t (ins s a) = ins (fun i => (t i).bind s) a := by
  funext i
  rcases ht : t i with _ | j
  · rw [ins_apply_of_eq_none _ ht, ins_apply_of_eq_none]
    simp [ht]
  · rw [ins_apply_of_eq_some _ ht]
    rcases hs : s j with _ | l
    · rw [ins_apply_of_eq_none _ hs, map_zero, ins_apply_of_eq_none]
      simp [ht, hs]
    · rw [ins_apply_of_eq_some _ hs,
        ins_apply_of_eq_some (s := fun i => (t i).bind s) a (l := l) (by simp [ht, hs]),
        Ass.subst_subst _ _ (coeff_nil_strandSum s),
        funext fun x => subst_strandSum_strandSum t s x]

/-- The maps of tuples attached to partial maps of strands keep the starting degree. -/
theorem ins_mem_tupleDegGE (s : Fin n → Option (Fin m)) {a : Fin m → Ass K (Fin m)} {d : ℕ}
    (ha : a ∈ tupleDegGE K m d) : ins s a ∈ tupleDegGE K n d := by
  rw [mem_tupleDegGE_iff] at ha ⊢
  intro i
  rcases h : s i with _ | j
  · rw [ins_apply_of_eq_none a h]
    exact Submodule.zero_mem _
  · rw [ins_apply_of_eq_some a h]
    exact subst_mem_degreeGE _ (ha j)

/-- The maps of tuples attached to partial maps of strands send homogeneous tuples of degree
`d` to homogeneous tuples of degree `d`. -/
theorem ins_mem_tupleHom (s : Fin n → Option (Fin m)) {a : Fin m → Ass K (Fin m)} {d : ℕ}
    (ha : a ∈ tupleHom K m d) : ins s a ∈ tupleHom K n d := by
  rw [mem_tupleHom_iff] at ha ⊢
  intro i
  rcases h : s i with _ | j
  · rw [ins_apply_of_eq_none a h]
    exact Submodule.zero_mem _
  · rw [ins_apply_of_eq_some a h]
    exact Ass.subst_mem_homPart (strandSum_mem_homPart s) (ha j)

/-! ### The part of degree `d` of a tuple -/

/-- The part of degree `d` of a tuple is homogeneous of degree `d`. -/
theorem homTuple_mem_tupleHom (d : ℕ) (a : Fin n → Ass K (Fin n)) :
    homTuple d a ∈ tupleHom K n d :=
  mem_tupleHom_iff.mpr fun k => Ass.homComp_mem_homPart d (a k)

/-- The part of degree `d` of the tuple of a tangential derivation of the free Lie algebra is
again such a tuple. -/
theorem homTuple_mem_tder {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) (d : ℕ) :
    homTuple d a ∈ tder K n := by
  rw [mem_tder_iff] at ha ⊢
  intro k
  refine ⟨Ass.homComp_mem_lie (ha k).1 d, ?_⟩
  rw [homTuple_apply, Ass.coeff_homComp, (ha k).2, ite_self]

/-- A tuple that starts in degree `d`, minus its part of degree `d`, starts in degree
`d + 1`. -/
theorem sub_homTuple_mem_tupleDegGE {a : Fin n → Ass K (Fin n)} {d : ℕ}
    (ha : a ∈ tupleDegGE K n d) : a - homTuple d a ∈ tupleDegGE K n (d + 1) :=
  mem_tupleDegGE_iff.mpr fun k => Ass.sub_homComp_mem_degreeGE (mem_tupleDegGE_iff.mp ha k)

/-! ### The filtration of tuples by the starting degree -/

/-- A homogeneous tuple of degree `d` starts in degree `d`. -/
theorem tupleHom_le_tupleDegGE (n d : ℕ) : tupleHom K n d ≤ tupleDegGE K n d := fun _ ha =>
  mem_tupleDegGE_iff.mpr fun k => Ass.homPart_le_degreeGE d (mem_tupleHom_iff.mp ha k)

/-- A tuple that starts in degree `e` starts in every degree `d ≤ e`. -/
theorem tupleDegGE_antitone (n : ℕ) {d e : ℕ} (h : d ≤ e) :
    tupleDegGE K n e ≤ tupleDegGE K n d := fun _ ha =>
  mem_tupleDegGE_iff.mpr fun k => degreeGE_antitone h (mem_tupleDegGE_iff.mp ha k)

/-- The tuples of tangential derivations of the free Lie algebra start in degree one. -/
theorem tder_le_tupleDegGE_one (n : ℕ) : tder K n ≤ tupleDegGE K n 1 := fun _ ha =>
  mem_tupleDegGE_iff.mpr fun k => lie_le_degreeGE_one (mem_tder_iff.mp ha k).1

/-- A tuple that starts in every degree is zero. -/
theorem eq_zero_of_forall_mem_tupleDegGE {a : Fin n → Ass K (Fin n)}
    (h : ∀ d, a ∈ tupleDegGE K n d) : a = 0 := by
  funext k
  refine eq_of_forall_sub_mem_degreeGE fun d => ?_
  rw [Pi.zero_apply, sub_zero]
  exact mem_tupleDegGE_iff.mp (h d) k

/-- The bracket of a tuple that starts in degree `d` and a tuple that starts in degree `e`
starts in degree `d + e`. -/
theorem tbr_mem_tupleDegGE {a b : Fin n → Ass K (Fin n)} {d e : ℕ} (ha : a ∈ tupleDegGE K n d)
    (hb : b ∈ tupleDegGE K n e) : tbr a b ∈ tupleDegGE K n (d + e) := by
  rw [mem_tupleDegGE_iff] at ha hb ⊢
  intro k
  have h1 : tupleDer a (b k) ∈ degreeGE (gradedPart K (Fin n)) (d + e) :=
    Nat.add_comm e d ▸ tupleDer_mem_degreeGE_add a ha (hb k)
  have h2 : tupleDer b (a k) ∈ degreeGE (gradedPart K (Fin n)) (d + e) :=
    tupleDer_mem_degreeGE_add b hb (ha k)
  have h3 : a k * b k ∈ degreeGE (gradedPart K (Fin n)) (d + e) :=
    Ass.mul_mem_degreeGE (ha k) (hb k)
  have h4 : b k * a k ∈ degreeGE (gradedPart K (Fin n)) (d + e) :=
    Nat.add_comm e d ▸ Ass.mul_mem_degreeGE (hb k) (ha k)
  exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) (Submodule.sub_mem _ h3 h4)

end KV
