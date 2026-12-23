/-
The degree in the extra letter.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraLetterBasic
import Canon.Lemmas.GoldmanTuraev.Algebra.TupleAction

/-!
# The degree in the extra letter

Tangential derivations add the degrees in the extra letter `T`; so the transports of series linear
in `T` by derivations free of `T` are linear in `T`.

## Main results

* `GoldmanTuraev.HasExtraDegree.tupleDer`: derivations add the degrees.
* `GoldmanTuraev.HasExtraDegree.adTuple`: conjugation keeps them.
* `GoldmanTuraev.tanExp_extendTuple_extend`: `extend` commutes with the automorphisms.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- Every word of the series contains the extra letter exactly `c` times. -/
def HasExtraDegree (c : ℕ) (f : Ass K (Fin (n + 1))) : Prop :=
  ∀ w, Ass.coeff w f ≠ 0 → w.count (Fin.last n) = c

theorem IsLinearExtra.hasExtraDegree {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) :
    HasExtraDegree 1 f :=
  hf

theorem HasExtraDegree.isLinearExtra {f : Ass K (Fin (n + 1))} (hf : HasExtraDegree 1 f) :
    IsLinearExtra f :=
  hf

namespace HasExtraDegree

theorem zero (c : ℕ) : HasExtraDegree c (0 : Ass K (Fin (n + 1))) :=
  fun _ h => absurd (map_zero _) h

variable {c d : ℕ} {f g : Ass K (Fin (n + 1))}

theorem add (hf : HasExtraDegree c f) (hg : HasExtraDegree c g) : HasExtraDegree c (f + g) :=
  fun w h => by
    by_contra hc
    exact h (by rw [map_add, not_not.1 (mt (hf w) hc), not_not.1 (mt (hg w) hc), add_zero])

theorem sub (hf : HasExtraDegree c f) (hg : HasExtraDegree c g) : HasExtraDegree c (f - g) :=
  fun w h => by
    by_contra hc
    exact h (by rw [map_sub, not_not.1 (mt (hf w) hc), not_not.1 (mt (hg w) hc), sub_zero])

theorem neg (hf : HasExtraDegree c f) : HasExtraDegree c (-f) :=
  fun w h => hf w fun h0 => h (by rw [map_neg, h0, neg_zero])

theorem smul (r : K) (hf : HasExtraDegree c f) : HasExtraDegree c (r • f) :=
  fun w h => hf w fun h0 => h (by rw [map_smul, h0, smul_zero])

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Ass K (Fin (n + 1))}
    (hF : ∀ i ∈ s, HasExtraDegree c (F i)) : HasExtraDegree c (∑ i ∈ s, F i) := fun w h => by
  by_contra hc
  exact h (by rw [map_sum]; exact sum_eq_zero fun i hi => not_not.1 (mt (hF i hi w) hc))

theorem ofSum {F : ℕ → Ass K (Fin (n + 1))} (hF : ∀ m, HasExtraDegree c (F m)) :
    HasExtraDegree c (Ass.sum F) := fun w h => by
  by_contra hc
  exact h (by rw [Ass.coeff_sum]; exact sum_eq_zero fun i _ => not_not.1 (mt (hF i w) hc))

theorem mul (hf : HasExtraDegree c f) (hg : HasExtraDegree d g) : HasExtraDegree (c + d) (f * g) :=
  fun w h => by
    by_contra hc
    refine h ?_
    rw [Ass.coeff_mul]
    refine sum_eq_zero fun i _ => ?_
    by_cases h1 : (w.take i).count (Fin.last n) = c
    · rw [not_not.1 (mt (hg (w.drop i)) fun h2 => hc ?_), mul_zero]
      rw [← h1, ← h2, ← List.count_append, List.take_append_drop]
    · rw [not_not.1 (mt (hf _) h1), zero_mul]

theorem gen (i : Fin (n + 1)) :
    HasExtraDegree (if i = Fin.last n then 1 else 0) (Ass.gen i : Ass K (Fin (n + 1))) :=
  fun w h => by
    rw [Ass.coeff_gen] at h
    rw [(ite_ne_right_iff.1 h).1, List.count_singleton, beq_eq_decide]
    simp

theorem extend (f : Ass K (Fin n)) : HasExtraDegree 0 (GoldmanTuraev.extend f) := fun w h => by
  by_contra hc
  exact h ((coeff_extend f w).2 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hc)))

/-- A tangential derivation of degree `d` in `T` adds `d` to the degree. -/
theorem tupleDer {a : Fin (n + 1) → Ass K (Fin (n + 1))} (ha : ∀ i, HasExtraDegree d (a i))
    (hf : HasExtraDegree c f) : HasExtraDegree (c + d) (KV.tupleDer a f) := by
  have hw : ∀ v : List (Fin (n + 1)),
      HasExtraDegree (v.count (Fin.last n) + d) (KV.tupleDer a (word v)) := by
    intro v
    induction v with
    | nil =>
      simp only [word, List.map_nil, List.prod_nil, tupleDer_one]
      exact zero _
    | cons x v ih =>
      have hv : HasExtraDegree (v.count (Fin.last n)) (word v : Ass K (Fin (n + 1))) := fun w h => by
        rw [word, Ass.coeff_prod_map_gen] at h
        rw [(ite_ne_right_iff.1 h).1]
      rw [word, List.map_cons, List.prod_cons, tupleDer_mul, tupleDer_gen]
      have e : (x :: v).count (Fin.last n) =
          (if x = Fin.last n then 1 else 0) + v.count (Fin.last n) := by
        rw [List.count_cons, Nat.add_comm, beq_eq_decide]
        simp
      refine add ?_ ?_
      · have := (gen x).mul ih
        rwa [e, Nat.add_assoc]
      · have := (((gen x).mul (ha x)).sub (by rw [Nat.add_comm]; exact (ha x).mul (gen x))).mul hv
        rwa [e, Nat.add_right_comm]
  intro w hne
  by_contra hc
  let P : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin (n + 1)) :=
    ofCoeff ∘ₗ LinearMap.pi fun v => if v.count (Fin.last n) = c then Ass.coeff v else 0
  have hP : ∀ (g : Ass K (Fin (n + 1))) v,
      Ass.coeff v (P g) = if v.count (Fin.last n) = c then Ass.coeff v g else 0 := fun g v => by
    simp only [P, LinearMap.comp_apply, coeff_ofCoeff, LinearMap.pi_apply]
    split_ifs <;> simp
  have hfP : P f = f := Ass.ext fun v => by
    rw [hP]
    split_ifs with h
    · rfl
    · exact (not_not.1 (mt (hf v) h)).symm
  refine hne ?_
  rw [← hfP]
  refine apply_eq_of_words (φ := Ass.coeff w ∘ₗ KV.tupleDer a ∘ₗ P) (ψ := 0) (w.length + 1)
    (fun g hg => ?_) (fun _ _ => rfl) (fun v => ?_) f
  · refine Ass.mem_degreeGE_iff_coeff.1 (tupleDer_mem_degreeGE a ?_) w (Nat.lt_succ_self _)
    refine Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_
    rw [hP, Ass.mem_degreeGE_iff_coeff.1 hg v hv, ite_self]
  · have e : P (word v) = if v.count (Fin.last n) = c then word v else 0 := Ass.ext fun u => by
      rw [hP, apply_ite (Ass.coeff u), map_zero]
      simp only [word, Ass.coeff_prod_map_gen]
      by_cases huv : u = v
      · subst huv; rfl
      · simp [huv]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, e]
    split_ifs with h
    · by_contra h'
      exact hc (by rw [hw v w h', h])
    · rw [map_zero, map_zero]

theorem bracketTuple {u w : Fin (n + 1) → Ass K (Fin (n + 1))}
    (hu : ∀ i, HasExtraDegree 0 (u i)) (hw : ∀ i, HasExtraDegree d (w i)) (i : Fin (n + 1)) :
    HasExtraDegree d (GoldmanTuraev.bracketTuple u w i) := by
  have h1 := (hw i).tupleDer hu
  have h2 := (hu i).tupleDer hw
  have h3 := (hu i).mul (hw i)
  have h4 := (hw i).mul (hu i)
  simp only [Nat.add_zero, Nat.zero_add] at h1 h2 h3 h4
  exact (h1.sub h2).add (h3.sub h4)

theorem adTuple {u w : Fin (n + 1) → Ass K (Fin (n + 1))}
    (hu : ∀ i, HasExtraDegree 0 (u i)) (hw : ∀ i, HasExtraDegree d (w i)) (i : Fin (n + 1)) :
    HasExtraDegree d (GoldmanTuraev.adTuple u w i) := by
  refine ofSum fun m => smul _ ?_
  induction m generalizing i with
  | zero => exact hw i
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact bracketTuple hu ih i

end HasExtraDegree

theorem coeff_nil_extendTuple {u : Fin n → Ass K (Fin n)} (hu : ∀ k, Ass.coeff [] (u k) = 0)
    (i : Fin (n + 1)) : Ass.coeff [] (extendTuple u i) = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendTuple]
  · simpa [extendTuple, coeff_extend_map] using (coeff_extend_map (u j) []).trans (hu j)

theorem hasExtraDegree_extendTuple (u : Fin n → Ass K (Fin n)) (i : Fin (n + 1)) :
    HasExtraDegree 0 (extendTuple u i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [extendTuple] using HasExtraDegree.zero 0
  · simpa [extendTuple] using HasExtraDegree.extend (u j)

/-- The extended tuple is the insertion of the tuple at the old strands. -/
theorem extendTuple_eq_ins (u : Fin n → Ass K (Fin n)) :
    extendTuple u = ins (Fin.snoc some none) u ∧
      (extend : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1))) =
        Ass.subst (strandSum K (Fin.snoc some none : Fin (n + 1) → Option (Fin n))) := by
  have hs : (fun i : Fin n => (Ass.gen i.castSucc : Ass K (Fin (n + 1)))) =
      strandSum K (Fin.snoc some none : Fin (n + 1) → Option (Fin n)) := by
    funext l
    have : (univ.filter fun i : Fin (n + 1) =>
        (Fin.snoc some none : Fin (n + 1) → Option (Fin n)) i = some l) = {l.castSucc} := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [(Fin.castSucc_ne_last l).symm]
      · simp
    rw [strandSum, this, sum_singleton]
  refine ⟨funext fun i => ?_, by rw [extend, hs]⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [ins_apply_of_eq_none u (by simp), extendTuple, Fin.snoc_last]
  · rw [ins_apply_of_eq_some u (show _ = some j by simp), ← hs, extendTuple, Fin.snoc_castSucc,
      extend]

/-- The automorphism of the extended tuple on a series free of the extra letter. -/
theorem tanExp_extendTuple_extend (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    tanExp (extendTuple u) (extend f) = extend (tanExp u f) := by
  rw [(extendTuple_eq_ins u).1, (extendTuple_eq_ins u).2, tanExp_ins_subst]

theorem tupleDer_extendTuple_extend (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    tupleDer (extendTuple u) (extend f) = extend (tupleDer u f) := by
  rw [(extendTuple_eq_ins u).1, (extendTuple_eq_ins u).2, tupleDer_ins_subst]

/-- The automorphism of the extended tuple fixes the extra letter. -/
theorem tanExp_extendTuple_extra (u : Fin n → Ass K (Fin n)) :
    tanExp (extendTuple u) (extra : Ass K (Fin (n + 1))) = extra := by
  refine tanExp_apply_of_tupleDer_eq_zero _ ?_
  rw [extra, tupleDer_gen, extendTuple, Fin.snoc_last, mul_zero, zero_mul, sub_zero]

end GoldmanTuraev

end
