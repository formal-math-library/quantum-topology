import Canon.Lemmas.Links2.ChordWord.LieValue
import Canon.Lemmas.Links2.Proofs.ChordDiagram.ChordWord
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Universal
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The value of a chord diagram in a Lie algebra

The proofs evaluate a chord diagram on `n` lines at a tensor `t` of a Lie algebra `g`: a multilinear
map takes a copy of `t` for every chord.  The official value multiplies copies of `t` in a tensor
power with a factor for every end of a chord.  Both are the same sum over states, so they agree for
every tensor `t`, which need not be symmetric or invariant.

## Main results

* `Published2.Links.ChordWord.contractPairs_sum`: the value of the proofs as a sum over states.
* `Published2.Links.ChordWord.evalTensor_eq`: the values agree.
-/

open scoped TensorProduct

namespace Published2.Links.ChordWord

open Canon.FiniteType

variable {g κ : Type*} {n m : ℕ}

/-- The elements of a state at the two ends of each chord, one chord after the other: `x` at the
first end of a chord and `y` at the second. -/
def pairs (x y : κ → g) (s : Fin m → κ) (i : Fin (2 * m)) : g :=
  let p := finProdFinEquiv.symm (finCongr (mul_comm 2 m) i)
  if p.2 = 0 then x (s p.1) else y (s p.1)

/-- The element at the end `b` of the chord `a`. -/
theorem pairs_eq (x y : κ → g) (s : Fin m → κ) {i : Fin (2 * m)} (a : Fin m) (b : Fin 2)
    (h : (i : ℕ) = b + 2 * a) : pairs x y s i = if b = 0 then x (s a) else y (s a) := by
  have h1 : finProdFinEquiv.symm (finCongr (mul_comm 2 m) i) = (a, b) :=
    (Equiv.symm_apply_eq _).2 (Fin.ext h)
  simp only [pairs, h1]

/-- The elements for one more chord, which comes first. -/
theorem pairs_cons (x y : κ → g) (a : κ) (s : Fin m → κ) : pairs (m := m + 1) x y (Fin.cons a s) =
    (Fin.cons (x a) (Fin.cons (y a) (pairs x y s) : Fin (2 * m + 1) → g) :
      Fin (2 * m + 1 + 1) → g) := by
  funext i
  change Fin (2 * m + 1 + 1) at i
  induction i using Fin.cases with
  | zero => exact pairs_eq x y _ 0 0 rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => exact pairs_eq x y _ 0 1 rfl
    | succ i =>
      obtain ⟨⟨b, c⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (mul_comm m 2))).surjective i
      rw [Fin.cons_succ, Fin.cons_succ, pairs_eq x y s b c rfl, pairs_eq x y _ b.succ c]
      · rfl
      · simp
        ring

/-- The element of a state at an end of the chord `a`. -/
theorem stateAt_eq (v : Published2.ChordWord (Fin n) (Fin 0) (Fin m)) (x y : κ → g)
    (s : Fin m → κ) (p : Fin v.ends.length) {a : Fin m} (h : v.ends[p].2 = a) :
    v.stateAt x y s p = if p = v.firstEnd a then x (s a) else y (s a) := by
  subst h
  rfl

variable (w : Canon.FiniteType.ChordWord (Skeleton.strands n) (Fin m))

/-- The official words of a chord diagram on lines. -/
abbrev lineWords : Published2.ChordWord (Fin n) (Fin 0) (Fin m) :=
  wordEquiv (Skeleton.strands n) (Fin m) w

/-- The two numberings of the ends of the chords give the same elements at each end. -/
theorem pairs_endEquiv_symm (x y : κ → g) (s : Fin m → κ) (p : Fin w.endList.length) :
    pairs x y s (w.endEquiv.symm p) = (lineWords w).stateAt x y s p := by
  obtain ⟨i, rfl⟩ := w.endEquiv.surjective p
  rw [Equiv.symm_apply_apply]
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (mul_comm m 2))).surjective i
  rw [pairs_eq x y s a b rfl]
  let q := Finset.orderIsoOfFin _ (w.card_endList_fibre a)
  have hq : w.endEquiv (finProdFinEquiv.trans (finCongr (mul_comm m 2)) (a, b)) = q b := by
    let f (c : Fin m × Fin 2) : Fin w.endList.length :=
      Finset.orderIsoOfFin _ (w.card_endList_fibre c.1) c.2
    have hf (i : Fin (2 * m)) : w.endEquiv i =
        f (finProdFinEquiv.symm (finCongr (mul_comm 2 m) i)) := rfl
    have h : finCongr (mul_comm 2 m) (finCongr (mul_comm m 2) (finProdFinEquiv (a, b))) =
      finProdFinEquiv (a, b) := Fin.ext rfl
    rw [hf, Equiv.trans_apply, h, Equiv.symm_apply_apply]
  have hmem : ∀ r, r ∈ Finset.univ.filter (fun i : Fin w.endList.length =>
      (w.endList.get i).2 = a) ↔ r = (lineWords w).firstEnd a ∨ r = (lineWords w).secondEnd a :=
    fun r => (Finset.mem_filter_univ r).trans ((lineWords w).snd_ends_eq_iff a r)
  obtain ⟨b₁, h₁⟩ := q.surjective ⟨_, (hmem _).2 (.inl rfl)⟩
  obtain ⟨b₂, h₂⟩ := q.surjective ⟨_, (hmem _).2 (.inr rfl)⟩
  have h12 : b₁ < b₂ := q.lt_iff_lt.1 (by
    rw [h₁, h₂]
    exact (lineWords w).firstEnd_lt_secondEnd a)
  have hb : b = 0 ↔ (q b : Fin w.endList.length) = (lineWords w).firstEnd a := by
    rw [show 0 = b₁ by omega, ← q.injective.eq_iff, h₁, Subtype.ext_iff]
  rw [hq, stateAt_eq _ x y s _ (((lineWords w).snd_ends_eq_iff a _).2 ((hmem _).1 (q b).2))]
  by_cases h : b = 0
  · exact (if_pos h).trans (if_pos (hb.1 h)).symm
  · exact (if_neg h).trans (if_neg (mt hb.2 h)).symm

variable {k : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- A multilinear map at `m` copies of a tensor is a sum over states. -/
theorem contractPairs_sum [Fintype κ] (x y : κ → g) {A : Type*} [AddCommGroup A] [Module k A] :
    ∀ (m : ℕ) (f : MultilinearMap k (fun _ : Fin (2 * m) => g) A),
      contractPairs (∑ s, x s ⊗ₜ[k] y s) m f = ∑ s : Fin m → κ, f (pairs x y s)
  | 0, f => by
    rw [contractPairs, Fintype.sum_unique]
    exact congrArg f (funext fun i => i.elim0)
  | m + 1, f => by
    rw [contractPairs, contractPairs_sum x y m, map_sum, ← (Fin.consEquiv fun _ => κ).sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg f (pairs_cons x y a s).symm

/-- **The values of a chord diagram agree**, for every tensor. -/
theorem evalTensor_eq (t : g ⊗[k] g) : w.evalTensor t = (lineWords w).lieValue t := by
  obtain ⟨N, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  rw [Published2.ChordWord.lieValue_sum, Canon.FiniteType.ChordWord.evalTensor, contractPairs_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MultilinearMap.domDomCongr_apply]
  simp only [pairs_endEquiv_symm]
  rfl

end Published2.Links.ChordWord
