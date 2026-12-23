import Canon.Lemmas.Graph.Transfer.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The letters of a word as operators on the combinations of partitions

A letter over a row of sites (`Graph.Transfer.Letter`) acts linearly on the formal combinations
of the partitions of the sites: `Graph.Transfer.joinOp` merges the blocks of two sites,
`Graph.Transfer.detachOp` takes a site out of its block, and the operator of a word
(`Graph.Transfer.wordOp`) is the composition of the operators of its letters, the first letter
first. The value `Graph.Transfer.wordValue` of a word on a partition is the end value
(`Graph.Transfer.endValue`) of the image of the partition under the operator of the word
(`Graph.Transfer.wordValue_eq_endValue_wordOp`).
-/

namespace Graph

namespace Transfer

open Finsupp

variable {σ ι K : Type*} [CommSemiring K]

open Classical in
/-- The join of the sites `i` and `j` on the combinations of partitions: the blocks of `i` and
`j` are merged, with the factor `d` when the two sites lay in one block already. -/
noncomputable def joinOp (d : K) (i j : σ) : (Setoid σ →₀ K) →ₗ[K] (Setoid σ →₀ K) :=
  Finsupp.lsum ℕ fun P => (if P i j then d else 1) • Finsupp.lsingle (merge P i j)

open Classical in
/-- The join on one partition. -/
theorem joinOp_single (d : K) (i j : σ) (P : Setoid σ) (x : K) :
    joinOp d i j (single P x) = (if P i j then d else 1) • single (merge P i j) x := by
  rw [joinOp, Finsupp.lsum_single]
  rfl

open Classical in
/-- The detachment of the site `i` on the combinations of partitions: `i` is taken out of its
block, with the factor `c` when it was alone in it. -/
noncomputable def detachOp (c : K) (i : σ) : (Setoid σ →₀ K) →ₗ[K] (Setoid σ →₀ K) :=
  Finsupp.lsum ℕ fun P => (if IsAlone P i then c else 1) • Finsupp.lsingle (detach P i)

open Classical in
/-- The detachment on one partition. -/
theorem detachOp_single (c : K) (i : σ) (P : Setoid σ) (x : K) :
    detachOp c i (single P x) = (if IsAlone P i then c else 1) • single (detach P i) x := by
  rw [detachOp, Finsupp.lsum_single]
  rfl

/-- The operator of a letter on the combinations of partitions: an edge is absent or joins its
two sites, a new vertex joined to the old one keeps the partition or detaches its site, and a
new vertex not joined to the old one detaches its site. -/
noncomputable def letterOp (c d : K) (wt : ι → K × K) :
    Letter σ ι → (Setoid σ →₀ K) →ₗ[K] (Setoid σ →₀ K)
  | .edge i j x => (wt x).2 • LinearMap.id + (wt x).1 • joinOp d i j
  | .lift i x => (wt x).2 • detachOp c i + (wt x).1 • LinearMap.id
  | .cut i => detachOp c i

/-- The operator of a word on the combinations of partitions: the first letter acts first. -/
noncomputable def wordOp (c d : K) (wt : ι → K × K) :
    List (Letter σ ι) → (Setoid σ →₀ K) →ₗ[K] (Setoid σ →₀ K)
  | [] => LinearMap.id
  | a :: w => wordOp c d wt w ∘ₗ letterOp c d wt a

/-- The operator of a word that is put together from two words. -/
theorem wordOp_append (c d : K) (wt : ι → K × K) (u w : List (Letter σ ι)) :
    wordOp c d wt (u ++ w) = wordOp c d wt w ∘ₗ wordOp c d wt u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, wordOp, ih, wordOp, LinearMap.comp_assoc]

/-- The value of a combination of partitions at the end of a word: a partition counts `c` to
the number of its blocks minus one. -/
noncomputable def endValue (c : K) : (Setoid σ →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun P : Setoid σ => c ^ (Nat.card (Quotient P) - 1)

/-- The end value of one partition. -/
theorem endValue_single (c : K) (P : Setoid σ) (x : K) :
    endValue c (single P x) = x * c ^ (Nat.card (Quotient P) - 1) := by
  rw [endValue, Finsupp.linearCombination_single, smul_eq_mul]

/-- **The value of a word through its operator.** The value of a word on a partition is the end
value of the image of the partition under the operator of the word. -/
theorem wordValue_eq_endValue_wordOp (c d : K) (wt : ι → K × K) (w : List (Letter σ ι))
    (P : Setoid σ) :
    wordValue c d wt w P = endValue c (wordOp c d wt w (single P 1)) := by
  induction w generalizing P with
  | nil => rw [wordValue, wordOp, LinearMap.id_apply, endValue_single, one_mul]
  | cons a w ih =>
    have key : ∀ (Q : Setoid σ) (x : K),
        endValue c (wordOp c d wt w (single Q x)) = x * wordValue c d wt w Q := by
      intro Q x
      rw [ih, ← mul_one x, ← smul_eq_mul x 1, ← Finsupp.smul_single, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_one]
    cases a with
    | edge i j x =>
      rw [wordValue, wordOp, LinearMap.comp_apply, letterOp]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, joinOp_single, smul_eq_mul, key]
      ring
    | lift i x =>
      rw [wordValue, wordOp, LinearMap.comp_apply, letterOp]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, detachOp_single, smul_eq_mul, key]
      ring
    | cut i =>
      rw [wordValue, wordOp, LinearMap.comp_apply, letterOp]
      simp only [map_smul, detachOp_single, smul_eq_mul, key]
      ring

end Transfer

end Graph
