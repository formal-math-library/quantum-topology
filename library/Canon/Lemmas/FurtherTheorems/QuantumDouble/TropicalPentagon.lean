import Canon.Cluster.DonaldsonThomas
import Canon.Lemmas.Cluster.ExchangeType

/-!
# The pentagon of the basic tropical points

In a skew-symmetric seed with `ε i j = ± 1` the mutations in the directions `i`, `j`, `i`, `j`, `i`
exchange `i` and `j`: the basic tropical points return, up to this exchange.

## Main result

* `FurtherTheorems.QuantumDouble.tropicalXRun_pentagon`: the basic tropical points return.
-/

open Cluster

namespace FurtherTheorems.QuantumDouble

variable {I : Type*} [DecidableEq I]

/-- The change of a coordinate with the matrix entry `p` in a mutation at a coordinate `u`. -/
def tropicalShift (p u : ℤ) : ℤ := -(p * min 0 (-Int.sign p * u))

/-- A coordinate does not change in a mutation at a coordinate zero. -/
theorem tropicalShift_zero (p : ℤ) : tropicalShift p 0 = 0 := by simp [tropicalShift]

/-- The change in a mutation at a coordinate one. -/
theorem tropicalShift_one (p : ℤ) : tropicalShift p 1 = max p 0 := by
  rcases lt_trichotomy p 0 with h | rfl | h
  · simp [tropicalShift, Int.sign_eq_neg_one_of_neg h, h.le]
  · simp [tropicalShift]
  · simp [tropicalShift, Int.sign_eq_one_of_pos h, h.le]

/-- The change in a mutation at a coordinate minus one. -/
theorem tropicalShift_neg_one (p : ℤ) : tropicalShift p (-1) = min p 0 := by
  rcases lt_trichotomy p 0 with h | rfl | h
  · simp [tropicalShift, Int.sign_eq_neg_one_of_neg h, h.le]
  · simp [tropicalShift]
  · simp [tropicalShift, Int.sign_eq_one_of_pos h, h.le]

/-- The coordinates `u` and `v` of a point at `i` and `j`, where the matrix has the entry `e`. -/
structure IsPairState (i j : I) (e : ℤ) (ε : Matrix I I ℤ) (x : I → ℤ) (u v : ℤ) : Prop where
  /-- The entry at `i` and `j`. -/
  left : ε i j = e
  /-- The opposite entry. -/
  right : ε j i = -e
  /-- The coordinate at `i`. -/
  fst : x i = u
  /-- The coordinate at `j`. -/
  snd : x j = v

/-- The coordinate `w` of a point at `a`, where the matrix has the entries `p` and `r` at `i` and
`j`. -/
structure IsSideState (i j a : I) (ε : Matrix I I ℤ) (x : I → ℤ) (p r w : ℤ) : Prop where
  /-- The entry at `i`. -/
  fst : ε a i = p
  /-- The entry at `j`. -/
  snd : ε a j = r
  /-- The coordinate at `a`. -/
  coord : x a = w

variable {i j a : I} {e : ℤ} {ε : Matrix I I ℤ} {x : I → ℤ} {p r u v w : ℤ}

/-- The two coordinates after a mutation, in the opposite order. -/
theorem IsPairState.step (hij : i ≠ j) (h : IsPairState i j e ε x u v) :
    IsPairState j i e (matrixMutation id ε i) (tropicalXMutation ε i x)
      (v + tropicalShift (-e) u) (-u) where
  left := by rw [matrixMutation_of_eq id ε i j i (.inr rfl), h.right, neg_neg]
  right := by rw [matrixMutation_of_eq id ε i i j (.inl rfl), h.left]
  fst := by
    simp only [tropicalXMutation, if_neg hij.symm, h.right, h.fst, h.snd, tropicalShift,
      sub_eq_add_neg]
  snd := by simp only [tropicalXMutation, if_true, h.fst]

/-- A third coordinate after a mutation. -/
theorem IsSideState.step (hij : i ≠ j) (hai : a ≠ i) (h : IsPairState i j e ε x u v)
    (h' : IsSideState i j a ε x p r w) :
    IsSideState j i a (matrixMutation id ε i) (tropicalXMutation ε i x)
      (r + max p 0 * e + p * max (-e) 0) (-p) (w + tropicalShift p u) where
  fst := by
    rw [matrixMutation_of_ne id ε i a j hai hij.symm]
    simp only [id, h'.fst, h'.snd, h.left]
  snd := by rw [matrixMutation_of_eq id ε i a i (.inr rfl), h'.fst]
  coord := by
    simp only [tropicalXMutation, if_neg hai, h'.fst, h.fst, h'.coord, tropicalShift,
      sub_eq_add_neg]

/-- **The pentagon.**  Where `ε i j = ± 1`, the mutations in the directions `i`, `j`, `i`, `j`, `i`
bring the basic tropical points back, up to the exchange of `i` and `j`. -/
theorem tropicalXRun_pentagon (hε : ∀ a b, ε a b = -ε b a) (hij : i ≠ j)
    (he : ε i j = 1 ∨ ε i j = -1) (l b : I) :
    tropicalXRun ε [i, j, i, j, i] (Pi.single l 1) (Equiv.swap i j b) = if l = b then 1 else 0 := by
  set x : I → ℤ := Pi.single l 1 with hx
  have huv : x i = 0 ∧ x j = 0 ∨ x i = 1 ∧ x j = 0 ∨ x i = 0 ∧ x j = 1 := by
    by_cases hi : l = i
    · subst hi
      simp [hx, hij.symm]
    · by_cases hj : l = j
      · subst hj
        simp [hx, hij]
      · simp [hx, Ne.symm hi, Ne.symm hj]
  have hb : (if l = b then 1 else 0) = x b := by simp [hx, Pi.single_apply, eq_comm]
  have h0 : IsPairState i j (ε i j) ε x (x i) (x j) := ⟨rfl, hε j i, rfl, rfl⟩
  have h1 := h0.step hij
  have h2 := h1.step hij.symm
  have h3 := h2.step hij
  have h4 := h3.step hij.symm
  have h5 := h4.step hij
  have e1 : tropicalShift 1 1 = 1 := rfl
  have e2 : tropicalShift 1 (-1) = 0 := rfl
  have e3 : tropicalShift (-1) 1 = 0 := rfl
  have e4 : tropicalShift (-1) (-1) = -1 := rfl
  rw [hb]
  by_cases hbi : b = i
  · rw [hbi, Equiv.swap_apply_left]
    refine h5.fst.trans ?_
    rcases he with he | he <;> rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp [he, hu, hv, tropicalShift]
  by_cases hbj : b = j
  · rw [hbj, Equiv.swap_apply_right]
    refine h5.snd.trans ?_
    rcases he with he | he <;> rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp [he, hu, hv, tropicalShift]
  have s0 : IsSideState i j b ε x (ε b i) (ε b j) (x b) := ⟨rfl, rfl, rfl⟩
  have s5 := ((((s0.step hij hbi h0).step hij.symm hbj h1).step hij hbi h2).step hij.symm hbj
    h3).step hij hbi h4
  rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
  refine s5.coord.trans ?_
  rcases he with he | he <;> rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    simp [he, hu, hv, tropicalShift_zero, tropicalShift_one, tropicalShift_neg_one, e1, e2, e3,
      e4] <;> omega

end FurtherTheorems.QuantumDouble
