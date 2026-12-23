/-
Braiding data on words from coordinate braiding data.
-/
import Canon.Lemmas.BMW.Datum
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.BraidDatum

/-!
# Braiding data on words from coordinates

* `KazhdanWenzl.WordArray.crossingArr`, `cupArr`, `capArr`: the arrays with given coordinates.
* `KazhdanWenzl.BraidDatum.ofDatum`: a coordinate datum with the parameters `q` and `a = r` as a
  braiding datum on words.
-/

namespace KazhdanWenzl

universe u

namespace WordArray

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The crossing with the coefficient `f x y u v` from the word `uv` to the word `xy`. -/
def crossingArr (f : ι → ι → ι → ι → k) : Arr k ι
  | [u, v], [x, y] => f x y u v
  | _, _ => 0

/-- The cup with the coefficient `f i j` at the word `ij`. -/
def cupArr (f : ι → ι → k) : Arr k ι
  | [], [i, j] => f i j
  | _, _ => 0

/-- The cap with the coefficient `f i j` at the word `ij`. -/
def capArr (f : ι → ι → k) : Arr k ι
  | [i, j], [] => f i j
  | _, _ => 0

omit [Fintype ι] [DecidableEq ι] in
/-- A crossing array has degree from two to two. -/
theorem crossingArr_mem (f : ι → ι → ι → ι → k) : crossingArr f ∈ space k ι 2 2 := by
  intro K L h
  unfold crossingArr at h
  split at h <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
/-- A cup array has degree from zero to two. -/
theorem cupArr_mem (f : ι → ι → k) : cupArr f ∈ space k ι 0 2 := by
  intro K L h
  unfold cupArr at h
  split at h <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
/-- A cap array has degree from two to zero. -/
theorem capArr_mem (f : ι → ι → k) : capArr f ∈ space k ι 2 0 := by
  intro K L h
  unfold capArr at h
  split at h <;> simp_all

/-- A sum over the words of one more letter splits off the first letter. -/
theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List ι → M) :
    ∑ J ∈ words ι (n + 1), F J = ∑ i, ∑ J ∈ words ι n, F (i :: J) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun P _ => P.1 :: P.2) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro P hP
    simp only [Finset.mem_product, mem_words] at hP
    simp [mem_words, hP.2]
  · intro P _ P' _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  · intro J hJ
    rw [mem_words] at hJ
    obtain _ | ⟨i, J⟩ := J
    · simp at hJ
    · exact ⟨(i, J), by simpa [mem_words] using hJ, rfl⟩

/-- The entries of a composite through two strands. -/
theorem comp_two_apply (f g : Arr k ι) (K L : List ι) :
    comp 2 f g K L = ∑ i, ∑ j, f K [i, j] * g [i, j] L := by
  rw [comp_apply, sum_words_succ]
  simp only [sum_words_succ, words_zero, Finset.sum_singleton]

/-- The entries of a composite through three strands. -/
theorem comp_three_apply (f g : Arr k ι) (K L : List ι) :
    comp 3 f g K L = ∑ i, ∑ j, ∑ l, f K [i, j, l] * g [i, j, l] L := by
  rw [comp_apply, sum_words_succ]
  simp only [sum_words_succ, words_zero, Finset.sum_singleton]

end WordArray

open WordArray BMW

namespace BraidDatum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A coordinate datum with the parameters `q` and `r` as a braiding datum on words. -/
def ofDatum (P : TubaWenzl.Param k) (d : Datum k k ι) (hq : d.q = P.q) (hr : d.a = P.r) :
    BraidDatum P ι where
  X := crossingArr d.X
  C := cupArr d.C
  D := capArr d.D
  μ := d.μ
  X_mem := crossingArr_mem _
  C_mem := cupArr_mem _
  D_mem := capArr_mem _
  loop := by
    have h := d.loop'
    rw [hq, hr, P.skein, smul_eq_mul, mul_one] at h
    have hz : (P.q : k) - (P.q : k)⁻¹ ≠ 0 := fun h0 => d.hz (by
      rw [hq, sq, ← mul_inv_cancel₀ P.q.ne_zero]
      linear_combination (P.q : k) * h0)
    rw [mul_div_cancel_left₀ _ hz, add_sub_cancel] at h
    refine space_ext (comp_mem (cupArr_mem _) (capArr_mem _))
      (Submodule.smul_mem _ _ (one_mem 0)) fun K L hK hL => ?_
    rw [List.length_eq_zero_iff] at hK hL
    subst hK hL
    simpa [comp_two_apply, cupArr, capArr, one_apply] using h
  quad := by
    refine space_ext (comp_mem (crossingArr_mem _) (crossingArr_mem _))
      (Submodule.sub_mem _ (Submodule.add_mem _ (one_mem 2)
        (Submodule.smul_mem _ _ (crossingArr_mem _)))
        (Submodule.smul_mem _ _ (comp_mem (capArr_mem _) (cupArr_mem _)))) fun K L hK hL => ?_
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hK
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hL
    have h := d.quad x y u v
    simp only [smul_eq_mul, hq, hr] at h
    rw [comp_two_apply]
    simp only [crossingArr, mul_comm (d.X _ _ u v)]
    rw [h]
    simp [comp_apply, words_zero, one_apply, crossingArr, cupArr, capArr, TubaWenzl.Param.eta,
      eq_comm, -mul_eq_mul_left_iff]
    ring
  twist_C := by
    refine space_ext (comp_mem (cupArr_mem _) (crossingArr_mem _))
      (Submodule.smul_mem _ _ (cupArr_mem _)) fun K L hK hL => ?_
    rw [List.length_eq_zero_iff] at hK
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hL
    subst hK
    simpa [comp_two_apply, cupArr, crossingArr, hr] using d.twist_cup' x y
  twist_D := by
    refine space_ext (comp_mem (crossingArr_mem _) (capArr_mem _))
      (Submodule.smul_mem _ _ (capArr_mem _)) fun K L hK hL => ?_
    rw [List.length_eq_zero_iff] at hL
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hK
    subst hL
    simpa [comp_two_apply, capArr, crossingArr, hr] using d.twist_cap' u v
  braid := by
    refine space_ext
      (comp_mem (comp_mem (padR_mem (crossingArr_mem _) 1) (padL_mem 1 (crossingArr_mem _)))
        (padR_mem (crossingArr_mem _) 1))
      (comp_mem (comp_mem (padL_mem 1 (crossingArr_mem _)) (padR_mem (crossingArr_mem _) 1))
        (padL_mem 1 (crossingArr_mem _))) fun K L hK hL => ?_
    obtain ⟨u, v, t, rfl⟩ := List.length_eq_three.1 hK
    obtain ⟨x, y, w, rfl⟩ := List.length_eq_three.1 hL
    have h := d.ybe x y w u v t
    simp [comp_three_apply, padR, padL, kron_apply, one_apply, crossingArr, Finset.sum_mul]
    rw [sum₃_rot (fun r s p => d.X p s v t * d.X x r u p * d.X y w r s)]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  snake₁ := by
    refine space_ext (comp_mem (padL_mem 1 (cupArr_mem _)) (padR_mem (capArr_mem _) 1))
      (one_mem 1) fun K L hK hL => ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hK
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hL
    simpa [comp_three_apply, padR, padL, kron_apply, one_apply, cupArr, capArr]
      using d.snake_DC' i l
  snake₂ := by
    refine space_ext (comp_mem (padR_mem (cupArr_mem _) 1) (padL_mem 1 (capArr_mem _)))
      (one_mem 1) fun K L hK hL => ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hK
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hL
    simpa [comp_three_apply, padR, padL, kron_apply, one_apply, cupArr, capArr, eq_comm]
      using d.snake_CD l i
  slideC₁ := by
    refine space_ext
      (comp_mem (comp_mem (padL_mem 1 (cupArr_mem _)) (padR_mem (crossingArr_mem _) 1))
        (padL_mem 1 (crossingArr_mem _))) (padR_mem (cupArr_mem _) 1) fun K L hK hL => ?_
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hK
    obtain ⟨p, s, t, rfl⟩ := List.length_eq_three.1 hL
    have h := d.XXcup' p s t x
    simp [comp_three_apply, padR, padL, kron_apply, one_apply, crossingArr, cupArr,
      Finset.sum_mul]
    rw [← h, sum₃_rev]
  slideC₂ := by
    refine space_ext
      (comp_mem (comp_mem (padR_mem (cupArr_mem _) 1) (padL_mem 1 (crossingArr_mem _)))
        (padR_mem (crossingArr_mem _) 1)) (padL_mem 1 (cupArr_mem _)) fun K L hK hL => ?_
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hK
    obtain ⟨p, s, t, rfl⟩ := List.length_eq_three.1 hL
    have h := d.XXcup p s t x
    simp [comp_three_apply, padR, padL, kron_apply, one_apply, crossingArr, cupArr,
      Finset.sum_mul]
    rw [← h, sum₃_swap]
  slideD₁ := by
    refine space_ext
      (comp_mem (comp_mem (padR_mem (crossingArr_mem _) 1) (padL_mem 1 (crossingArr_mem _)))
        (padR_mem (capArr_mem _) 1)) (padL_mem 1 (capArr_mem _)) fun K L hK hL => ?_
    obtain ⟨u, v, t, rfl⟩ := List.length_eq_three.1 hK
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hL
    have h := d.capXX w u v t
    simp [comp_three_apply, padR, padL, kron_apply, one_apply, crossingArr, capArr,
      Finset.sum_mul]
    rw [← h]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  slideD₂ := by
    refine space_ext
      (comp_mem (comp_mem (padL_mem 1 (crossingArr_mem _)) (padR_mem (crossingArr_mem _) 1))
        (padL_mem 1 (capArr_mem _))) (padR_mem (capArr_mem _) 1) fun K L hK hL => ?_
    obtain ⟨u, v, t, rfl⟩ := List.length_eq_three.1 hK
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hL
    have h := d.capXX' w u v t
    simp [comp_three_apply, padR, padL, kron_apply, one_apply, crossingArr, capArr,
      Finset.sum_mul]
    rw [← h]
    simp only [mul_comm, mul_assoc]
  charge i l := by simpa [cupArr, capArr, smul_eq_mul] using d.charge i l
  X_balanced K L := by
    unfold crossingArr
    split
    · rename_i u v x y
      simpa [wordWeight] using (d.charge_X x y u v).symm
    · simp
  C_balanced K L := by
    unfold cupArr
    split
    · rename_i i j
      simpa [wordWeight] using (d.charge_C i j).symm
    · simp
  D_balanced K L := by
    unfold capArr
    split
    · rename_i i j
      simpa [wordWeight] using d.charge_D i j
    · simp

end BraidDatum

end KazhdanWenzl
