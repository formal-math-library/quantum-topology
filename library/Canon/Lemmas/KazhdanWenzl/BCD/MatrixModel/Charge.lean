/-
The charged diagonal sum of the generated system of a braiding datum.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Padded
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The charged sum of the diagonal coefficients

For a braiding datum with charge `μ`, `KazhdanWenzl.BraidDatum.charged B n` sends an array of
degrees `n`, `n` to the sum of its diagonal coefficients, each times the charge of its word.

* `KazhdanWenzl.BraidDatum.charged_comp_comm`: it is cyclic on the generated system.
* `KazhdanWenzl.BraidDatum.charged_close`: closing the last strand preserves it.
* `KazhdanWenzl.BraidDatum.charged_one`: its value on the identity is the power of the loop value.
* `KazhdanWenzl.BraidDatum.charged_eq_zero_of_isNilpotent`: it kills the nilpotent endomorphisms.
-/

namespace KazhdanWenzl

open CategoryTheory WordArray

universe u w

namespace WordArray

variable {k : Type u} [CommRing k] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- A sum over the words of a sum of lengths, by the two pieces. -/
theorem sum_words_append {M : Type*} [AddCommMonoid M] (n q : ℕ) (G : List ι → M) :
    ∑ J ∈ words ι (n + q), G J = ∑ A ∈ words ι n, ∑ B ∈ words ι q, G (A ++ B) := by
  rw [← sum_words_add n q fun A B => G (A ++ B)]
  exact Finset.sum_congr rfl fun J _ => by rw [List.take_append_drop]

/-- A sum over the words of one letter. -/
theorem sum_words_one {M : Type*} [AddCommMonoid M] (G : List ι → M) :
    ∑ J ∈ words ι 1, G J = ∑ i : ι, G [i] := by
  refine (Finset.sum_nbij (fun i => [i]) (fun i _ => mem_words.2 rfl) ?_ ?_ fun _ _ => rfl).symm
  · intro i _ j _ h
    simpa using h
  · intro J hJ
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 (mem_words.1 hJ)
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩

/-- A sum over the words of two letters. -/
theorem sum_words_two {M : Type*} [AddCommMonoid M] (G : List ι → M) :
    ∑ J ∈ words ι 2, G J = ∑ i : ι, ∑ j : ι, G [i, j] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, sum_words_append, sum_words_one]
  exact Finset.sum_congr rfl fun i _ => sum_words_one _

end WordArray

namespace BraidDatum

variable {k : Type u} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

/-- The charged sum of the diagonal coefficients in the degree `n`. -/
def charged (n : ℕ) : Arr k ι →ₗ[k] k where
  toFun f := ∑ L ∈ words ι n, wordWeight B.μ L * f L L
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

/-- The charged sum is the sum over words of the weighted diagonal coefficients. -/
theorem charged_apply (n : ℕ) (f : Arr k ι) :
    B.charged n f = ∑ L ∈ words ι n, wordWeight B.μ L * f L L := rfl

/-- In degree `0` the charged sum is the single coefficient. -/
theorem charged_zero (f : Arr k ι) : B.charged 0 f = f [] [] := by
  simp [charged_apply, words_zero, wordWeight]

/-- The charged sum is cyclic on the generated system. -/
theorem charged_comp_comm {m n : ℕ} {f : Arr k ι} (hf : f ∈ B.system.hom m n) (g : Arr k ι) :
    B.charged m (comp n f g) = B.charged n (comp m g f) := by
  simp only [charged_apply, WordArray.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
  linear_combination g J L * B.isBalanced_of_mem hf L J

/-- The coefficients of a closed array. -/
theorem close_coeff {n : ℕ} (f : Arr k ι) {K L : List ι} (hK : K.length = n)
    (hL : L.length = n) :
    B.close n n f K L = ∑ i, B.μ i * f (K ++ [i]) (L ++ [i]) := by
  have hpadL : ∀ (g : Arr k ι) (A A' M M' : List ι), A.length = n → A'.length = n →
      padL n g (A ++ M) (A' ++ M') = (if A = A' then 1 else 0) * g M M' := by
    intro g A A' M M' hA hA'
    simp [padL, kron_apply, one_apply, List.take_left' hA, List.take_left' hA',
      List.drop_left' hA, List.drop_left' hA', hA]
  have h1 : ∀ J, comp (n + 2) (padR (n + 1) (n + 1) f 1) (padL n B.D) J L =
      ∑ i, ∑ j, padR (n + 1) (n + 1) f 1 J (L ++ [i, j]) * B.D [i, j] [] := by
    intro J
    rw [WordArray.comp_apply, sum_words_append, Finset.sum_eq_single L, sum_words_two]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h := hpadL B.D L L [i, j] [] hL hL
      rw [List.append_nil, if_pos rfl, one_mul] at h
      rw [h]
    · intro A hA hne
      refine Finset.sum_eq_zero fun M _ => ?_
      have h := hpadL B.D A L M [] (mem_words.1 hA) hL
      rw [List.append_nil, if_neg hne, zero_mul] at h
      rw [h, mul_zero]
    · exact fun h => absurd (mem_words.2 hL) h
  rw [close_apply, WordArray.comp_apply, sum_words_append, Finset.sum_eq_single K, sum_words_two]
  · have h2 : ∀ i j i' j',
        padR (n + 1) (n + 1) f 1 (K ++ [i, j]) (L ++ [i', j']) =
          if j = j' then f (K ++ [i]) (L ++ [i']) else 0 := by
      intro i j i' j'
      rw [show K ++ [i, j] = (K ++ [i]) ++ [j] by simp,
        show L ++ [i', j'] = (L ++ [i']) ++ [j'] by simp, padR, kron_apply,
        List.take_left' (by simp [hK]), List.take_left' (by simp [hL]),
        List.drop_left' (by simp [hK]), List.drop_left' (by simp [hL]), one_apply]
      by_cases h : j = j'
      · simp [h]
      · simp [h]
    have h3 : ∀ i j, padL n B.C K (K ++ [i, j]) = B.C [] [i, j] := by
      intro i j
      have h := hpadL B.C K K [] [i, j] hK hK
      rwa [List.append_nil, if_pos rfl, one_mul] at h
    simp only [h1, h2, h3]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc ∑ i', ∑ j, B.C [] [i, j] * (f (K ++ [i]) (L ++ [i']) * B.D [i', j] [])
        = ∑ i', f (K ++ [i]) (L ++ [i']) * ∑ j, B.C [] [i, j] * B.D [i', j] [] := by
          simp only [Finset.mul_sum, mul_left_comm]
      _ = B.μ i * f (K ++ [i]) (L ++ [i]) := by
          simp only [B.charge, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            mul_comm]
  · intro A hA hne
    refine Finset.sum_eq_zero fun M _ => ?_
    have h := hpadL B.C K A [] M hK (mem_words.1 hA)
    rw [List.append_nil, if_neg (Ne.symm hne), zero_mul] at h
    rw [h, zero_mul]
  · exact fun h => absurd (mem_words.2 hK) h

/-- Closing the last strand preserves the charged sum. -/
theorem charged_close (n : ℕ) (f : Arr k ι) :
    B.charged n (B.close n n f) = B.charged (n + 1) f := by
  rw [charged_apply, charged_apply, sum_words_append]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [B.close_coeff f (mem_words.1 hL) (mem_words.1 hL), sum_words_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordWeight_append, show wordWeight B.μ [i] = B.μ i by simp [wordWeight], mul_assoc]

/-- The charged sum of the identity is the power of the loop value. -/
theorem charged_one : ∀ n, B.charged n (one k ι n) = P.d ^ n
  | 0 => by simp [charged_zero, one_apply]
  | n + 1 => by
    rw [← padR_one n 1, ← B.charged_close, B.close_padR (WordArray.one_mem n), map_smul,
      charged_one n, smul_eq_mul, pow_succ']

/-- The endomorphisms of a degree as matrices on the words. -/
def toMatrix (n : ℕ) :
    End (B.obj n) →ₐ[k] Matrix {L // L ∈ words ι n} {L // L ∈ words ι n} k :=
  AlgHom.ofLinearMap
    { toFun := fun f => Matrix.of fun L K => f.1 K.1 L.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      ext L K
      change one k ι n K.1 L.1 = _
      rw [Matrix.one_apply, one_apply, mem_words.1 K.2]
      by_cases h : L = K
      · simp [h]
      · simp [h, Subtype.val_injective.ne (Ne.symm h)])
    fun f g => by
      ext L K
      change comp n g.1 f.1 K.1 L.1 = ∑ J : {L // L ∈ words ι n}, f.1 J.1 L.1 * g.1 K.1 J.1
      rw [WordArray.comp_apply, Finset.sum_coe_sort (words ι n) fun J => f.1 J L.1 * g.1 K.1 J]
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _

/-- The charged sum kills the nilpotent endomorphisms. -/
theorem charged_eq_zero_of_isNilpotent {n : ℕ} {f : End (B.obj n)} (hf : IsNilpotent f) :
    B.charged n f.1 = 0 := by
  let W : Matrix {L // L ∈ words ι n} {L // L ∈ words ι n} k :=
    Matrix.diagonal fun L => wordWeight B.μ L.1
  have hc : Commute W (B.toMatrix n f) := by
    ext L K
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (wordWeight B.μ K.1)]
    exact (B.isBalanced_of_mem f.2 K.1 L.1).symm
  have hsum : B.charged n f.1 = (W * B.toMatrix n f).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, W, Matrix.diagonal_mul]
    rw [charged_apply, ← Finset.sum_coe_sort (words ι n)]
    rfl
  rw [hsum]
  exact (Matrix.isNilpotent_trace_of_isNilpotent
    (hc.isNilpotent_mul_left (hf.map (B.toMatrix n)))).eq_zero

end BraidDatum

end KazhdanWenzl
