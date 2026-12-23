/-
Continuity in the parameter of the action of the Hecke algebras on words.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.Operators
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuity of the action on words in the parameter

For every unit `q` of `ℂ` the Hecke algebra with parameter `q ^ 2` on `m` strands acts on the
words of length `m` in `n` letters (`QuantumGroup.OqSL.wordRep`), on one and the same vector
space. A family of elements `x q` of these algebras *acts continuously on words at `q₀`*
(`QuantumGroup.OqSL.WordContinuousAt`) when every matrix coefficient of the action of `x q` is a
function of `q` continuous at `q₀`. The families with this property contain the generators and
are closed under the operations of the algebras, under multiplication by continuous scalar
functions and under the inclusions of the tower; every element of the algebra at `q₀` is the
value of such a family.

The parameters `q` with `q ^ 2` admissible, for which the seminormal forms describe the action on
words, accumulate at every `q₀` (`frequently_admissible`). Hence an identity between the actions
of two such families that holds whenever `q ^ 2` is admissible also holds at `q₀`
(`WordContinuousAt.wordRep_eq`), for instance at a root of unity, and so does the property that
one family acts by a scalar multiple of another (`WordContinuousAt.exists_wordRep_eq_smul`).
-/

open Filter Topology HeckeAlgebraB HeckeAlgebraB.TensorRep

namespace QuantumGroup

namespace OqSL

variable {n m : ℕ} {q₀ : ℂˣ}

/-- A family of elements of the Hecke algebras with parameters `q ^ 2`, one for every unit `q`
of `ℂ`, acts continuously at `q₀` on the words of length `m` in `n` letters: every matrix
coefficient of the action of the element at `q` on words is a function of `q` that is continuous
at `q₀`. -/
def WordContinuousAt (n : ℕ) {m : ℕ}
    (x : ∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) (q₀ : ℂˣ) : Prop :=
  ∀ J L : Fin m → Fin n,
    ContinuousAt (fun q : ℂˣ => wordRep q n m (x q) (Finsupp.single J 1) L) q₀

/-- The constant family `1` acts continuously on words. -/
theorem wordContinuousAt_one (n m : ℕ) (q₀ : ℂˣ) :
    WordContinuousAt n (fun q : ℂˣ => (1 : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m))
      q₀ := by
  intro J L
  simp only [map_one, Module.End.one_apply]
  exact continuousAt_const

/-- The constant family `0` acts continuously on words. -/
theorem wordContinuousAt_zero (n m : ℕ) (q₀ : ℂˣ) :
    WordContinuousAt n (fun q : ℂˣ => (0 : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m))
      q₀ := by
  intro J L
  simp only [map_zero, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact continuousAt_const

/-- The family of the generators `T i` acts continuously on words. -/
theorem wordContinuousAt_T (n : ℕ) {m : ℕ} (i : Fin (m - 1)) (q₀ : ℂˣ) :
    WordContinuousAt n (fun q : ℂˣ => T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) q₀ := by
  intro J L
  have h : ∀ q : ℂˣ, wordRep q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) (Finsupp.single J 1) L =
      alpha ((q : ℂ) ^ 2) (fun _ => (q : ℂ) ^ 2) (L (posL i)) (L (posR i)) *
          (Finsupp.single J (1 : ℂ)) L +
        beta (q : ℂ) (L (posL i)) (L (posR i)) *
          (Finsupp.single J (1 : ℂ)) (L ∘ Equiv.swap (posL i) (posR i)) := by
    intro q
    rw [rep_T, op_apply]
  simp only [h]
  have hq : ContinuousAt (fun q : ℂˣ => (q : ℂ)) q₀ := Units.continuous_val.continuousAt
  refine ContinuousAt.add (ContinuousAt.mul ?_ continuousAt_const)
    (ContinuousAt.mul ?_ continuousAt_const)
  · unfold alpha
    split_ifs
    · exact hq.pow 2
    · exact continuousAt_const
    · exact (hq.pow 2).sub continuousAt_const
  · unfold beta
    split_ifs
    · exact continuousAt_const
    · exact hq

section Closure

variable {x y : ∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}

/-- The sum of two families that act continuously on words acts continuously on words. -/
theorem WordContinuousAt.add (hx : WordContinuousAt n x q₀) (hy : WordContinuousAt n y q₀) :
    WordContinuousAt n (fun q => x q + y q) q₀ := by
  intro J L
  simp only [map_add, LinearMap.add_apply, Finsupp.add_apply]
  exact (hx J L).add (hy J L)

/-- The multiple of a family that acts continuously on words by a scalar function of the
parameter that is continuous at `q₀` acts continuously on words. -/
theorem WordContinuousAt.smul {c : ℂˣ → ℂ} (hc : ContinuousAt c q₀)
    (hx : WordContinuousAt n x q₀) : WordContinuousAt n (fun q => c q • x q) q₀ := by
  intro J L
  simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  exact hc.mul (hx J L)

/-- The negative of a family that acts continuously on words acts continuously on words. -/
theorem WordContinuousAt.neg (hx : WordContinuousAt n x q₀) :
    WordContinuousAt n (fun q => -x q) q₀ := by
  intro J L
  simp only [map_neg, LinearMap.neg_apply, Finsupp.neg_apply]
  exact (hx J L).neg

/-- The difference of two families that act continuously on words acts continuously on
words. -/
theorem WordContinuousAt.sub (hx : WordContinuousAt n x q₀) (hy : WordContinuousAt n y q₀) :
    WordContinuousAt n (fun q => x q - y q) q₀ := by
  intro J L
  simp only [map_sub, LinearMap.sub_apply, Finsupp.sub_apply]
  exact (hx J L).sub (hy J L)

/-- The product of two families that act continuously on words acts continuously on words: a
matrix coefficient of a product is a finite sum of products of matrix coefficients. -/
theorem WordContinuousAt.mul (hx : WordContinuousAt n x q₀) (hy : WordContinuousAt n y q₀) :
    WordContinuousAt n (fun q => x q * y q) q₀ := by
  intro J L
  have h : ∀ q : ℂˣ, wordRep q n m (x q * y q) (Finsupp.single J 1) L =
      ∑ K : Fin m → Fin n, wordRep q n m (y q) (Finsupp.single J 1) K *
        wordRep q n m (x q) (Finsupp.single K 1) L := by
    intro q
    rw [map_mul, Module.End.mul_apply, apply_eq_sum, Finsupp.sum_fintype]
    · rfl
    · intro K
      exact zero_mul _
  simp only [h]
  exact tendsto_finsetSum _ fun K _ => (hy J K).mul (hx K L)

/-- The product of a list of families that act continuously on words acts continuously on
words. -/
theorem WordContinuousAt.list_prod
    {l : List (∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)}
    (h : ∀ z ∈ l, WordContinuousAt n z q₀) :
    WordContinuousAt n (fun q => (l.map fun z => z q).prod) q₀ := by
  induction l with
  | nil => simpa using wordContinuousAt_one n m q₀
  | cons z l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h z List.mem_cons_self).mul (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- The sum over a finite set of families that act continuously on words acts continuously on
words. -/
theorem WordContinuousAt.sum {ι : Type*} {s : Finset ι}
    {z : ι → ∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}
    (h : ∀ i ∈ s, WordContinuousAt n (z i) q₀) :
    WordContinuousAt n (fun q => ∑ i ∈ s, z i q) q₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wordContinuousAt_zero n m q₀
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The image in the next Hecke algebra of the tower of a family that acts continuously on words
acts continuously on words: it acts on the first letters and leaves the last one alone. -/
theorem WordContinuousAt.incl (hx : WordContinuousAt n x q₀) :
    WordContinuousAt n
      (fun q => HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x q)) q₀ := by
  intro J L
  have hJ : (Finsupp.single J (1 : ℂ)) = app m (J (Fin.last m)) (bas (Fin.init J)) := by
    rw [app_bas, Fin.snoc_init_self]
    rfl
  have h : ∀ q : ℂˣ, wordRep q n (m + 1)
        (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x q))
        (Finsupp.single J 1) L =
      if L (Fin.last m) = J (Fin.last m) then
        wordRep q n m (x q) (Finsupp.single (Fin.init J) 1) (Fin.init L) else 0 := by
    intro q
    rw [hJ, rep_incl_app]
    split_ifs with hL
    · conv_lhs => rw [← Fin.snoc_init_self L, hL]
      rw [app_apply_snoc]
      rfl
    · exact app_apply_of_ne _ _ _ hL
  simp only [h]
  split_ifs
  · exact hx _ _
  · exact continuousAt_const

end Closure

/-- The family of the `j`-th Jucys–Murphy elements acts continuously on words. -/
theorem wordContinuousAt_jm (n m j : ℕ) (q₀ : ℂˣ) :
    WordContinuousAt n (fun q : ℂˣ => ContentRep.jm (q ^ 2) m j) q₀ := by
  induction j with
  | zero => exact wordContinuousAt_zero n m q₀
  | succ j ih =>
    have hg : WordContinuousAt n
        (fun q : ℂˣ => ContentRep.genN ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m j) q₀ := by
      unfold ContentRep.genN
      split_ifs with h
      · exact wordContinuousAt_T n ⟨j, h⟩ q₀
      · exact wordContinuousAt_zero n m q₀
    have hc : ContinuousAt (fun q : ℂˣ => (((q ^ 2)⁻¹ : ℂˣ) : ℂ)) q₀ :=
      (Units.continuous_val.comp (continuous_pow 2).inv).continuousAt
    exact WordContinuousAt.smul hc (((hg.mul ih).mul hg).add hg)

/-- Every element of the Hecke algebra with parameter `q₀ ^ 2` is the value at `q₀` of a family
of elements of the Hecke algebras with parameters `q ^ 2` that acts continuously on words. -/
theorem exists_wordContinuousAt (n : ℕ) {m : ℕ} (q₀ : ℂˣ)
    (h : HeckeAlgebraB ℂ ((q₀ : ℂ) ^ 2 - 1) ((q₀ : ℂ) ^ 2) m) :
    ∃ x : ∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m,
      x q₀ = h ∧ WordContinuousAt n x q₀ := by
  induction h using HeckeAlgebraB.Induced.induction_left with
  | h1 => exact ⟨fun _ => 1, rfl, wordContinuousAt_one n m q₀⟩
  | hadd a b ha hb =>
    obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact ⟨fun q => x q + y q, rfl, hx.add hy⟩
  | hsmul r a ha =>
    obtain ⟨x, rfl, hx⟩ := ha
    exact ⟨fun q => r • x q, rfl, hx.smul continuousAt_const⟩
  | hmul i a ha =>
    obtain ⟨x, rfl, hx⟩ := ha
    exact ⟨fun q => T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i * x q, rfl,
      (wordContinuousAt_T n i q₀).mul hx⟩

/-- Every neighbourhood of a unit `q₀` of `ℂ` contains units `q` with `q ^ 2` admissible: those
of absolute value different from `1`, which are not roots of unity. -/
theorem frequently_admissible (q₀ : ℂˣ) : ∃ᶠ q in 𝓝 q₀, ContentRep.Admissible (q ^ 2) := by
  have h1 : Dense (Metric.sphere (0 : ℂ) 1)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (interior_sphere (0 : ℂ) one_ne_zero)
  have h2 : Dense ((Units.val : ℂˣ → ℂ) ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ) :=
    h1.preimage Units.isOpenMap_val
  refine (mem_closure_iff_frequently.1 (h2 q₀)).mono fun q hq => ?_
  refine ContentRep.admissible_sq_of_not_isOfFinOrder q fun hfin => hq ?_
  obtain ⟨k, hk, hqk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have h3 : (q : ℂ) ^ k = 1 := by simpa using congrArg Units.val hqk
  simpa using Complex.norm_eq_one_of_pow_eq_one h3 hk.ne'

section Limit

variable {x y : ∀ q : ℂˣ, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}

/-- **Identities on words pass to the limit.** If two families of elements of the Hecke algebras
act continuously on words at `q₀` and act on words by the same operator whenever `q ^ 2` is
admissible, then they act by the same operator at `q₀`. -/
theorem WordContinuousAt.wordRep_eq (hx : WordContinuousAt n x q₀)
    (hy : WordContinuousAt n y q₀)
    (h : ∀ q : ℂˣ, ContentRep.Admissible (q ^ 2) → wordRep q n m (x q) = wordRep q n m (y q)) :
    wordRep q₀ n m (x q₀) = wordRep q₀ n m (y q₀) := by
  apply hom_ext_bas
  intro J
  ext L
  exact tendsto_nhds_unique_of_frequently_eq (hx J L) (hy J L)
    ((frequently_admissible q₀).mono fun q hq => by rw [h q hq])

/-- Identities between endomorphisms of the comodule of words pass to the limit: if two families
of elements of the Hecke algebras act continuously on words at `q₀` and give the same
endomorphism of the comodule of words whenever `q ^ 2` is admissible, then they give the same
endomorphism at `q₀`. -/
theorem WordContinuousAt.heckeEnd_eq (hx : WordContinuousAt n x q₀)
    (hy : WordContinuousAt n y q₀)
    (h : ∀ q : ℂˣ, ContentRep.Admissible (q ^ 2) → heckeEnd q n m (x q) = heckeEnd q n m (y q)) :
    heckeEnd q₀ n m (x q₀) = heckeEnd q₀ n m (y q₀) :=
  (heckeEnd_eq_iff q₀ n m _ _).2
    (hx.wordRep_eq hy fun q hq => (heckeEnd_eq_iff q n m _ _).1 (h q hq))

/-- **Proportionality on words passes to the limit.** Let two families of elements of the Hecke
algebras act continuously on words at `q₀`, and let the first act by a scalar multiple of the
second whenever `q ^ 2` is admissible. If at `q₀` the first acts by zero whenever the second
does, then at `q₀` the first acts by a scalar multiple of the second. -/
theorem WordContinuousAt.exists_wordRep_eq_smul (hx : WordContinuousAt n x q₀)
    (hy : WordContinuousAt n y q₀)
    (h : ∀ q : ℂˣ, ContentRep.Admissible (q ^ 2) →
      ∃ c : ℂ, wordRep q n m (x q) = c • wordRep q n m (y q))
    (h0 : wordRep q₀ n m (y q₀) = 0 → wordRep q₀ n m (x q₀) = 0) :
    ∃ c : ℂ, wordRep q₀ n m (x q₀) = c • wordRep q₀ n m (y q₀) := by
  have hminor : ∀ J L J' L' : Fin m → Fin n,
      wordRep q₀ n m (x q₀) (Finsupp.single J 1) L *
          wordRep q₀ n m (y q₀) (Finsupp.single J' 1) L' =
        wordRep q₀ n m (x q₀) (Finsupp.single J' 1) L' *
          wordRep q₀ n m (y q₀) (Finsupp.single J 1) L := by
    intro J L J' L'
    refine tendsto_nhds_unique_of_frequently_eq ((hx J L).mul (hy J' L'))
      ((hx J' L').mul (hy J L)) ((frequently_admissible q₀).mono fun q hq => ?_)
    obtain ⟨c, hc⟩ := h q hq
    have e : ∀ J L : Fin m → Fin n, wordRep q n m (x q) (Finsupp.single J 1) L =
        c * wordRep q n m (y q) (Finsupp.single J 1) L := fun J L => by
      rw [hc]
      rfl
    simp only [Pi.mul_apply]
    rw [e J L, e J' L']
    ring
  by_cases hY : wordRep q₀ n m (y q₀) = 0
  · exact ⟨0, by rw [h0 hY, zero_smul]⟩
  · obtain ⟨J', L', hne⟩ : ∃ J' L' : Fin m → Fin n,
        wordRep q₀ n m (y q₀) (Finsupp.single J' 1) L' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hY (hom_ext_bas fun J => ?_)
      ext L
      exact hcon J L
    refine ⟨wordRep q₀ n m (x q₀) (Finsupp.single J' 1) L' /
      wordRep q₀ n m (y q₀) (Finsupp.single J' 1) L', hom_ext_bas fun J => ?_⟩
    ext L
    have := hminor J L J' L'
    simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    exact this

end Limit

end OqSL

end QuantumGroup
