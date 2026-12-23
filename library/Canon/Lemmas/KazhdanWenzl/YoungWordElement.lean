/-
The quasi-idempotent of a diagram and the path element of its row reading tableau at a root of
unity.
-/
import Canon.Lemmas.Hecke.Seminormal.YoungScalarUnit
import Canon.Lemmas.KazhdanWenzl.SmallDiagramPath
import Canon.Lemmas.KazhdanWenzl.WordPathEigen
import Canon.Lemmas.KazhdanWenzl.WordPathIdempotent

/-!
# The quasi-idempotent of a diagram at a root of unity

Let `e = A T_β B T_β⁻¹` be the quasi-idempotent of a diagram with fewer than `n` rows, for its
row and column reading tableaux, in the Hecke algebra with parameter `q ^ 2`, and let `p` be the
element of the row reading tableau, which is regular at `q ^ 2`.  At the admissible parameters
`p` is a matrix unit and `e` has only the row of `p`.  The action on words with enough letters is
faithful, so by continuity `p e = e` and `p e p = c • p` in the algebra.  The trace with Markov
parameter `0` is `1` at `e`, so `c ≠ 0`.

## Main results

* `QuantumGroup.OqSL.wordRep_injective`: the action on words with enough letters is faithful.
* `QuantumGroup.OqSL.exists_ne_zero_pathElt_mul_youngElt`: `p e = e`, `p e p = c • p` and
  `e e = c • e` with `c ≠ 0`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram CategoryTheory Filter Topology

namespace HeckeAlgebraB

namespace ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- At an admissible parameter the matrix unit of the row reading tableau fixes the
quasi-idempotent from the left, as the matrix of the latter has only this row. -/
theorem matUnit_mul_youngElt (ht : Admissible t) {P Q : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) (β : Equiv.Perm (Fin (m + 1)))
    (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    matUnit ht P P * youngElt t P Q β Y = youngElt t P Q β Y := by
  classical
  apply seminormalRep_injective ht
  rw [map_mul, seminormalRep_matUnit ht rfl]
  ext U V
  by_cases hU : U = P
  · subst hU
    rw [Matrix.single_mul_apply_same, one_mul]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hU,
      seminormalRep_youngElt_of_ne ht hP hQ hPQ β _ hU]

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

/-- The Hecke algebra acts faithfully on the words with at least as many letters as places. -/
theorem wordRep_injective {k : Type*} [Field k] (q : kˣ) {n m : ℕ} (h : m ≤ n) :
    Function.Injective (wordRep q n m) := by
  intro x y hxy
  refine TensorRep.orbit_injective ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
    (sq (q : k)).symm (fun _ => Or.inl rfl) q.ne_zero (Fin.castLE h) (Fin.castLE_injective h) ?_
  rw [TensorRep.orbit_apply, TensorRep.orbit_apply]
  exact congrArg (fun f : Module.End k ((Fin m → Fin n) →₀ k) => f _) hxy

variable {n m : ℕ} {q₀ : ℂˣ}

/-- The product of the generators along a word acts continuously on words. -/
theorem wordContinuousAt_prod_genT (n : ℕ) (w : List (Fin m)) (q₀ : ℂˣ) :
    WordContinuousAt n
      (fun p : ℂˣ => ((w.map (genT (p ^ 2))).prod :
        HeckeAlgebraB ℂ ((p : ℂ) ^ 2 - 1) ((p : ℂ) ^ 2) (m + 1))) q₀ := by
  induction w with
  | nil => simpa using wordContinuousAt_one n (m + 1) q₀
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (wordContinuousAt_T n (m := m + 1) i q₀).mul ih

/-- The lift of a permutation acts continuously on words. -/
theorem wordContinuousAt_permT (n : ℕ) (π : Equiv.Perm (Fin (m + 1))) (q₀ : ℂˣ) :
    WordContinuousAt n
      (fun p : ℂˣ => (permT (p ^ 2) π :
        HeckeAlgebraB ℂ ((p : ℂ) ^ 2 - 1) ((p : ℂ) ^ 2) (m + 1))) q₀ := by
  obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
  have e : ∀ p : ℂˣ, permT (p ^ 2) (Garside.Perm.wordPerm w) = (w.map (genT (p ^ 2))).prod :=
    fun p => Garside.Perm.permBraid_wordPerm (braidRel_genT _) hw
  simp only [e]
  exact wordContinuousAt_prod_genT n w q₀

/-- A right inverse of the product of the generators along a word that acts continuously on
words. -/
theorem exists_wordContinuousAt_prod_genT_inverse (n : ℕ) (w : List (Fin m)) (q₀ : ℂˣ) :
    ∃ Y : ∀ p : ℂˣ, HeckeAlgebraB ℂ ((p : ℂ) ^ 2 - 1) ((p : ℂ) ^ 2) (m + 1),
      WordContinuousAt n Y q₀ ∧
        ∀ p : ℂˣ, (w.map (genT (p ^ 2))).prod * Y p = 1 := by
  induction w with
  | nil => exact ⟨fun _ => 1, wordContinuousAt_one n _ q₀, fun p => by simp⟩
  | cons i w ih =>
    obtain ⟨Y, hY, hw⟩ := ih
    refine ⟨fun p => Y p * ((((p ^ 2)⁻¹ : ℂˣ) : ℂ) •
      (T ((p : ℂ) ^ 2 - 1) ((p : ℂ) ^ 2) (n := m + 1) i - ((p : ℂ) ^ 2 - 1) • 1)),
      hY.mul (WordContinuousAt.smul
        (Units.continuous_val.comp (continuous_pow 2).inv).continuousAt
        ((wordContinuousAt_T n (m := m + 1) i q₀).sub
          ((wordContinuousAt_one n _ q₀).smul
            (((Units.continuous_val.pow 2).sub continuous_const).continuousAt)))), fun p => ?_⟩
    have hp : (((p ^ 2)⁻¹ : ℂˣ) : ℂ) * (p : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
    have hT := genT_mul_self (R := ℂ) (p ^ 2) i
    simp only [genT, Units.val_pow_eq_pow_val] at hT
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc _ (Y p), hw, one_mul]
    simp only [genT, Units.val_pow_eq_pow_val]
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hT, add_sub_cancel_left, smul_smul, hp,
      one_smul]

/-- The weighted sum over the stabiliser of a colouring acts continuously on words. -/
theorem wordContinuousAt_stabSum {ι : Type*} [DecidableEq ι] (n : ℕ) (f : Fin (m + 1) → ι)
    {c : ℂˣ → ℂ} (hc : ContinuousAt c q₀) :
    WordContinuousAt n
      (fun p : ℂˣ => (Garside.Perm.stabSum (genT (p ^ 2)) (c p) f :
        HeckeAlgebraB ℂ ((p : ℂ) ^ 2 - 1) ((p : ℂ) ^ 2) (m + 1))) q₀ := by
  simp only [Garside.Perm.stabSum]
  exact WordContinuousAt.sum fun π _ => (wordContinuousAt_permT n π q₀).smul (hc.pow _)

/-- The quasi-idempotents for the inverses of the lifts of `β` form a family that acts continuously
on words. -/
theorem exists_wordContinuousAt_youngElt (n : ℕ) (P Q : Std (m + 1))
    (β : Equiv.Perm (Fin (m + 1))) (q₀ : ℂˣ) :
    ∃ e Z : ∀ p : ℂˣ, HeckeAlgebraB ℂ (((p ^ 2 : ℂˣ) : ℂ) - 1) ((p ^ 2 : ℂˣ) : ℂ) (m + 1),
      WordContinuousAt n e q₀ ∧ (∀ p, permT (p ^ 2) β * Z p = 1) ∧
        ∀ p, e p = youngElt (p ^ 2) P Q β (Z p) := by
  obtain ⟨w, hw, hwred⟩ := Garside.Perm.exists_isReduced β
  obtain ⟨Z, hZ, hwZ⟩ := exists_wordContinuousAt_prod_genT_inverse n w q₀
  have hc : ContinuousAt (fun p : ℂˣ => -(((p ^ 2)⁻¹ : ℂˣ) : ℂ)) q₀ :=
    ((Units.continuous_val.comp (continuous_pow 2).inv).continuousAt).neg
  refine ⟨fun p => youngElt (p ^ 2) P Q β (Z p), Z, ?_, fun p => ?_, fun p => rfl⟩
  · exact (((wordContinuousAt_stabSum n _ continuousAt_const).mul
      (wordContinuousAt_permT n β q₀)).mul (wordContinuousAt_stabSum n _ hc)).mul hZ
  · rw [← hw, permT, Garside.Perm.permBraid_wordPerm (braidRel_genT _) hwred]
    exact hwZ p

variable (q : ℂˣ)

/-- Let `P` and `Q` be the row and the column reading tableau of a diagram with fewer than `n`
rows, `P` regular at `q ^ 2`, and `β` carry the cells of `Q` to those of `P`.  With `p` the
element of `P` and `e = A T_β B T_β⁻¹`, in the Hecke algebra with parameter `q ^ 2` one has
`p e = e`, `p e p = c • p` and `e e = c • e` with `c ≠ 0`. -/
theorem exists_ne_zero_pathElt_mul_youngElt {P Q : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) (hrow : P.shape.colLen 0 < n) (hreg : IsRegular (q ^ 2) n P)
    {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB ℂ (((q ^ 2 : ℂˣ) : ℂ) - 1) ((q ^ 2 : ℂˣ) : ℂ) (m + 1)}
    (hY : permT (q ^ 2) β * Y = 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      pathElt q n (m + 1) P * youngElt (q ^ 2) P Q β Y = youngElt (q ^ 2) P Q β Y ∧
      pathElt q n (m + 1) P * youngElt (q ^ 2) P Q β Y * pathElt q n (m + 1) P =
        c • pathElt q n (m + 1) P ∧
      youngElt (q ^ 2) P Q β Y * youngElt (q ^ 2) P Q β Y = c • youngElt (q ^ 2) P Q β Y := by
  classical
  -- with enough letters the action is faithful, and the element of `P` is the same
  obtain ⟨n', hn', hm'⟩ : ∃ n', n ≤ n' ∧ m + 1 ≤ n' :=
    ⟨max n (m + 1), le_max_left _ _, le_max_right _ _⟩
  have hreg' : IsRegular (q ^ 2) n' P := hreg.of_colLen_lt hn' hrow
  have hpp : ∀ p : ℂˣ, pathElt p n' (m + 1) P = pathElt p n (m + 1) P :=
    fun p => stdElt_eq_of_colLen_lt hn' P hrow
  have hinj := wordRep_injective q hm'
  have hunit : ∀ p : ℂˣ, ∀ ht : Admissible (p ^ 2),
      pathElt p n' (m + 1) P = matUnit ht P P :=
    fun p ht => wordRep_injective p hm'
      (wordRep_pathElt_eq_matUnit p n' ht P (hrow.le.trans hn'))
  obtain ⟨e, Z, hec, hβZ, he⟩ := exists_wordContinuousAt_youngElt n' P Q β q
  obtain rfl : Y = Z q := (isUnit_permT (q ^ 2) β).mul_left_cancel (hY.trans (hβZ q).symm)
  have hpc := wordContinuousAt_pathElt n' q hreg'
  -- `p e = e`
  have hleft : pathElt q n' (m + 1) P * e q = e q := by
    refine hinj ((hpc.mul hec).wordRep_eq hec fun p ht => congrArg _ ?_)
    rw [hunit p ht, he]
    exact matUnit_mul_youngElt ht hP hQ hPQ β _
  -- `p e p` is a multiple of `p`, and `p` is idempotent
  obtain ⟨c, hc⟩ := exists_pathIdem_comp_comp q n' hreg' (e q)
  have hmid : pathElt q n' (m + 1) P * e q * pathElt q n' (m + 1) P =
      c • pathElt q n' (m + 1) P := by
    refine hinj ((heckeEnd_eq_iff q n' _ _ _).1 ?_)
    rw [map_mul, map_mul, map_smul, End.mul_def, End.mul_def]
    exact hc
  have hsq : pathElt q n' (m + 1) P * pathElt q n' (m + 1) P = pathElt q n' (m + 1) P := by
    refine hinj ((heckeEnd_eq_iff q n' _ _ _).1 ?_)
    rw [map_mul, End.mul_def]
    exact pathIdem_comp_self q n' hreg'
  -- the scalar is not zero
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : Induced.trGen (0 : ℂ) m (e q) = 1 := by
      rw [he]
      exact trGen_zero_youngElt hP hQ hβ (hβZ q)
    rw [h0, zero_smul, mul_assoc] at hmid
    have h2 := Induced.trGen_comm (0 : ℂ) m (pathElt q n' (m + 1) P) (e q * pathElt q n' (m + 1) P)
    rw [hmid, map_zero, mul_assoc, hsq] at h2
    have h3 := Induced.trGen_comm (0 : ℂ) m (pathElt q n' (m + 1) P) (e q)
    rw [hleft, ← h2, h1] at h3
    exact one_ne_zero h3
  refine ⟨c, hc0, ?_, ?_, ?_⟩
  · rw [← hpp q, ← he q]
    exact hleft
  · rw [← hpp q, ← he q]
    exact hmid
  · rw [← he q]
    calc e q * e q = pathElt q n' (m + 1) P * e q * (pathElt q n' (m + 1) P * e q) := by
          rw [hleft]
      _ = pathElt q n' (m + 1) P * e q * pathElt q n' (m + 1) P * e q := by rw [← mul_assoc]
      _ = c • e q := by rw [hmid, smul_mul_assoc, hleft]

end OqSL

end QuantumGroup
