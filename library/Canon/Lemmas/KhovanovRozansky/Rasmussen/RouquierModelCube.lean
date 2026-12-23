import Canon.Lemmas.KhovanovRozansky.Moves.WordCube
import Canon.Lemmas.KhovanovRozansky.Moves.CubeModelPiece
import Canon.Lemmas.KhovanovRozansky.Moves.CubeEdgeSum
import Canon.Lemmas.KhovanovRozansky.Rasmussen.TwistSign
import Canon.Lemmas.KhovanovRozansky.Rasmussen.DegreeParity
import Canon.Lemmas.KhovanovRozansky.Rasmussen.WritheSums
import Canon.Lemmas.KhovanovRozansky.Rasmussen.InnerIdealLetters
import Canon.Lemmas.KhovanovRozansky.Rasmussen.QuotientHomology

/-!
# The cube of quotients of Rasmussen's cube is the model of the Rouquier complex

For a braid word `w` the quotients `ℚ[Mark w] ⧸ innerIdeal n w ε` of the polynomial ring on the
marks by the ideals of the resolutions, with the maps `edgeMap` along the edges of the cube, are
the model `Soergel.rouquierModel ℚ m w` of the Rouquier complex of the word: the left
multiplication by the `s`-th variable is the multiplication by the mark of level `0` at the
position `s`, the right multiplication that by the mark of the last level, the differential is
the differential of the cube with Rasmussen's sign, and the bigrading is read off the degrees of
the vertices and of the polynomials.

The proof marks the levels and positions by the marks themselves (`markOf`), applies the model
of a word by its cube (`KhovanovRozansky.exists_isFree_wordCube`), in which all the marks are
then live, identifies the ideals of the cube of the word with the ideals of the resolutions, and
twists the comparison map at a vertex with `k` wide edges by the sign `(-1)^(k (k - 1) / 2)`:
the cube of the word signs the edge of a letter by the wide edges after it, Rasmussen by those
before it.

## Main definitions

* `KhovanovRozansky.Rasmussen.lastMark`: the marks of the last level.
* `KhovanovRozansky.Rasmussen.markOf`: the marking of the levels and positions by the marks.
* `KhovanovRozansky.Rasmussen.innerCube`: the cube of quotients of Rasmussen's resolutions.

## Main results

* `KhovanovRozansky.Rasmussen.exists_bijective_innerCube`: the model of the Rouquier complex of
  a word is modelled bijectively by the cube of quotients of the resolutions.
* `KhovanovRozansky.Rasmussen.exists_linearEquiv_rouquierModel`: the comparison, with Rasmussen's
  signs and degrees.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The mark at the last level at the position `s`: the bottom end of the strand. -/
def lastMark (s : Fin m) : Mark w :=
  toLex (Fin.last w.length, s)

/-- The marking of the levels and the positions of a braid word by its marks; the levels beyond
the last one are marked as the last one. -/
def markOf (a : ℕ) (s : Fin m) : Mark w :=
  toLex (⟨min a w.length, Nat.lt_succ_of_le (min_le_right a w.length)⟩, s)

/-- The marks of the level `0`. -/
theorem markOf_zero : markOf w 0 = outerMark w := by
  funext s
  rw [outerMark_apply]
  unfold markOf
  congr 2

/-- The marks of the last level. -/
theorem markOf_length : markOf w w.length = lastMark w := by
  funext s
  unfold markOf lastMark
  congr 2
  exact Fin.ext (min_self _)

/-- The marks above a letter. -/
theorem markOf_val (j : Fin w.length) (s : Fin m) : markOf w j s = above w j s := by
  unfold markOf above
  congr 2
  exact Fin.ext (min_eq_left j.isLt.le)

/-- The marks below a letter. -/
theorem markOf_val_succ (j : Fin w.length) (s : Fin m) : markOf w (j + 1) s = below w j s := by
  unfold markOf below
  congr 2
  exact Fin.ext (min_eq_left j.isLt)

/-- The marks of different levels or positions are different. -/
theorem markOf_inj (a b : ℕ) (s t : Fin m) (ha : a ≤ w.length) (hb : b ≤ w.length)
    (h : markOf w a s = markOf w b t) : a = b ∧ s = t := by
  unfold markOf at h
  have h' := congrArg ofLex h
  simp only [ofLex_toLex, Prod.mk.injEq, Fin.mk.injEq] at h'
  rw [min_eq_left ha, min_eq_left hb] at h'
  exact h'

/-- Every mark is the mark of a level and a position. -/
theorem exists_markOf (r : Mark w) : ∃ a ≤ w.length, ∃ s, markOf w a s = r := by
  refine ⟨(ofLex r).1, Nat.le_of_lt_succ (ofLex r).1.isLt, (ofLex r).2, ?_⟩
  unfold markOf
  apply ofLex.injective
  refine Prod.ext (Fin.ext ?_) rfl
  exact min_eq_left (Nat.le_of_lt_succ (ofLex r).1.isLt)

/-- The ideals of the cube of a word, for the marking by its marks, are the ideals of
Rasmussen's resolutions. -/
theorem wordCube_I_markOf (ε : Fin w.length → Bool) :
    (wordCube n w (markOf w)).I ε = innerIdeal n w ε := by
  rw [wordCube_I, innerIdeal_eq_iSup]
  refine iSup_congr fun j => ?_
  simp only [letterIdeal, markOf_val, markOf_val_succ]
  rfl

/-- The cube of quotients of Rasmussen's resolutions of a braid word: the ideals of the
resolutions, in the degrees of the cube of resolutions, with the shifts and the coefficients of
the cube of the word for the marking by its marks. -/
@[reducible]
noncomputable def innerCube : QuotientCube (Mark w) (Fin w.length → Bool) where
  I := innerIdeal n w
  deg := cubeDegree w
  shift := (wordCube n w (markOf w)).shift
  coef := (wordCube n w (markOf w)).coef
  coef_mem t u p hp := by
    rw [← wordCube_I_markOf] at hp ⊢
    exact (wordCube n w (markOf w)).coef_mem t u p hp
  coef_eq_zero t u h := by
    refine (wordCube n w (markOf w)).coef_eq_zero t u ?_
    rw [wordCube_deg, wordCube_deg]
    exact h

/-- The ideals of Rasmussen's resolutions are homogeneous. -/
theorem isHomogeneous_innerCube : (innerCube n w).IsHomogeneous := fun ε _ hp d =>
  weightedHomogeneousComponent_mem_innerIdeal n w ε hp d

/-- The model of the Rouquier complex of a braid word is modelled bijectively by the cube of
quotients of Rasmussen's resolutions. -/
theorem exists_bijective_innerCube :
    ∃ M : CubeModel (rouquierModel ℚ m w) (innerCube n w) (outerMark w) (lastMark w)
        (n * writhe w) (-writhe w), Function.Bijective M.Θ := by
  have A := exists_isFree_wordCube n w (markOf w) (markOf_inj w)
  rw [markOf_zero, markOf_length, sum_map_ite_nat, sum_map_ite_neg_one] at A
  obtain ⟨M, hM⟩ := A
  have hbij := hM.bijective (Set.eq_univ_of_forall (exists_markOf w))
  have hI : ∀ ε, (innerCube n w).I (Equiv.refl _ ε) = (wordCube n w (markOf w)).I ε :=
    fun ε => (wordCube_I_markOf n w ε).symm
  have hdeg : ∀ ε, (innerCube n w).deg (Equiv.refl _ ε) = (wordCube n w (markOf w)).deg ε :=
    fun ε => (wordCube_deg n w (markOf w) ε).symm
  exact ⟨M.reindex (Equiv.refl _) (innerCube n w) hI hdeg (fun _ => rfl) (fun _ _ => rfl),
    M.reindex_bijective _ _ hI hdeg (fun _ => rfl) (fun _ _ => rfl) hbij⟩

/-- The coefficient of the cube of the word at an inverse letter and Rasmussen's factor of the
crossing differ by the first relation of the crossing. -/
theorem letterCoef_sub_chiFactor_mem (ε : Fin w.length → Bool) (j : Fin w.length) :
    (if (w.get j).2 then (1 : MvPolynomial (Mark w) ℚ)
      else X (markOf w (j + 1) (lo m (w.get j).1)) - X (markOf w j (hi m (w.get j).1))) -
      (if (w.get j).2 then 1 else chiFactor w X j) ∈ innerIdeal n w ε := by
  cases hw : (w.get j).2
  · simp only [Bool.false_eq_true, if_false]
    have hmem := rowPair_snd_mem_innerIdeal n w ε
      (r := below w j (leftPos (w.get j).1)) (Fin.succ_ne_zero j)
    rw [rowPair_below_snd, if_pos rfl] at hmem
    have hchi : chiFactor w (X : Mark w → MvPolynomial (Mark w) ℚ) j =
        X (above w j (leftPos (w.get j).1)) - X (below w j (rightPos (w.get j).1)) := rfl
    rw [hchi, markOf_val, markOf_val_succ]
    have he : (X (below w j (lo m (w.get j).1)) - X (above w j (hi m (w.get j).1)) -
        (X (above w j (leftPos (w.get j).1)) - X (below w j (rightPos (w.get j).1))) :
          MvPolynomial (Mark w) ℚ) =
        X (below w j (leftPos (w.get j).1)) + X (below w j (rightPos (w.get j).1)) -
          X (above w j (rightPos (w.get j).1)) - X (above w j (leftPos (w.get j).1)) := by
      change (X (below w j (leftPos (w.get j).1)) - X (above w j (rightPos (w.get j).1)) -
        (X (above w j (leftPos (w.get j).1)) - X (below w j (rightPos (w.get j).1))) :
          MvPolynomial (Mark w) ℚ) = _
      ring
    rw [he]
    exact hmem
  · simp only [if_true, sub_self]
    exact zero_mem _

/-- **(S1)** The cube of quotients of Rasmussen's cube is the model of the Rouquier complex of
the word. -/
theorem exists_linearEquiv_rouquierModel :
    ∃ θ : (rouquierModel ℚ m w).carrier ≃ₗ[ℚ]
        (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε),
      (∀ s u ε, θ ((rouquierModel ℚ m w).xl s u) ε =
        (X (outerMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε) ∧
      (∀ s u ε, θ ((rouquierModel ℚ m w).xr s u) ε =
        (X (lastMark w s) : MvPolynomial (Mark w) ℚ) • θ u ε) ∧
      (∀ u ε, θ ((rouquierModel ℚ m w).d u) ε = ∑ j : Fin w.length,
        if ε j = !(w.get j).2 then
          ((-1 : MvPolynomial (Mark w) ℚ) ^
              (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) •
            edgeMap n w ε j (θ u (Function.update ε j (w.get j).2))
        else 0) ∧
      ∀ a b u, u ∈ (rouquierModel ℚ m w).piece a b ↔ ∀ ε,
        (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
        ∃ q, MatrixFactorization.HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
            fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
          θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q := by
  obtain ⟨M, hM⟩ := exists_bijective_innerCube n w
  -- the twist of the signs
  set tw : (Fin w.length → Bool) → ℤ := fun ε =>
    (-1) ^ (Finset.univ.filter fun l : Fin w.length => ε l = true).card.choose 2 with htw
  have htw2 : ∀ ε, tw ε * tw ε = 1 := fun ε => by
    rw [htw, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have htw1 : ∀ ε, tw ε = 1 ∨ tw ε = -1 := fun ε => neg_one_pow_eq_or ℤ _
  let f : (rouquierModel ℚ m w).carrier →ₗ[ℚ]
      (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
    LinearMap.pi fun ε => tw ε • (LinearMap.proj ε ∘ₗ M.Θ)
  have hf : ∀ u ε, f u ε = tw ε • M.Θ u ε := fun u ε => rfl
  have hcancel : ∀ ε (x : MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε),
      tw ε • tw ε • x = x := fun ε x => by rw [smul_smul, htw2, one_smul]
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      refine hM.1 (funext fun ε => ?_)
      have h := congrFun huv ε
      rw [hf, hf] at h
      have h' : tw ε • tw ε • M.Θ u ε = tw ε • tw ε • M.Θ v ε := by rw [h]
      rwa [hcancel, hcancel] at h'
    · intro y
      obtain ⟨u, hu⟩ := hM.2 fun ε => tw ε • y ε
      refine ⟨u, funext fun ε => ?_⟩
      rw [hf, hu]
      exact hcancel ε (y ε)
  refine ⟨LinearEquiv.ofBijective f hbij, ?_, ?_, ?_, ?_⟩
  · intro s u ε
    change tw ε • M.Θ ((rouquierModel ℚ m w).xl s u) ε = _ • (tw ε • M.Θ u ε)
    rw [M.Θ_xl, smul_comm]
  · intro s u ε
    change tw ε • M.Θ ((rouquierModel ℚ m w).xr s u) ε = _ • (tw ε • M.Θ u ε)
    rw [M.Θ_xr, smul_comm]
  · intro u ε
    -- the coefficients of the cube of the word
    let c : Fin w.length → (Fin w.length → Bool) → MvPolynomial (Mark w) ℚ := fun j ε' =>
      (((∑ l : Fin w.length, if j < l then
          (if ε' l then (if (w.get l).2 then (-1 : ℤ) else 1) else 0)
        else 0).negOnePow : ℤˣ) : ℤ) •
        (if (w.get j).2 then (1 : MvPolynomial (Mark w) ℚ)
          else X (markOf w (j + 1) (lo m (w.get j).1)) - X (markOf w j (hi m (w.get j).1)))
    have hcoef : ∀ ε' ε'', (innerCube n w).coef ε' ε'' = ∑ j,
        if ε' j = (fun j => (w.get j).2) j ∧
            ε'' = Function.update ε' j (!(fun j => (w.get j).2) j) then c j ε' else 0 :=
      wordCube_coef n w (markOf w)
    change tw ε • M.Θ ((rouquierModel ℚ m w).d u) ε = _
    rw [M.Θ_d, QuotientCube.sum_D_eq_of_coef (innerCube n w) (fun j => (w.get j).2) c hcoef
      (M.Θ u) ε, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : ε j = !(w.get j).2
    · rw [if_pos hj, if_pos hj]
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (M.Θ u (Function.update ε j (w.get j).2))
      have hθ : (LinearEquiv.ofBijective f hbij) u (Function.update ε j (w.get j).2) =
          tw (Function.update ε j (w.get j).2) • M.Θ u (Function.update ε j (w.get j).2) := rfl
      have hb : ε j ≠ (w.get j).2 := by
        rw [hj]
        cases (w.get j).2 <;> simp
      have hS := neg_one_pow_choose_two_mul ε j (w.get j).2 hb
      have hpar := negOnePow_sum_ite_lt (fun l => (w.get l).2)
        (Function.update ε j (w.get j).2) j
      have haft : (Finset.univ.filter fun l : Fin w.length =>
          j < l ∧ Function.update ε j (w.get j).2 l = true) =
          Finset.univ.filter fun l : Fin w.length => j < l ∧ ε l = true :=
        Finset.filter_congr fun l _ => and_congr_right fun h => by
          rw [Function.update_of_ne h.ne']
      rw [haft] at hpar
      have hsign : tw ε * (-1) ^ (Finset.univ.filter fun l : Fin w.length =>
          j < l ∧ ε l = true).card =
          (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
            tw (Function.update ε j (w.get j).2) := by
        rw [← hS]
        have h2 := htw2 (Function.update ε j (w.get j).2)
        linear_combination (-(tw ε * (-1) ^ (Finset.univ.filter fun l : Fin w.length =>
          j < l ∧ ε l = true).card)) * h2
      have hsign' := congrArg (Int.cast : ℤ → MvPolynomial (Mark w) ℚ) hsign
      push_cast at hsign'
      rw [hθ, ← hq, QuotientCube.D_mk, QuotientCube.coef_update_of_coef (innerCube n w)
        (fun j => (w.get j).2) c hcoef ε j hj, map_zsmul, edgeMap_mk]
      change tw ε • Ideal.Quotient.mk (innerIdeal n w ε)
        (c j (Function.update ε j (w.get j).2) * q) = _
      rw [← map_zsmul, ← map_zsmul]
      have e2 : ∀ (r x : MvPolynomial (Mark w) ℚ),
          r • Ideal.Quotient.mk (innerIdeal n w ε) x =
            Ideal.Quotient.mk (innerIdeal n w ε) (r * x) :=
        fun r x => rfl
      rw [e2, Ideal.Quotient.eq]
      have key : tw ε • (c j (Function.update ε j (w.get j).2) * q) -
          (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
            (tw (Function.update ε j (w.get j).2) •
              ((if (w.get j).2 then 1 else chiFactor w X j) * q)) =
          ((-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
            (tw (Function.update ε j (w.get j).2) : MvPolynomial (Mark w) ℚ)) *
            (((if (w.get j).2 then (1 : MvPolynomial (Mark w) ℚ)
              else X (markOf w (j + 1) (lo m (w.get j).1)) - X (markOf w j (hi m (w.get j).1))) -
              (if (w.get j).2 then 1 else chiFactor w X j)) * q) := by
        change tw ε • ((((_ : ℤˣ) : ℤ) • _) * q) - _ = _
        rw [hpar]
        simp only [zsmul_eq_mul]
        push_cast
        linear_combination ((if (w.get j).2 then (1 : MvPolynomial (Mark w) ℚ)
              else X (markOf w (j + 1) (lo m (w.get j).1)) - X (markOf w j (hi m (w.get j).1)))
            * q) * hsign'
      rw [key]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (letterCoef_sub_chiFactor_mem n w ε j))
    · rw [if_neg hj, if_neg hj, smul_zero]
  · intro a b u
    rw [M.mem_piece_iff hM.1 (isHomogeneous_innerCube n w) a b u]
    refine forall_congr' fun ε => ?_
    have hdegshift : a + n * writhe w - (innerCube n w).shift ε = a + writhe w +
        2 * ((Finset.univ.filter
          fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) := by
      have h := sum_map_ite_nat_sub_shift w n ε
      rw [sum_map_ite_nat] at h
      change a + n * writhe w - (wordCube n w (markOf w)).shift ε = _
      rw [wordCube_shift]
      linarith
    rw [hdegshift]
    change ((cubeDegree w ε ≠ b + -writhe w → M.Θ u ε = 0) ∧ ∃ q, HasDegree q _ ∧
        M.Θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q) ↔
      ((cubeDegree w ε + writhe w ≠ b → tw ε • M.Θ u ε = 0) ∧ ∃ q, HasDegree q _ ∧
        tw ε • M.Θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)
    have hne : cubeDegree w ε ≠ b + -writhe w ↔ cubeDegree w ε + writhe w ≠ b := by
      constructor <;> intro h h' <;> apply h <;> linarith
    rcases htw1 ε with h1 | h1
    · rw [h1, hne]
      simp only [one_smul]
    · rw [h1, hne]
      simp only [neg_smul, one_smul, neg_eq_zero]
      refine and_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨-q, hq.neg, by rw [h, map_neg]⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨-q, hq.neg, by rw [map_neg, ← h, neg_neg]⟩

end Rasmussen

end KhovanovRozansky
