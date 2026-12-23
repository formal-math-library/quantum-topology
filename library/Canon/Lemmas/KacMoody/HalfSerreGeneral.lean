/-
The Serre relation for every `a_st` in the split Grothendieck ring of Rouquier's category of
quiver Hecke algebras.
-/
import Canon.Lemmas.KacMoody.HalfKLRBlock
import Canon.Lemmas.KacMoody.HalfMarkedStrand
import Canon.Lemmas.KacMoody.HalfKLRGraded
import Canon.Lemmas.Bicategory.ContractibleComplex
import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.HalfDecategorification

/-!
# The Serre relations among the classes of the divided powers of the category `B`

Let `s ≠ t` be two colours such that `Q_st(u, v)` is `c u^m`, with `c` invertible, plus terms of
lower degree in `u`, and `Q_ts(u, v) = Q_st(v, u)`, as for a Cartan matrix with `a_st = -m`. The
objects `E_s^{(i)} E_t E_s^{(m + 1 - i)}`, the images of the idempotents `KacMoody.B.serreIdem`
of the objects `E_s^i E_t E_s^(m + 1 - i)` (`KacMoody.B.serreWord`), are the terms of a
contractible complex: the differential takes the first strand behind the one of colour `t`
across it and the strands in front, and the contracting homotopy takes the last strand in front
across it and the strands behind. Both are given in the quiver Hecke algebra of `m + 1` strands
of colour `s` and one of colour `t`, where the identities of a contracting homotopy are those of
`Canon.Lemmas.KLR.MarkedStrand`, and they are arrows of `B` by the bijection between the arrows
of `B` and the corners of the quiver Hecke algebras, which preserves the degrees. Hence

* `KacMoody.B.exists_isContraction_serre`: the complex has a contraction
  (`CategoryTheory.Bicategory.IsContraction`) by arrows of `B` that are homogeneous for the
  grading of a Cartan datum with `a_st = -m`, of the degrees that the grading shifts
  `KacMoody.B.serreShift` of the terms require;
* `KacMoody.B.K0.sum_neg_one_pow_smul_divClass_mul_of_E_mul_divClass`: in `B_i^{≤1}`,
  `∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t] [E_s^{(m + 1 - i)}] = 0`,
  the Serre relation of the positive part of the enveloping algebra among the classes that
  Rouquier's morphism assigns to the divided powers `e_s^{(i)}` and to `e_t`;
* `KacMoody.B.gradedK0.sum_neg_one_pow_smul_gradedDivClass_mul_of_E_mul_gradedDivClass`: the
  same relation in `B_{•i}^{≤1}` among the classes of the graded divided powers, the quantum
  Serre relation, with no power of the variable.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.B

open KLRAlgebra MulOpposite

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The object `E_s^i E_t E_s^(N - i)` of Rouquier's category `B`, for `i ≤ N`. For `i > N` it
is `E_s^N E_t`, so that each of these objects has `N` letters `s` and one letter `t`. -/
def serreWord (s t : I) (N i : ℕ) : obj k Q ⟶ obj k Q :=
  power k Q s (N - i) ≫ E k Q t ≫ power k Q s (min i N)

/-- The idempotent of `E_s^i E_t E_s^(N - i)` whose image is `E_s^{(i)} E_t E_s^{(N - i)}`: the
idempotents `b_i` and `b_{N - i}` on the two blocks of strands of colour `s`. -/
def serreIdem (s t : I) (N i : ℕ) : serreWord k Q s t N i ⟶ serreWord k Q s t N i :=
  divIdem k Q s (N - i) ▷ (E k Q t ≫ power k Q s (min i N)) ≫
    power k Q s (N - i) ◁ E k Q t ◁ divIdem k Q s (min i N)

/-- The endomorphism `KacMoody.B.serreIdem` is an idempotent. -/
theorem serreIdem_comp_self (s t : I) (N i : ℕ) :
    serreIdem k Q s t N i ≫ serreIdem k Q s t N i = serreIdem k Q s t N i := by
  have he : E k Q t ◁ divIdem k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N) =
      E k Q t ◁ divIdem k Q s (min i N) := by
    rw [← whiskerLeft_comp, divIdem_comp_divIdem]
  have h := hcomp₂_comp (divIdem k Q s (N - i)) (divIdem k Q s (N - i))
    (E k Q t ◁ divIdem k Q s (min i N)) (E k Q t ◁ divIdem k Q s (min i N))
  rw [divIdem_comp_divIdem, he] at h
  exact h.symm

/-- The idempotent `KacMoody.B.serreIdem` has degree zero in the grading of `B`. -/
theorem serreIdem_mem_grading (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s t : I) (N i : ℕ) :
    serreIdem k Q s t N i ∈
      (grading k Q C hQ).deg (serreWord k Q s t N i) (serreWord k Q s t N i) 0 :=
  letI := grading k Q C hQ
  Grading.mem_of_eq (add_zero 0) (Grading.comp_mem
    (Grading.whiskerRight_mem (E k Q t ≫ power k Q s (min i N))
      (divIdem_mem_grading k Q C hQ s (N - i)))
    (Grading.whiskerLeft_mem (power k Q s (N - i))
      (Grading.whiskerLeft_mem (E k Q t) (divIdem_mem_grading k Q C hQ s (min i N)))))

/-- The grading shift of the graded object `E_s^{(i)} E_t E_s^{(N - i)}`: the sum of the
shifts of the two divided powers. -/
def serreShift (C : QuantumGroup.CartanDatum I) (s : I) (N i : ℕ) : ℤ :=
  divShift C s (min i N) + divShift C s (N - i)

/-- In `B_i^{≤1}` the product `[E_s^{(i)}] [E_t] [E_s^{(N - i)}]` is the class of the image of
the idempotent `KacMoody.B.serreIdem` of `E_s^i E_t E_s^(N - i)`. -/
theorem K0.divClass_mul_of_E_mul_divClass (s t : I) {N i : ℕ} (hi : i ≤ N) :
    divClass k Q s i * K0.of k Q (E k Q t) * divClass k Q s (N - i) =
      SplitGrothendieck.classOfIdem (serreWord k Q s t N i) (serreIdem k Q s t N i)
        (serreIdem_comp_self k Q s t N i) := by
  have key : ∀ a, a = min i N →
      divClass k Q s a * K0.of k Q (E k Q t) * divClass k Q s (N - i) =
        SplitGrothendieck.classOfIdem (serreWord k Q s t N i) (serreIdem k Q s t N i)
          (serreIdem_comp_self k Q s t N i) := by
    rintro a rfl
    refine (congrArg (SplitGrothendieck.classOfIdem (power k Q s (N - i))
      (divIdem k Q s (N - i)) (divIdem_comp_divIdem k Q s (N - i)) ≫ ·)
      (SplitGrothendieck.classOfIdem_comp (E k Q t) (𝟙 _) (Category.id_comp _)
        (power k Q s (min i N)) (divIdem k Q s (min i N))
        (divIdem_comp_divIdem k Q s (min i N)))).trans ?_
    refine (SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _).trans ?_
    exact SplitGrothendieck.classOfIdem_congr _
      (by rw [id_whiskerRight, Category.id_comp]; rfl) _ _
  exact key i (min_eq_left hi).symm

section Marked

variable {k Q} {s t : I} {N : ℕ}

/-- The word of `E_s^i E_t E_s^(N - i)` is `s^i t s^(N - i)`. -/
theorem serreWord_val (s t : I) (N i : ℕ) :
    (serreWord k Q s t N i).1 = markedWord s t N (min i N) := by
  rw [markedWord, show N - min i N = N - i from by omega]
  exact List.append_assoc _ _ _

/-- The word of `E_s^i E_t E_s^(N - i)` has `N` letters `s` and one letter `t`. -/
theorem coe_serreWord (s t : I) (N i : ℕ) :
    ((serreWord k Q s t N i).1 : Multiset I) = markedLetters s t N := by
  rw [serreWord_val]
  exact coe_markedWord s t N (min_le_right i N)

/-- Every element of the opposite of `R(N s + t)` that begins with the idempotent of the word
`s^i t s^(N - i)` and ends in the idempotent of the word `s^j t s^(N - j)` is the element of
an arrow of `B` from `E_s^i E_t E_s^(N - i)` to `E_s^j E_t E_s^(N - j)`. -/
theorem exists_op_halfKLR_serreWord {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (x : (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ) (h1 : markedP Q s t N i * x = x)
    (h2 : x * markedP Q s t N j = x) :
    ∃ η : serreWord k Q s t N i ⟶ serreWord k Q s t N j,
      op (halfKLR Q (markedLetters s t N) _ _ η) = x := by
  refine exists_op_halfKLR_eq (coe_serreWord s t N i) (coe_serreWord s t N j) x ?_ ?_
  · rw [serreWord_val, min_eq_left hi]
    exact h1
  · rw [serreWord_val, min_eq_left hj]
    exact h2

/-- Two arrows of `B` from `E_s^i E_t E_s^(N - i)` to `E_s^j E_t E_s^(N - j)` with the same
element in the opposite of `R(N s + t)` are equal. -/
theorem eq_of_op_halfKLR_serreWord_eq {i j : ℕ}
    {η θ : serreWord k Q s t N i ⟶ serreWord k Q s t N j}
    (h : op (halfKLR Q (markedLetters s t N) _ _ η) =
      op (halfKLR Q (markedLetters s t N) _ _ θ)) : η = θ :=
  op_halfKLR_injective (coe_serreWord s t N i) (coe_serreWord s t N j) h

/-- An arrow of `B` from `E_s^i E_t E_s^(N - i)` to `E_s^j E_t E_s^(N - j)` whose element in
the opposite of `R(N s + t)` is homogeneous of degree `n`, for the grading of the quiver Hecke
algebra by the form of a Cartan datum, has degree `n` in the grading of `B`. -/
theorem mem_grading_of_unop_halfKLR_mem (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) {i j : ℕ}
    {η : serreWord k Q s t N i ⟶ serreWord k Q s t N j} {n : ℤ}
    (h : unop (op (halfKLR Q (markedLetters s t N) _ _ η)) ∈
      KLRAlgebra.grading C.pairing Q (markedLetters s t N) n) :
    η ∈ (grading k Q C hQ).deg (serreWord k Q s t N i) (serreWord k Q s t N j) n :=
  haveI : Fact (IsHomogeneous C.pairing Q) := ⟨isHomogeneous_of_isWeightedHomogeneous C hQ⟩
  mem_halfDegree_of_homKLR_mem_grading C.pairing C.symm (coe_serreWord s t N i)
    (coe_serreWord s t N j) h

/-- The comparison with the opposite of `R(N s + t)` sends the idempotent of
`E_s^i E_t E_s^(N - i)` whose image is `E_s^{(i)} E_t E_s^{(N - i)}` to the idempotent
`KLRAlgebra.markedIdem` of the word `s^i t s^(N - i)`. -/
theorem op_halfKLR_serreIdem (hst : s ≠ t)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) (i : ℕ) :
    op (halfKLR Q (markedLetters s t N) _ _ (serreIdem k Q s t N i)) =
      markedIdem (markedP Q s t N) (markedX Q s t N) (markedT Q s t N) (min i N) (N - i) := by
  have hMH := isMarkedHecke_markedLetters Q s t N hst hQs
  have hν := coe_markedWord s t N (min_le_right i N)
  have hmw : markedWord s t N (min i N) =
      List.replicate (min i N) s ++ t :: List.replicate (N - i) s := by
    rw [markedWord, show N - min i N = N - i from by omega]
  have hw1 : (List.replicate (min i N) s ++ [t]) ++ List.replicate (N - i) s ++ [] =
      markedWord s t N (min i N) := by
    simp [hmw]
  have hw2 : ([] ++ []) ++ List.replicate (min i N) s ++ ([t] ++ List.replicate (N - i) s) =
      markedWord s t N (min i N) := by
    simp [hmw]
  have h1 := preKLR_mul_mul (preKLR_whisk_halfStair_mul (k := k) (Q := Q) hν hw1)
    (preKLR_whisk_halfLong_mul (Q := Q) hν hw1)
  have h2 := preKLR_mul_mul (preKLR_whisk_halfStair_mul (k := k) (Q := Q) hν hw2)
    (preKLR_whisk_halfLong_mul (Q := Q) hν hw2)
  rw [← map_mul] at h1 h2
  have h3 := preKLR_mul_mul h1 h2
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    at h3
  have e : op (halfKLR Q (markedLetters s t N) _ _ (serreIdem k Q s t N i)) =
      preKLR Q (markedLetters s t N)
        (whisk k (List.replicate (min i N) s ++ [t]) []
            (halfStair k s (N - i) * halfLong k s (N - i)) *
          whisk k ([] ++ []) ([t] ++ List.replicate (N - i) s)
            (halfStair k s (min i N) * halfLong k s (min i N))) *
        op (wordIdem Q (markedLetters s t N) (markedWord s t N (min i N))) := by
    rw [← whisk_whisk, ← serreWord_val (k := k) (Q := Q)]
    exact op_halfKLR_cell _
  have hc := hMH.commute_block (blockIdem_mem 0 (min i N))
    (blockIdem_mem (min i N + 1) (N - i)) (by omega) (by omega)
  rw [e, h3, markedIdem, hc.eq]
  rfl

end Marked

/-- The contraction of the Serre complex of `B`: if `s ≠ t`, `Q_st(u, v)` is `c u^m` with `c`
invertible plus terms of lower degree in `u`, and `Q_ts(u, v) = Q_st(v, u)`, then there are
arrows `d i` from `E_s^i E_t E_s^(m + 1 - i)` to `E_s^(i + 1) E_t E_s^(m - i)` and `σ i` back
that form a contraction of the complex of the images `E_s^{(i)} E_t E_s^{(m + 1 - i)}` of the
idempotents `KacMoody.B.serreIdem`. For the grading of a Cartan datum with `a_st = -m` they are
homogeneous, of the degrees for which they are arrows of degree zero between the terms with
the grading shifts `KacMoody.B.serreShift`. -/
theorem exists_isContraction_serre {s t : I} (hst : s ≠ t) (m : ℕ)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) :
    ∃ (d : ∀ i, serreWord k Q s t (m + 1) i ⟶ serreWord k Q s t (m + 1) (i + 1))
      (σ : ∀ i, serreWord k Q s t (m + 1) (i + 1) ⟶ serreWord k Q s t (m + 1) i),
      IsContraction m (serreWord k Q s t (m + 1)) (serreIdem k Q s t (m + 1)) d σ ∧
      ∀ (C : QuantumGroup.CartanDatum I)
        (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
          ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j))),
        C.cartan s t = -(m : ℤ) →
        (∀ i, d i ∈ (grading k Q C hQ).deg _ _
          (serreShift C s (m + 1) i - serreShift C s (m + 1) (i + 1))) ∧
        ∀ i, σ i ∈ (grading k Q C hQ).deg _ _
          (serreShift C s (m + 1) (i + 1) - serreShift C s (m + 1) i) := by
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  have hMH := isMarkedHecke_markedLetters Q s t (m + 1) hst hQs
  have hsq : ∀ i : ℕ, ((-1 : ℤ) ^ i) * ((-1 : ℤ) ^ i) = 1 := fun i => by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  -- the differential
  have hd : ∀ i, ∃ η : serreWord k Q s t (m + 1) i ⟶ serreWord k Q s t (m + 1) (i + 1),
      (i ≤ m → op (halfKLR Q (markedLetters s t (m + 1)) _ _ η) =
        ((-1 : ℤ) ^ i) • (u • markedUp (markedP Q s t (m + 1)) (markedX Q s t (m + 1))
          (markedT Q s t (m + 1)) i (m - i))) ∧ (m < i → η = 0) := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨η, hη⟩ := exists_op_halfKLR_serreWord (k := k) (show i ≤ m + 1 by omega)
        (show i + 1 ≤ m + 1 by omega)
        (((-1 : ℤ) ^ i) • (u • markedUp (markedP Q s t (m + 1)) (markedX Q s t (m + 1))
          (markedT Q s t (m + 1)) i (m - i)))
        (by rw [mul_smul_comm, mul_smul_comm, hMH.idem_mul_markedUp (by omega)])
        (by rw [smul_mul_assoc, smul_mul_assoc, hMH.markedUp_mul_idem (by omega)])
      exact ⟨η, fun _ => hη, fun h => absurd hi (by omega)⟩
    · exact ⟨0, fun h => absurd h hi, fun _ => rfl⟩
  choose d hd hd0 using hd
  -- the homotopy
  have hσ : ∀ i, ∃ η : serreWord k Q s t (m + 1) (i + 1) ⟶ serreWord k Q s t (m + 1) i,
      (i ≤ m → op (halfKLR Q (markedLetters s t (m + 1)) _ _ η) =
        markedDown (markedP Q s t (m + 1)) (markedX Q s t (m + 1))
          (markedT Q s t (m + 1)) i (m - i)) ∧ (m < i → η = 0) := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨η, hη⟩ := exists_op_halfKLR_serreWord (k := k) (show i + 1 ≤ m + 1 by omega)
        (show i ≤ m + 1 by omega)
        (markedDown (markedP Q s t (m + 1)) (markedX Q s t (m + 1))
          (markedT Q s t (m + 1)) i (m - i))
        (hMH.idem_mul_markedDown (by omega) _) (hMH.markedDown_mul_idem (by omega))
      exact ⟨η, fun _ => hη, fun h => absurd hi (by omega)⟩
    · exact ⟨0, fun h => absurd h hi, fun _ => rfl⟩
  choose σ hσ hσ0 using hσ
  have hI : ∀ i, i ≤ m + 1 →
      op (halfKLR Q (markedLetters s t (m + 1)) _ _ (serreIdem k Q s t (m + 1) i)) =
        markedIdem (markedP Q s t (m + 1)) (markedX Q s t (m + 1)) (markedT Q s t (m + 1)) i
          (m + 1 - i) := fun i hi => by
    rw [op_halfKLR_serreIdem hst hQs i, min_eq_left hi]
  refine ⟨d, σ, ?_, fun C hQ hcart => ⟨fun i => ?_, fun i => ?_⟩⟩
  · refine
      { idem_comp_d := fun i hi => ?_
        d_comp_idem := fun i hi => ?_
        idem_comp_s := fun i hi => ?_
        s_comp_idem := fun i hi => ?_
        s_s_d_d := fun i hi => ?_
        d_comp_s_zero := ?_
        s_comp_d_add := fun i hi => ?_
        s_comp_d_last := ?_ }
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      rw [hI i (by omega), hd i hi, mul_smul_comm, mul_smul_comm,
        show m + 1 - i = m - i + 1 from by omega, hMH.markedIdem_mul_markedUp (by omega)]
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      rw [hI (i + 1) (by omega), hd i hi, Nat.add_sub_add_right, smul_mul_assoc,
        smul_mul_assoc, hMH.markedUp_mul_markedIdem (by omega)]
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      rw [hI (i + 1) (by omega), hσ i hi, Nat.add_sub_add_right,
        hMH.markedIdem_mul_markedDown (by omega)]
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      rw [hI i (by omega), hσ i hi, show m + 1 - i = m - i + 1 from by omega,
        hMH.markedDown_mul_markedIdem (by omega)]
    · have hdd : d i ≫ d (i + 1) = 0 := by
        refine eq_of_op_halfKLR_serreWord_eq
          (((op_halfKLR_comp _ _).trans ?_).trans (op_halfKLR_zero _ _ _ _).symm)
        have key := hMH.markedUp_mul_markedUp (j := i) (r := m - (i + 1)) (by omega)
        rw [show m - (i + 1) + 1 = m - i from by omega] at key
        rw [hd i hi.le, hd (i + 1) hi, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
          mul_smul_comm, key, smul_zero, smul_zero, smul_zero, smul_zero]
      rw [hdd, Limits.comp_zero, Limits.comp_zero]
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      have key := hMH.markedUp_mul_markedDown_zero (r := m) (by omega) hm
      rw [hI 0 (by omega), hd 0 (by omega), hσ 0 (by omega), pow_zero, one_smul, Nat.sub_zero,
        Nat.sub_zero, smul_mul_assoc, key, smul_smul, hu', one_smul]
    · refine eq_of_op_halfKLR_serreWord_eq
        ((op_halfKLR_add _ _).trans
          ((congrArg₂ (· + ·) (op_halfKLR_comp _ _) (op_halfKLR_comp _ _)).trans ?_))
      have e2 : i + (m - (i + 1)) + 1 = m := by omega
      have key := hMH.markedDown_mul_markedUp_sub (j := i) (r := m - (i + 1)) (by omega)
        (by rw [e2]; exact hm)
      rw [e2, show m - (i + 1) + 1 = m - i from by omega] at key
      rw [hI (i + 1) (by omega), hσ i hi.le, hd i hi.le, hd (i + 1) hi, hσ (i + 1) hi,
        Nat.add_sub_add_right, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← smul_sub, key,
        smul_comm u, smul_smul, hsq, one_smul, smul_smul, hu', one_smul]
    · refine eq_of_op_halfKLR_serreWord_eq ((op_halfKLR_comp _ _).trans ?_)
      have key := hMH.markedDown_mul_markedUp_last (j := m) (by omega) hm
      rw [hI (m + 1) (by omega), hσ m le_rfl, hd m le_rfl, Nat.sub_self, Nat.sub_self,
        mul_smul_comm, mul_smul_comm, key, smul_comm u, smul_smul, hsq, one_smul, smul_smul,
        hu', one_smul]
  · by_cases hi : i ≤ m
    · refine mem_grading_of_unop_halfKLR_mem C hQ ?_
      rw [hd i hi, unop_smul, unop_smul]
      have hup := hMH.markedUp_mem (isMarkedGraded_markedLetters Q s t (m + 1) C.pairing
        (C.symm t s)) (j := i) (r := m - i) (by omega)
      have hdeg : serreShift C s (m + 1) i - serreShift C s (m + 1) (i + 1) =
          -C.pairing s t + (i : ℤ) * -C.pairing s s := by
        rw [serreShift, serreShift, divShift, divShift, divShift, divShift,
          min_eq_left (show i ≤ m + 1 by omega), min_eq_left (show i + 1 ≤ m + 1 by omega),
          show m + 1 - i = (m - i) + 1 from by omega, Nat.add_sub_add_right,
          Nat.choose_succ_succ' i 1, Nat.choose_succ_succ' (m - i) 1, Nat.choose_one_right,
          Nat.choose_one_right, QuantumGroup.CartanDatum.pairing,
          QuantumGroup.CartanDatum.pairing, hcart, C.cartan_diag]
        push_cast [Nat.cast_sub hi]
        ring
      rw [hdeg]
      exact zsmul_mem (Submodule.smul_mem _ u hup) _
    · rw [hd0 i (by omega)]
      exact Submodule.zero_mem _
  · by_cases hi : i ≤ m
    · refine mem_grading_of_unop_halfKLR_mem C hQ ?_
      rw [hσ i hi]
      have hdown := hMH.markedDown_mem (isMarkedGraded_markedLetters Q s t (m + 1) C.pairing
        (C.symm t s)) (j := i) (r := m - i) (by omega)
      have hdeg : serreShift C s (m + 1) (i + 1) - serreShift C s (m + 1) i =
          -C.pairing s t + ((m - i : ℕ) : ℤ) * -C.pairing s s := by
        rw [serreShift, serreShift, divShift, divShift, divShift, divShift,
          min_eq_left (show i ≤ m + 1 by omega), min_eq_left (show i + 1 ≤ m + 1 by omega),
          show m + 1 - i = (m - i) + 1 from by omega, Nat.add_sub_add_right,
          Nat.choose_succ_succ' i 1, Nat.choose_succ_succ' (m - i) 1, Nat.choose_one_right,
          Nat.choose_one_right, QuantumGroup.CartanDatum.pairing,
          QuantumGroup.CartanDatum.pairing, hcart, C.cartan_diag]
        push_cast [Nat.cast_sub hi]
        ring
      rw [hdeg]
      exact hdown
    · rw [hσ0 i (by omega)]
      exact Submodule.zero_mem _

/-- The Serre relation in `B_i^{≤1}` for every `m`: if `s ≠ t`, `Q_st(u, v)` is `c u^m` with `c`
invertible plus terms of lower degree in `u`, and `Q_ts(u, v) = Q_st(v, u)`, then
`∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t] [E_s^{(m + 1 - i)}] = 0`. -/
theorem K0.sum_neg_one_pow_smul_divClass_mul_of_E_mul_divClass {s t : I} (hst : s ≠ t) (m : ℕ)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) :
    ∑ i ∈ Finset.range (m + 2), ((-1 : ℤ) ^ i) •
      (divClass k Q s i * K0.of k Q (E k Q t) * divClass k Q s (m + 1 - i)) = 0 := by
  obtain ⟨d, σ, hc, -⟩ := exists_isContraction_serre k Q hst m hQs hu hm
  refine Eq.trans (Finset.sum_congr rfl fun i hi => congrArg _
    (K0.divClass_mul_of_E_mul_divClass k Q s t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) ?_
  exact hc.sum_neg_one_pow_smul_classOfIdem (serreIdem_comp_self k Q s t (m + 1))

section Graded

variable (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `B_{•i}^{≤1}` the product `[E_s^{(i)}] [E_t] [E_s^{(N - i)}]` of the classes of the graded
divided powers is the class of the image of the idempotent `KacMoody.B.serreIdem` of
`E_s^i E_t E_s^(N - i)` with the grading shift `KacMoody.B.serreShift`. -/
theorem gradedK0.gradedDivClass_mul_of_E_mul_gradedDivClass (s t : I) {N i : ℕ} (hi : i ≤ N) :
    letI := grading k Q C hQ
    gradedDivClass k Q C hQ s i * gradedK0.of k Q C hQ (E k Q t) 0 *
        gradedDivClass k Q C hQ s (N - i) =
      SplitGrothendieck.classOfShiftedIdem (serreWord k Q s t N i) (serreShift C s N i)
        (serreIdem k Q s t N i) (serreIdem_comp_self k Q s t N i)
        (serreIdem_mem_grading k Q C hQ s t N i) := by
  let _ := grading k Q C hQ
  have key : ∀ a, a = min i N →
      gradedDivClass k Q C hQ s a * gradedK0.of k Q C hQ (E k Q t) 0 *
          gradedDivClass k Q C hQ s (N - i) =
        SplitGrothendieck.classOfShiftedIdem (serreWord k Q s t N i) (serreShift C s N i)
          (serreIdem k Q s t N i) (serreIdem_comp_self k Q s t N i)
          (serreIdem_mem_grading k Q C hQ s t N i) := by
    rintro a rfl
    have hx : 𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N) =
        E k Q t ◁ divIdem k Q s (min i N) := by
      rw [id_whiskerRight, Category.id_comp]
    have he1 : (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N)) ≫
        𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N) =
        𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N) := by
      rw [hx, ← whiskerLeft_comp, divIdem_comp_divIdem]
    have hd1 : 𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N) ∈
        Grading.deg (E k Q t ≫ power k Q s (min i N)) (E k Q t ≫ power k Q s (min i N)) 0 :=
      Grading.mem_of_eq (add_zero 0) (Grading.comp_mem
        (Grading.whiskerRight_mem (power k Q s (min i N)) (Grading.id_mem (E k Q t)))
        (Grading.whiskerLeft_mem (E k Q t) (divIdem_mem_grading k Q C hQ s (min i N))))
    have h1 : SplitGrothendieck.classOfShiftedIdem (E k Q t) 0 (𝟙 _) (Category.id_comp _)
          (Grading.id_mem _) ≫
        SplitGrothendieck.classOfShiftedIdem (power k Q s (min i N)) (divShift C s (min i N))
          (divIdem k Q s (min i N)) (divIdem_comp_divIdem k Q s (min i N))
          (divIdem_mem_grading k Q C hQ s (min i N)) =
        SplitGrothendieck.classOfShiftedIdem (E k Q t ≫ power k Q s (min i N))
          (0 + divShift C s (min i N))
          (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N)) he1 hd1 :=
      SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _
    have he2 : (divIdem k Q s (N - i) ▷ (E k Q t ≫ power k Q s (min i N)) ≫
          power k Q s (N - i) ◁
            (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N))) ≫
        divIdem k Q s (N - i) ▷ (E k Q t ≫ power k Q s (min i N)) ≫
          power k Q s (N - i) ◁
            (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N)) =
        divIdem k Q s (N - i) ▷ (E k Q t ≫ power k Q s (min i N)) ≫
          power k Q s (N - i) ◁
            (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N)) := by
      rw [hx]
      exact serreIdem_comp_self k Q s t N i
    have h2 : SplitGrothendieck.classOfShiftedIdem (power k Q s (N - i)) (divShift C s (N - i))
          (divIdem k Q s (N - i)) (divIdem_comp_divIdem k Q s (N - i))
          (divIdem_mem_grading k Q C hQ s (N - i)) ≫
        SplitGrothendieck.classOfShiftedIdem (E k Q t ≫ power k Q s (min i N))
          (0 + divShift C s (min i N))
          (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N)) he1 hd1 =
        SplitGrothendieck.classOfShiftedIdem
          (power k Q s (N - i) ≫ E k Q t ≫ power k Q s (min i N))
          (divShift C s (N - i) + (0 + divShift C s (min i N)))
          (divIdem k Q s (N - i) ▷ (E k Q t ≫ power k Q s (min i N)) ≫
            power k Q s (N - i) ◁
              (𝟙 (E k Q t) ▷ power k Q s (min i N) ≫ E k Q t ◁ divIdem k Q s (min i N))) he2
          (Grading.mem_of_eq (add_zero 0) (Grading.comp_mem
            (Grading.whiskerRight_mem (E k Q t ≫ power k Q s (min i N))
              (divIdem_mem_grading k Q C hQ s (N - i)))
            (Grading.whiskerLeft_mem (power k Q s (N - i)) hd1))) :=
      SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _
    refine ((congrArg (SplitGrothendieck.classOfShiftedIdem (power k Q s (N - i))
      (divShift C s (N - i)) (divIdem k Q s (N - i)) (divIdem_comp_divIdem k Q s (N - i))
      (divIdem_mem_grading k Q C hQ s (N - i)) ≫ ·) h1).trans h2).trans ?_
    exact classOfShiftedIdem_congr (serreWord k Q s t N i) (by rw [serreShift]; ring)
      (by rw [hx]; rfl) _ _ _ _
  exact key i (min_eq_left hi).symm

/-- The quantum Serre relation in `B_{•i}^{≤1}` for every `m`: for a Cartan datum with
`a_st = -m`, if `s ≠ t`, `Q_st(u, v)` is `c u^m` with `c` invertible plus terms of lower degree
in `u`, and `Q_ts(u, v) = Q_st(v, u)`, then
`∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)}] [E_t] [E_s^{(m + 1 - i)}] = 0` among the classes of the
graded divided powers, with no power of the variable. -/
theorem gradedK0.sum_neg_one_pow_smul_gradedDivClass_mul_of_E_mul_gradedDivClass {s t : I}
    (hst : s ≠ t) (m : ℕ) (hcart : C.cartan s t = -(m : ℤ))
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) :
    ∑ i ∈ Finset.range (m + 2), ((-1 : ℤ) ^ i) •
      (gradedDivClass k Q C hQ s i * gradedK0.of k Q C hQ (E k Q t) 0 *
        gradedDivClass k Q C hQ s (m + 1 - i)) = 0 := by
  let _ := grading k Q C hQ
  obtain ⟨d, σ, hc, hdeg⟩ := exists_isContraction_serre k Q hst m hQs hu hm
  refine Eq.trans (Finset.sum_congr rfl fun i hi => congrArg _
    (gradedK0.gradedDivClass_mul_of_E_mul_gradedDivClass k Q C hQ s t
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) ?_
  exact hc.sum_neg_one_pow_smul_classOfShiftedIdem (serreIdem_comp_self k Q s t (m + 1))
    (serreShift C s (m + 1)) (serreIdem_mem_grading k Q C hQ s t (m + 1))
    (hdeg C hQ hcart).1 (hdeg C hQ hcart).2

end Graded

end KacMoody.B
