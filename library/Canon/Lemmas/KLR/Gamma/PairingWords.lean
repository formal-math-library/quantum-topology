import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.KLR.GraphBasisGraded
import Canon.Lemmas.KLR.SymmetricBasis
import Canon.Lemmas.KLR.Gamma.PairingCount
import Canon.Lemmas.KLR.K0.Pairing
import Canon.Lemmas.KLR.K0.DivClass
import Canon.Lemmas.QuantumGroup.LusztigShuffle

/-!
# The graded dimension pairing on the classes of two words

For a symmetric form with `i · i = 2`, a symmetric matrix `Q` with nonzero entries off the
diagonal, as for a graph, and a field `k`, the pairing `( , )` on the Grothendieck ring of the
algebras `R(ν)` takes on the classes `[P_i]`, `[P_j]` of two words `i`, `j` of length `m`
the value

`(1 - q²)^(-m) ∑_σ q ^ (-∑_{a < b, σ b < σ a} i_a · i_b)`,

the sum over the permutations `σ` of the positions with `j ∘ σ = i`
(`KLRAlgebra.K0.IsGdimPairing.apply_divClass_simpleWord`): the same formula as for Lusztig's
form on the monomials `θ_i`, `θ_j` (`QuantumGroup.LusztigAlgebraB.form_mk_word_ofFn`). The value
is the graded dimension of `1_i R(ν) 1_j`, read off the basis `τ_v x^e 1_j` of `R(ν)`
(Khovanov–Lauda I, Theorem 2.5), whose element `τ_v x^e 1_j` has degree
`2 |e| - ∑ j_a · j_b`, the sum over the inversions of `v`; the count of the basis elements of a
given degree is `LaurentSeries.coeff_pow_mul_sum_eq_natCard`.
-/

universe u v

open scoped DirectSum

open KTheory.GradedK0 IdemModule

namespace KLRAlgebra

namespace K0

section Words

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- The class `[P_i]` of a word `i = i₁ ⋯ i_m` is the class of `R(ν) 1_s` for a sequence `s` with
the entries of `i`. -/
theorem exists_seq_divClass_simpleWord {m : ℕ} (i : Fin m → I) :
    ∃ (ν : Multiset I) (s : Seq ν) (h : Multiset.card ν = m), (∀ a, s a = i (Fin.cast h a)) ∧
      K0.divClass c Q (simpleWord (List.ofFn i)) = DirectSum.of (K₀ c Q) ν
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q ν s) 0)) := by
  induction m with
  | zero =>
    obtain ⟨s⟩ := Seq.nonempty (0 : Multiset I)
    refine ⟨0, s, Multiset.card_zero, fun a => (Fin.cast Multiset.card_zero a).elim0, ?_⟩
    rw [List.ofFn_zero]
    refine (divClass_nil c Q).trans ((one_eq c Q).trans (congrArg _ ?_))
    exact ofMatrix_congr rfl (by
      rw [idem_eq_one_of_forall_eq Q (fun x hx => absurd hx (Multiset.notMem_zero x)) s])
      _ _ _ _
  | succ m ih =>
    obtain ⟨ν', s', h', hv', hc'⟩ := ih fun a => i a.succ
    obtain ⟨s₁, hs₁, hc₁⟩ := exists_divClass_single_eq c Q (i 0)
    have hcard : Multiset.card (divContent [(i 0, 1)] + ν') = m + 1 := by
      rw [Multiset.card_add, card_divContent_single, h', add_comm]
    refine ⟨divContent [(i 0, 1)] + ν', s₁.append s', hcard, fun a => ?_, ?_⟩
    · by_cases ha : a.1 < Multiset.card (divContent [(i 0, 1)])
      · have h1 : a = posLeft (divContent [(i 0, 1)]) ν' ⟨a.1, ha⟩ := Fin.ext rfl
        rw [h1, Seq.append_posLeft, hs₁]
        refine congrArg i (Fin.ext ?_)
        have h2 := card_divContent_single (i 0)
        change (0 : ℕ) = a.1
        omega
      · have h2 := card_divContent_single (i 0)
        have h3 : a.1 < m + 1 := by
          have := a.2
          omega
        have h1 : a = posRight (divContent [(i 0, 1)]) ν'
            ⟨a.1 - Multiset.card (divContent [(i 0, 1)]), by omega⟩ :=
          Fin.ext (by
            change a.1 = Multiset.card (divContent [(i 0, 1)]) +
              (a.1 - Multiset.card (divContent [(i 0, 1)]))
            omega)
        rw [h1, Seq.append_posRight, hv']
        refine congrArg i (Fin.ext ?_)
        change a.1 - Multiset.card (divContent [(i 0, 1)]) + 1 =
          Multiset.card (divContent [(i 0, 1)]) +
            (a.1 - Multiset.card (divContent [(i 0, 1)]))
        omega
    · rw [List.ofFn_succ]
      change K0.divClass c Q ((i 0, 1) :: simpleWord (List.ofFn fun a => i a.succ)) = _
      rw [divClass_cons, hc', hc₁, idem_mul_idem]
      exact congrArg _ (ofMatrix_congr (funext fun _ => add_zero 0) rfl _ _ _ _)

end Words

end K0

section Exponent

variable {I : Type u}

/-- For a symmetric form, the exponent of a permutation `v` of the positions of a word `t` is the
exponent of `v⁻¹` on the word `t ∘ v⁻¹`. -/
theorem invPairing_eq_sum_inv (c : I → I → ℤ) (hc : ∀ x y, c x y = c y x) {n : ℕ}
    (t : Fin n → I) (v : Equiv.Perm (Fin n)) :
    invPairing c t v = ∑ a, ∑ b,
      if a < b ∧ v⁻¹ b < v⁻¹ a then c (t (v⁻¹ a)) (t (v⁻¹ b)) else 0 := by
  symm
  calc (∑ a, ∑ b, if a < b ∧ v⁻¹ b < v⁻¹ a then c (t (v⁻¹ a)) (t (v⁻¹ b)) else 0)
      = ∑ a, ∑ b, if v a < v b ∧ v⁻¹ (v b) < v⁻¹ (v a) then
          c (t (v⁻¹ (v a))) (t (v⁻¹ (v b))) else 0 := by
        rw [← Equiv.sum_comp v]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp v]
    _ = ∑ b, ∑ a, if v a < v b ∧ v⁻¹ (v b) < v⁻¹ (v a) then
          c (t (v⁻¹ (v a))) (t (v⁻¹ (v b))) else 0 := Finset.sum_comm
    _ = invPairing c t v := by
        unfold invPairing
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hc (t b) (t a)]
        exact if_congr and_comm rfl rfl

end Exponent

section Component

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- The image of the component of degree `N` of `R(ν)` under `a ↦ 1_s a 1_t` is the component
`1_s R(ν)_N 1_t`. -/
theorem map_grading_eq_idemGraded (s t : Seq ν) (N : ℤ) :
    (grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q s)).comp (LinearMap.mulRight k (idem Q t))) =
      idemGraded Q c s t N := by
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc (idem Q s * a), idem_mul_idem,
        mul_assoc]
    · have h := mul_mem_grading c Q ν (idem_mem_grading c Q ν s)
        (mul_mem_grading c Q ν ha (idem_mem_grading c Q ν t))
      rwa [zero_add, add_zero] at h
  · rintro ⟨h1, h2⟩
    refine ⟨u, h2, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    exact h1

end Component

namespace K0

section Symmetric

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hcsymm : Fact (∀ i j, c i j = c j i)] [hcdiag : Fact (∀ i, c i i = 2)]
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  (C : QuantumGroup.CartanDatum I) (hC : ∀ x y, C.pairing x y = c x y)
include hQ

omit hcsymm in
open Classical in
/-- The coefficient of `q ^ N` of `([P_s], [P_t])`, for two sequences `s`, `t` of the same
content: the number of elements `τ_v x^e 1_t` of degree `N` of the basis of `R(ν)` that lie in
`1_s R(ν) 1_t`. -/
theorem IsGdimPairing.coeff_apply_idem_of_symm
    {B : (⨁ ν, K₀ c Q ν) →+
      (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) {ν : Multiset I} (s t : Seq ν)
    (N : ℤ) :
    (B (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) 0)))
        (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q t)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q t))
            (IsHomog.single (idem_mem_grading c Q ν t) 0)))).coeff N =
      (Nat.card {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        t.comp q.1⁻¹ = s ∧ basisDegree c t q.1 q.2 = N} : ℤ) := by
  rw [IsGdimPairing.coeff_apply_idem c Q hB s t N,
    map_grading_eq_idemGraded, finrank_idemGraded Q c wordPerm_permWord length_permWord
      (basisOfSymm c (fun i => by rw [hcdiag.out i]; exact two_pos) hQ wordPerm_permWord
        length_permWord) (fun p => basisOfSymm_apply ..) s t N]

include hC in
open Classical in
/-- The pairing of the classes of two sequences `s`, `t` of the same content `ν`, in closed
form: `(1 - q²)^(-|ν|)` times the sum of `q ^ (-∑ s_a · s_b)`, over the inversions `a < b` of
`σ`, over the permutations `σ` of the positions with `t ∘ σ = s`. -/
theorem IsGdimPairing.apply_idem_of_symm
    {B : (⨁ ν, K₀ c Q ν) →+
      (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (qL : (LaurentSeries ℤ)ˣ)
    (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1) (d : LaurentSeries ℤ)
    (hd : (1 - HahnSeries.single 2 1) * d = 1) {ν : Multiset I} (s t : Seq ν) :
    B (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) 0)))
        (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q t)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q t))
            (IsHomog.single (idem_mem_grading c Q ν t) 0))) =
      d ^ Multiset.card ν * ∑ σ : Equiv.Perm (Fin (Multiset.card ν)),
        if ∀ a, t (σ a) = s a then
          ((qL ^ (-QuantumGroup.LusztigFree.invPairing C s σ) :
            (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0 := by
  have hdiag : ∀ x : I, c x x = 2 := hcdiag.out
  have hsymm : ∀ x y : I, c x y = c y x := hcsymm.out
  have hpair : ∀ x y : I, C.pairing x y = c x y := hC
  refine HahnSeries.ext (funext fun N => ?_)
  rw [IsGdimPairing.coeff_apply_idem_of_symm c Q hQ hB s t N]
  refine ((LaurentSeries.coeff_pow_mul_sum_eq_natCard d hd qL hq
    (fun v : Equiv.Perm (Fin (Multiset.card ν)) => t.comp v⁻¹ = s)
    (fun v => invPairing c t v) (fun b => c (t b) (t b))
    (fun b => hdiag _) N).symm.trans ?_)
  refine congrArg (fun x : LaurentSeries ℤ => (d ^ Multiset.card ν * x).coeff N) ?_
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun v => ?_
  have hiff : t.comp v⁻¹ = s ↔ ∀ a, t (v⁻¹ a) = s a :=
    ⟨fun h a => congrArg (fun z : Seq ν => z a) h, fun h => Seq.ext h⟩
  by_cases h : t.comp v⁻¹ = s
  · have hexp : invPairing c t v =
        QuantumGroup.LusztigFree.invPairing C s v⁻¹ := by
      rw [invPairing_eq_sum_inv c hsymm, QuantumGroup.LusztigFree.invPairing]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hpair, ← hiff.1 h a, ← hiff.1 h b]
    rw [if_pos h, Equiv.inv_apply, if_pos (hiff.1 h), hexp]
  · rw [if_neg h, Equiv.inv_apply, if_neg (mt hiff.2 h)]

include hC in
open Classical in
/-- The closed form of `([P_s], [P_t])` for sequences `s`, `t` with the entries of two words
`i`, `j` of length `m`. -/
theorem IsGdimPairing.apply_idem_of_symm_of_eq
    {B : (⨁ ν, K₀ c Q ν) →+
      (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (qL : (LaurentSeries ℤ)ˣ)
    (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1) (d : LaurentSeries ℤ)
    (hd : (1 - HahnSeries.single 2 1) * d = 1) {ν : Multiset I} (s t : Seq ν) {m : ℕ}
    (h : Multiset.card ν = m) (i j : Fin m → I) (hi : ∀ a, s a = i (Fin.cast h a))
    (hj : ∀ a, t a = j (Fin.cast h a)) :
    B (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) 0)))
        (DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q t)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q t))
            (IsHomog.single (idem_mem_grading c Q ν t) 0))) =
      d ^ m * ∑ σ : Equiv.Perm (Fin m), if ∀ a, j (σ a) = i a then
        ((qL ^ (-QuantumGroup.LusztigFree.invPairing C i σ) :
          (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0 := by
  subst h
  have hi' : (s : Fin (Multiset.card ν) → I) = i := funext hi
  have hj' : (t : Fin (Multiset.card ν) → I) = j := funext hj
  subst hi' hj'
  exact IsGdimPairing.apply_idem_of_symm c Q hQ C hC hB qL hq d hd s t

include hC in
open Classical in
/-- **The pairing on the classes of two words** (Khovanov–Lauda I, the graded dimension of
`1_i R(ν) 1_j` read off the basis of Theorem 2.5): for two words `i`, `j` of length `m`,

`([P_i], [P_j]) = (1 - q²)^(-m) ∑_σ q ^ (-∑_{a < b, σ b < σ a} i_a · i_b)`,

the sum over the permutations `σ` of the positions with `j ∘ σ = i`. Here `qL` is the
variable `q` as a unit of `ℤ((q))` and `d` is the inverse of `1 - q²`. -/
theorem IsGdimPairing.apply_divClass_simpleWord_of_symm
    {B : (⨁ ν, K₀ c Q ν) →+
      (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B)
    (qL : (LaurentSeries ℤ)ˣ) (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1)
    (d : LaurentSeries ℤ) (hd : (1 - HahnSeries.single 2 1) * d = 1) {m : ℕ}
    (i j : Fin m → I) :
    B (K0.divClass c Q (simpleWord (List.ofFn i)))
        (K0.divClass c Q (simpleWord (List.ofFn j))) =
      d ^ m * ∑ σ : Equiv.Perm (Fin m), if ∀ a, j (σ a) = i a then
        ((qL ^ (-QuantumGroup.LusztigFree.invPairing C i σ) :
          (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0 := by
  obtain ⟨ν, s, h, hs, hcs⟩ :=
    exists_seq_divClass_simpleWord c Q i
  obtain ⟨ν', t, h', ht, hct⟩ :=
    exists_seq_divClass_simpleWord c Q j
  rw [hcs, hct]
  by_cases hν : ν = ν'
  · subst hν
    exact IsGdimPairing.apply_idem_of_symm_of_eq c Q hQ C hC hB qL hq d hd s t h i j hs ht
  · rw [hB.2.1 ν ν' _ _ hν]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hν ?_)
    have e1 : s.1 = i ∘ finCongr h := funext hs
    have e2 : t.1 = j ∘ finCongr h' := funext ht
    have e3 : i = j ∘ σ := funext fun a => (hσ a).symm
    calc ν = (Finset.univ : Finset (Fin (Multiset.card ν))).val.map s.1 := s.2.symm
      _ = (Finset.univ : Finset (Fin m)).val.map i := by
        rw [e1, ← Multiset.map_map, Multiset.map_univ_val_equiv]
      _ = (Finset.univ : Finset (Fin m)).val.map j := by
        rw [e3, ← Multiset.map_map, Multiset.map_univ_val_equiv]
      _ = (Finset.univ : Finset (Fin (Multiset.card ν'))).val.map t.1 := by
        rw [e2, ← Multiset.map_map, Multiset.map_univ_val_equiv]
      _ = ν' := t.2

end Symmetric

section Graph

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

open Classical in
/-- **The pairing on the classes of two words** (Khovanov–Lauda I, the graded dimension of
`1_i R(ν) 1_j` read off the basis of Theorem 2.5): for two words `i`, `j` of length `m`,

`([P_i], [P_j]) = (1 - q²)^(-m) ∑_σ q ^ (-∑_{a < b, σ b < σ a} i_a · i_b)`,

the sum over the permutations `σ` of the positions with `j ∘ σ = i`. Here `qL` is the
variable `q` as a unit of `ℤ((q))` and `d` is the inverse of `1 - q²`. -/
theorem IsGdimPairing.apply_divClass_simpleWord
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B)
    (qL : (LaurentSeries ℤ)ˣ) (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1)
    (d : LaurentSeries ℤ) (hd : (1 - HahnSeries.single 2 1) * d = 1) {m : ℕ}
    (i j : Fin m → I) :
    B (K0.divClass (graphForm G) (graphDatum (k := k) G) (simpleWord (List.ofFn i)))
        (K0.divClass (graphForm G) (graphDatum (k := k) G) (simpleWord (List.ofFn j))) =
      d ^ m * ∑ σ : Equiv.Perm (Fin m), if ∀ a, j (σ a) = i a then
        ((qL ^ (-QuantumGroup.LusztigFree.invPairing (graphCartanDatum G) i σ) :
          (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0 :=
  IsGdimPairing.apply_divClass_simpleWord_of_symm _ _ (graphDatum_ne_zero_and_symm G)
    (graphCartanDatum G)
    (fun x y => by simp [QuantumGroup.CartanDatum.pairing, graphCartanDatum])
    hB qL hq d hd i j

end Graph

end K0

end KLRAlgebra
