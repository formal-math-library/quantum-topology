/-
The quantum Serre relations among the classes of the divided-power 1-morphisms of the
2-categories with weights.
-/
import Canon.Lemmas.KacMoody.HalfLiftClasses
import Canon.Lemmas.KacMoody.HalfSerreGeneral
import Canon.Lemmas.KacMoody.StandardDatum

/-!
# The quantum Serre relations in the 2-categories with weights

Let `s ≠ t` be two colours with `a_st = -m` such that `Q_st(u, v)` is `c u^m`, with `c`
invertible, plus terms of lower degree in `u`, and let `Q_ts(u, v) = Q_st(v, u)` and
`Q i i = 0`. In Rouquier's category `B` the objects `E_s^{(i)} E_t E_s^{(m + 1 - i)}` are the
terms of a contractible complex with homogeneous differential and homotopy
(`KacMoody.B.exists_isContraction_serre`). Drawn on upward strands over a weight `λ`
(`KacMoody.B.up`), the complex is contractible in every 2-category presented with the
generators `KacMoody.Gen` whose relations contain the common relations and are homogeneous,
and its terms are the divided-power 1-morphisms `E_s^{(i)} E_t E_s^{(m + 1 - i)} 1_λ`
(`KacMoody.B.classOfShiftedIdem_upHom_power_E_power`).

* `KacMoody.sum_neg_one_pow_smul_seqClass_up`, `KacMoody.sum_neg_one_pow_smul_seqClass_up'`:
  the alternating sum of the classes of the `E_s^{(i)} E_t E_s^{(m + 1 - i)} 1_λ` vanishes.
* `KacMoody.U.sum_neg_one_pow_smul_divClass_E`: the quantum Serre relation among the classes
  of the divided-power 1-morphisms of the `E_i` in the 2-category of Khovanov and Lauda.
* `KacMoody.A.sum_neg_one_pow_smul_gradedDivClass_E`: the same in Rouquier's 2-category `A`.
* `KacMoody.standardDatum_support`: the monomials of the entries of the matrix of Khovanov and
  Lauda are as the hypothesis asks; the symmetry and the unit coefficient are
  `KacMoody.standardDatum_swap` and `KacMoody.isUnit_coeff_standardDatum` of
  `Canon.Lemmas.KacMoody.Spanning.Datum`.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section StandardDatum

variable (k) (C : QuantumGroup.CartanDatum I)

/-- Every monomial of the entry `Q_st` of the matrix of Khovanov and Lauda other than
`u ^ (-a_st)` has a smaller degree in `u`, for `s ≠ t`. -/
theorem standardDatum_support {s t : I} (hst : s ≠ t) (mon : Fin 2 →₀ ℕ)
    (hmon : mon ∈ (standardDatum k C s t).support) :
    mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat := by
  rw [MvPolynomial.mem_support_iff] at hmon
  by_cases h0 : C.cartan s t = 0
  · left
    by_contra hne
    apply hmon
    have hne' : ¬ (0 : Fin 2 →₀ ℕ) = mon := fun e => hne (by rw [← e, h0]; simp)
    simp [standardDatum, hst, h0, MvPolynomial.coeff_one, hne']
  · have hle := C.cartan_nonpos s t hst
    by_cases h1 : Finsupp.single 0 (-C.cartan s t).toNat = mon
    · exact Or.inl h1.symm
    · right
      by_cases h2 : Finsupp.single 1 (-C.cartan t s).toNat = mon
      · rw [← h2]
        simp only [Finsupp.single_apply, Fin.isValue, one_ne_zero, if_false]
        omega
      · exact absurd (by simp [standardDatum, hst, h0, MvPolynomial.coeff_X_pow, h1, h2]) hmon

end StandardDatum

section Up

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {h : I → X →+ ℤ} (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

/-- The class of a divided-power 1-morphism only depends on the sequence. -/
theorem seqClass_congr {w w' : List (ℤˣ × I × ℕ)} (hww' : w = w') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    seqClass hQ0 hR C exDeg hα hRh w lam mu hw = seqClass hQ0 hR C exDeg hα hRh w' lam mu hw' := by
  subst hww'
  rfl

include hQs hQ in
/-- The quantum Serre relation among the classes of the divided powers of the `E_s` in a
2-category with weights whose relations contain the common ones and are homogeneous: if the
diagonal of `Q` is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t`, `a_st = -m` and `Q_st(u, v)` is
`c u^m`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{i = 0}^{m + 1} (-1)^i [E_s^{(i)} E_t E_s^{(m + 1 - i)} 1_λ] = 0` in the split Grothendieck
category of the shifted 1-morphisms, at every weight `λ`. -/
theorem sum_neg_one_pow_smul_seqClass_up {s t : I} (hst : s ≠ t) (m : ℕ)
    (hcart : C.cartan s t = -(m : ℤ)) (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) (lam mu : X)
    (hw : ∀ i : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, (i : ℕ)), (1, t, 1), (1, s, m + 1 - i)] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • seqClass hQ0 hR C exDeg hα hRh
      [(1, s, (i : ℕ)), (1, t, 1), (1, s, m + 1 - i)] lam mu (hw i) = 0 := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  obtain ⟨d, σ, hc, hdeg⟩ := B.exists_isContraction_serre (k := k) (Q := Q) hst m (hQs s t) hu hm
  obtain ⟨hd, hσ⟩ := hdeg C hQ hcart
  have hf : ∀ i, wordAct (act α) (upWord (B.serreWord k Q s t (m + 1) i).1) lam = mu := by
    intro i
    have h0 := hw 0
    rw [show B.serreWord k Q s t (m + 1) i = B.power k Q s (m + 1 - i) ≫ B.E k Q t ≫
      B.power k Q s (min i (m + 1)) from rfl, B.upWord_power_E_power, wordAct_plainWord, ← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e : ((min i (m + 1) : ℕ) : ℤ) + ((m + 1 - i : ℕ) : ℤ) =
        (((0 : Fin (m + 2)) : ℕ) : ℤ) + ((m + 1 - ((0 : Fin (m + 2)) : ℕ) : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1
      simp only [Fin.val_zero]
      omega
    linear_combination (norm := module) e • α s
  have hc' := hc.map
    (fun i j => (B.up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu (hf i)
      (hf j)).toAddMonoidHom)
    (fun i j l η θ => B.up_comp hQ0 hQs hR η θ lam mu (hf i) (hf j) (hf l))
  have key := hc'.sum_neg_one_pow_smul_classOfShiftedIdem
    (fun i => B.up_comp_self hQ0 hQs hR (B.serreIdem_comp_self k Q s t (m + 1) i) lam mu (hf i))
    (B.serreShift C s (m + 1))
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu (hf i) (hf i)
      (B.serreIdem_mem_grading k Q C hQ s t (m + 1) i))
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu (hf i) (hf (i + 1)) (hd i))
    (fun i => B.up_mem_deg hQ0 hQs hR C hQ h exDeg hRh lam mu (hf (i + 1)) (hf i) (hσ i))
  rw [Finset.sum_range] at key
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hi : min (i : ℕ) (m + 1) = i := min_eq_left (by omega)
  have hw' : lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, min (i : ℕ) (m + 1)), (1, t, 1), (1, s, m + 1 - i)] = mu := by
    rw [hi]
    exact hw i
  exact (seqClass_congr hQ0 hR C exDeg hα hRh (by rw [hi]) lam mu (hw i) hw').trans
    (B.classOfShiftedIdem_upHom_power_E_power hQ0 hQs hR C exDeg hα hRh hQ s t
      (min (i : ℕ) (m + 1)) (m + 1 - i) lam mu (hf i) hw' _ _).symm

include hQs hQ in
/-- The quantum Serre relation among the classes of the divided powers of the `E_s`, with the
terms indexed by the exponent of the divided power on the right:
`∑_{l = 0}^{m + 1} (-1)^l [E_s^{(m + 1 - l)} E_t E_s^{(l)} 1_λ] = 0`. -/
theorem sum_neg_one_pow_smul_seqClass_up' {s t : I} (hst : s ≠ t) (m : ℕ)
    (hcart : C.cartan s t = -(m : ℤ)) (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) (lam mu : X)
    (hw : ∀ l : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] = mu) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∑ l : Fin (m + 2), (-1 : ℤ) ^ (l : ℕ) • seqClass hQ0 hR C exDeg hα hRh
      [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  have e1 : ∀ i : Fin (m + 2), ((Fin.rev i : Fin (m + 2)) : ℕ) = m + 1 - i := fun i => by
    rw [Fin.val_rev]
    omega
  have e2 : ∀ i : Fin (m + 2), m + 1 - ((Fin.rev i : Fin (m + 2)) : ℕ) = i := fun i => by
    rw [e1]
    omega
  have hw' : ∀ i : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, (i : ℕ)), (1, t, 1), (1, s, m + 1 - i)] = mu := fun i => by
    have h1 := hw (Fin.rev i)
    rw [e2, e1] at h1
    exact h1
  have key := sum_neg_one_pow_smul_seqClass_up hQ0 hQs hR C hQ exDeg hα hRh hst m hcart hu hm
    lam mu hw'
  rw [← Equiv.sum_comp Fin.revPerm] at key
  have hterm : ∀ l : Fin (m + 2), (-1 : ℤ) ^ (l : ℕ) • seqClass hQ0 hR C exDeg hα hRh
      [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] lam mu (hw l) =
      (-1 : ℤ) ^ (m + 1) • ((-1 : ℤ) ^ ((Fin.revPerm l : Fin (m + 2)) : ℕ) •
        seqClass hQ0 hR C exDeg hα hRh [(1, s, ((Fin.revPerm l : Fin (m + 2)) : ℕ)), (1, t, 1),
          (1, s, m + 1 - (Fin.revPerm l : Fin (m + 2)))] lam mu (hw' (Fin.revPerm l))) := by
    intro l
    have hl : (l : ℕ) ≤ m + 1 := by omega
    rw [seqClass_congr hQ0 hR C exDeg hα hRh
      (show [((1 : ℤˣ), s, ((Fin.revPerm l : Fin (m + 2)) : ℕ)), (1, t, 1),
          (1, s, m + 1 - (Fin.revPerm l : Fin (m + 2)))] =
        [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] by
        rw [Fin.revPerm_apply, e2, e1]) lam mu (hw' (Fin.revPerm l)) (hw l),
      smul_smul, Fin.revPerm_apply, e1, ← pow_add]
    congr 1
    rw [show m + 1 + (m + 1 - (l : ℕ)) = 2 * (m + 1 - l) + l by omega, pow_add, pow_mul]
    simp
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.smul_sum, key, smul_zero]

end Up

namespace U

variable (k) (α) (h : I → X →+ ℤ) (Q) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The quantum Serre relation among the classes of the divided-power 1-morphisms
`E_i^{(a)} E_j E_i^{(b)} 1_λ` of the 2-category `U` of Khovanov and Lauda, for all `i ≠ j` and
at every weight: if the diagonal of `Q` is zero, `Q_ji(u, v) = Q_ij(v, u)`, and each `Q_ij(u, v)`
with `i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{1 - a_ij} (-1)^l [E_i^{(1 - a_ij - l)} E_j E_i^{(l)} 1_λ] = 0`. -/
theorem sum_neg_one_pow_smul_divClass_E (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), i, C.serreExp i j - l), (1, j, 1), (1, i, (l : ℕ))] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • divClass k α h Q c C hα hQ0 hQ
      [(1, i, C.serreExp i j - l), (1, j, 1), (1, i, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hle := C.cartan_nonpos i j hij
  have hN : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    unfold QuantumGroup.CartanDatum.serreExp
    omega
  generalize C.serreExp i j = N at hN hw
  subst hN
  exact sum_neg_one_pow_smul_seqClass_up' hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
    (leftDeg C h) hα _ hij (-C.cartan i j).toNat (by omega) (hu i j hij) (hm i j hij) lam mu hw

end U

namespace A

variable (k) (α) (h : I → X →+ ℤ) (Q)

/-- The quantum Serre relation among the classes of the graded divided powers
`E_i^{(a)} E_j E_i^{(b)} 1_λ` of Rouquier's 2-category `A`, for all `i ≠ j` and at every
weight: if the diagonal of `Q` is zero, `Q_ji(u, v) = Q_ij(v, u)`, and each `Q_ij(u, v)` with
`i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{1 - a_ij} (-1)^l [E_i^{(1 - a_ij - l)} E_j E_i^{(l)} 1_λ] = 0`. -/
theorem sum_neg_one_pow_smul_gradedDivClass_E (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), i, C.serreExp i j - l), (1, j, 1), (1, i, (l : ℕ))] = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • gradedDivClass k α h Q C hα hQ0 hQ
      [(1, i, C.serreExp i j - l), (1, j, 1), (1, i, (l : ℕ))] lam mu (hw l) = 0 := by
  let _ := grading k α h Q C hα hQ0 hQ
  have hle := C.cartan_nonpos i j hij
  have hN : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    unfold QuantumGroup.CartanDatum.serreExp
    omega
  generalize C.serreExp i j = N at hN hw
  subst hN
  simp only [gradedDivClass_eq_classOfShiftedIdem]
  exact sum_neg_one_pow_smul_seqClass_up' hQ0 hQs (fun _ _ _ => Set.subset_union_left) C hQ
    (invDeg C h) hα _ hij (-C.cartan i j).toNat (by omega) (hu i j hij) (hm i j hij) lam mu hw

end A

end KacMoody
