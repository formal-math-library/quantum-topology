/-
The pitchfork for a cup of one colour and a strand of another colour in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.Pitchfork
import Canon.Lemmas.KacMoody.CalcSwapInv
import Canon.QuantumGroup.CartanDatum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The mixed pitchfork in the 2-Kac–Moody algebra

Let `i ≠ j`. In Rouquier's 2-category the generators `φ_{j,μ,n}` and the composites
`η_j ; (F_j x)^n ; ψ_jj` are 2-morphisms from the empty word to `E_j F_j`. This file computes
what happens when such a cup of colour `j` is pulled through a strand `E_i` on its left by the
crossing `τ_ij` and the sideways crossing `σ_ij`. With `d = ⟨h_j, μ⟩` for the weight `μ` on the
right, `d' = ⟨h_j, μ + α_i⟩` and `t_ji` the coefficient of `u ^ (-a_ji)` in `Q_ji`:

* `KacMoody.Zphi_Zcross_Zsigma_of_pos`: if `d' > 0` then
  `(E_i φ_{d-1}) ; (τ_ij F_j) ; (E_j σ_ij) = t_ji (φ_{d'-1} E_i)`;
* `KacMoody.Zphi_Zcross_Zsigma_of_nonpos`: if `d > 0 ≥ d'` then
  `(E_i φ_{d-1}) ; (τ_ij F_j) ; (E_j σ_ij) = -t_ji ((η ; (F_j x)^(-d') ; ψ) E_i)`;
* `KacMoody.Zunit_Zdots_Zpsi_Zcross_Zsigma`: if `d ≤ 0` then
  `(E_i (η ; (F_j x)^(-d) ; ψ)) ; (τ_ij F_j) ; (E_j σ_ij) = t_ji ((η ; (F_j x)^(-d') ; ψ) E_i)`.

These are the three cases of the statement that the leftward cup of colour `j` of Brundan's
isomorphism slides through a strand of colour `i`; the compatibility
`c (μ + α_i) j = t_ji c μ j` of the bubble parameters is what makes the three cases one
statement. The proofs test against the sideways crossing `σ_jj` and the dotted counits, using
the inversion relations, the mixed braid relation and the homogeneity of `Q_ji`
(`KacMoody.fst_le_of_mem_support_Q` and the lemmas after it).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

section Support

variable {I : Type u} {k : Type w} [CommRing k] (C : QuantumGroup.CartanDatum I)
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The exponents `(p, q)` of a monomial of `Q_ij`, `i ≠ j`, satisfy
`p d_i + q d_j = -d_i a_ij`: this is the homogeneity of `Q_ij`. -/
theorem weight_eq_of_mem_support_Q
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    {i j : I} (hij : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (Q i j).support) :
    (m 0 : ℤ) * C.d i + (m 1 : ℤ) * (C.d j) = -((C.d i : ℤ) * C.cartan i j) := by
  have h1 := hQ i j hij (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuantumGroup.CartanDatum.pairing, C.cartan_diag, nsmul_eq_mul] at h1
  linarith

/-- In a monomial of `Q_ij`, `i ≠ j`, the exponent of the first variable is at most `-a_ij`. -/
theorem fst_le_of_mem_support_Q
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    {i j : I} (hij : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (Q i j).support) :
    m 0 ≤ (-C.cartan i j).toNat := by
  have h1 := weight_eq_of_mem_support_Q C hQ hij hm
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hd' : (0 : ℤ) ≤ (m 1 : ℤ) * C.d j := by positivity
  have h2 : (m 0 : ℤ) * C.d i ≤ (-C.cartan i j) * C.d i := by linarith
  have h3 : (m 0 : ℤ) ≤ -C.cartan i j := le_of_mul_le_mul_right h2 hd
  omega

/-- The only monomial of `Q_ij`, `i ≠ j`, in which the first variable has the exponent `-a_ij`
is the pure power of the first variable. -/
theorem eq_single_zero_of_mem_support_Q
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    {i j : I} (hij : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (Q i j).support)
    (h0 : m 0 = (-C.cartan i j).toNat) : m = Finsupp.single 0 (-C.cartan i j).toNat := by
  have h1 := weight_eq_of_mem_support_Q C hQ hij hm
  have hc := C.cartan_nonpos i j hij
  have hd' : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have h2 : (m 0 : ℤ) = -C.cartan i j := by omega
  have h3 : (m 1 : ℤ) * C.d j = 0 := by rw [h2] at h1; linarith
  have h4 : m 1 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · omega
  ext x
  fin_cases x
  · simpa using h0
  · simpa using h4

/-- In a monomial of `Q_ij`, `i ≠ j`, the exponent of the second variable is at most
`-a_ji`. -/
theorem snd_le_of_mem_support_Q
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    {i j : I} (hij : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (Q i j).support) :
    m 1 ≤ (-C.cartan j i).toNat := by
  have h1 := weight_eq_of_mem_support_Q C hQ hij hm
  have hs := C.symm i j
  have hd : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have hd' : (0 : ℤ) ≤ (m 0 : ℤ) * C.d i := by positivity
  have h2 : (m 1 : ℤ) * C.d j ≤ (-C.cartan j i) * C.d j := by linarith
  have h3 : (m 1 : ℤ) ≤ -C.cartan j i := le_of_mul_le_mul_right h2 hd
  omega

/-- The only monomial of `Q_ij`, `i ≠ j`, in which the second variable has the exponent `-a_ji`
is the pure power of the second variable. -/
theorem eq_single_one_of_mem_support_Q
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    {i j : I} (hij : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (Q i j).support)
    (h0 : m 1 = (-C.cartan j i).toNat) : m = Finsupp.single 1 (-C.cartan j i).toNat := by
  have h1 := weight_eq_of_mem_support_Q C hQ hij hm
  have hs := C.symm i j
  have hc := C.cartan_nonpos j i hij.symm
  have hd' : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have h2 : (m 1 : ℤ) = -C.cartan j i := by omega
  have h3 : (m 0 : ℤ) * C.d i = 0 := by rw [h2] at h1; linarith
  have h4 : m 0 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · omega
  ext x
  fin_cases x
  · simpa using h4
  · simpa using h0

/-- The coefficient of a pure power of the second variable in `Q_ij` is the coefficient of the
same power of the first variable in `Q_ji`, when `Q_ij(u, v) = Q_ji(v, u)`. -/
theorem coeff_single_one_Q
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (i j : I) (n : ℕ) :
    (Q i j).coeff (Finsupp.single 1 n) = (Q j i).coeff (Finsupp.single 0 n) := by
  rw [hQsymm i j]
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _) (Q j i) (Finsupp.single 0 n)
  rwa [Finsupp.mapDomain_single, Equiv.swap_apply_left] at h

end Support

section Pitchfork

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

open Classical in
/-- The composite `φ_n ; x^m ; ε` for `m < ⟨h_i, μ⟩` is the identity if `m = n` and zero
otherwise. -/
theorem Zphi_Zdots_Zcounit_eq_ite [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (n : ℕ) (hm : m < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i n v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) =
      if m = n then P a ur v f else 0 := by
  split_ifs with hmn
  · subst hmn
    exact Zphi_Zdot_Zcounit a ur i v hm f
  · exact Zphi_Zdot_Zcounit_of_ne a ur i v hm hmn f

variable (C : QuantumGroup.CartanDatum I)

/-- The mixed pitchfork for the generators `φ`: for `i ≠ j` and a weight `μ` with
`d' = ⟨h_j, μ + α_i⟩ > 0` and `d = ⟨h_j, μ⟩`,
`(E_i φ_{j,μ,d-1}) ; (τ_ij F_j) ; (E_j σ_ij) = t_ji (φ_{j,μ+α_i,d'-1} E_i)`. -/
theorem Zphi_Zcross_Zsigma_of_pos [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (hd : 0 < h j (wordAct (act α) ((1, i) :: v) a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ((1, i) :: ur) j ((h j (wordAct (act α) v a)).toNat - 1) v
        (Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v f)) =
      (t j i : k) • Zphi a ur j ((h j (wordAct (act α) ((1, i) :: v) a)).toNat - 1)
        ((1, i) :: v) f := by
  classical
  have hμ : h j (wordAct (act α) ((1, i) :: v) a) =
      h j (wordAct (act α) v a) + C.cartan j i := by
    rw [wordAct_cons, act_one, map_add, hα]
  have hc := C.cartan_nonpos j i hij.symm
  set D := h j (wordAct (act α) v a) with hD
  set D' := h j (wordAct (act α) ((1, i) :: v) a) with hD'
  set A := (-C.cartan j i).toNat with hA
  have hn : D.toNat - 1 = D'.toNat - 1 + A := by omega
  rw [← Zsigma_P a ((1, j) :: ur) ur i j v ((1, j) :: (-1, j) :: (1, i) :: v) (by simp) f,
    ← Zsigma_Zpsi a ur j ((1, i) :: v) f]
  simp only [map_add, map_sum]
  have h1 : Zphi a ((1, i) :: ur) j (D.toNat - 1) v (Zcross a ur i j ((-1, j) :: v)
      (Zsigma a ((1, j) :: ur) i j v (Zsigma a ur j j ((1, i) :: v)
        (Zpsi a ur j j ((1, i) :: v) f)))) = 0 := by
    rw [Zcross_Zsigma_Zsigma', map_sub, Zphi_Zsigma, zero_sub, neg_eq_zero]
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 := fst_le_of_mem_support_Q C hQ hij.symm hm
    rw [Finset.sum_eq_zero, smul_zero]
    intro r hr
    rw [Finset.mem_range] at hr
    rw [← sw_dots_phi_0, Zphi_Zdot_Zcounit_of_ne a _ j v (by omega) (by omega), map_zero]
  rw [h1, zero_add]
  have h2 : ∀ m ∈ Finset.range D'.toNat,
      Zphi a ((1, i) :: ur) j (D.toNat - 1) v (Zcross a ur i j ((-1, j) :: v)
        (Zsigma a ((1, j) :: ur) i j v ((Zdot a ur j ((-1, j) :: (1, i) :: v) ^ m)
          (Zcounit a ur j ((1, i) :: v) (Zphi a ur j m ((1, i) :: v) f))))) =
      if m = D'.toNat - 1 then (t j i : k) • Zphi a ur j m ((1, i) :: v) f else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Zcross_Zsigma_Zdots_Zcounit hQsymm a ur hij]
    simp only [map_sum, map_smul]
    have h3 : ∀ m' ∈ (Q i j).support, MvPolynomial.coeff m' (Q i j) •
        Zphi a ((1, i) :: ur) j (D.toNat - 1) v ((Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m' 0)
          ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (m + m' 1))
            (Zcounit a ((1, i) :: ur) j v (Zphi a ur j m ((1, i) :: v) f)))) =
        if m' = Finsupp.single 1 A then
          (if m = D'.toNat - 1 then (t j i : k) • Zphi a ur j m ((1, i) :: v) f else 0)
        else 0 := by
      intro m' hm'
      have hm1 := snd_le_of_mem_support_Q C hQ hij hm'
      rw [← sw_dots_phi_0, Zphi_Zdots_Zcounit_eq_ite a _ j v _ (by omega)]
      by_cases he : m' = Finsupp.single 1 A
      · subst he
        rw [if_pos rfl]
        simp only [Finsupp.single_apply, if_true]
        have e0 : (if (1 : Fin 2) = 0 then A else 0) = 0 := if_neg (by decide)
        rw [e0, pow_zero, Module.End.one_apply, coeff_single_one_Q hQsymm, ht j i hij.symm]
        by_cases hmn : m = D'.toNat - 1
        · rw [if_pos hmn, if_pos (by omega), P_Zphi a _ _ _ _ _ _ (by simp)]
        · rw [if_neg hmn, if_neg (by omega), smul_zero]
      · rw [if_neg he, if_neg, map_zero, smul_zero]
        intro hmm
        exact he (eq_single_one_of_mem_support_Q C hQ hij hm' (by omega))
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq']
    split_ifs with hs hmn
    · rfl
    · rfl
    · have h4 : MvPolynomial.coeff (Finsupp.single 1 A) (Q i j) = 0 :=
        MvPolynomial.notMem_support_iff.1 hs
      rw [coeff_single_one_Q hQsymm, ht j i hij.symm] at h4
      rw [h4, zero_smul]
    · rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

/-- The mixed pitchfork across the change of sign: for `i ≠ j` and a weight `μ` with
`d = ⟨h_j, μ⟩ > 0` and `d' = ⟨h_j, μ + α_i⟩ ≤ 0`,
`(E_i φ_{j,μ,d-1}) ; (τ_ij F_j) ; (E_j σ_ij) = -t_ji ((η_j ; (F_j x)^(-d') ; ψ_jj) E_i)`. -/
theorem Zphi_Zcross_Zsigma_of_nonpos [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (hd : 0 < h j (wordAct (act α) v a))
    (hd' : h j (wordAct (act α) ((1, i) :: v) a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ((1, i) :: ur) j ((h j (wordAct (act α) v a)).toNat - 1) v
        (Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v f)) =
      -((t j i : k) • Zunit a ur j ((1, i) :: v)
        ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^
            (-h j (wordAct (act α) ((1, i) :: v) a)).toNat)
          (Zpsi a ur j j ((1, i) :: v) f))) := by
  classical
  have hμ : h j (wordAct (act α) ((1, i) :: v) a) =
      h j (wordAct (act α) v a) + C.cartan j i := by
    rw [wordAct_cons, act_one, map_add, hα]
  have hc := C.cartan_nonpos j i hij.symm
  set D := h j (wordAct (act α) v a) with hD
  set D' := h j (wordAct (act α) ((1, i) :: v) a) with hD'
  set A := (-C.cartan j i).toNat with hA
  have hD0 : D'.toNat = 0 := by omega
  rw [← Zsigma_P a ((1, j) :: ur) ur i j v ((1, j) :: (-1, j) :: (1, i) :: v) (by simp) f,
    ← Zsigma_Zpsi a ur j ((1, i) :: v) f, ← hD', hD0, Finset.range_zero, Finset.sum_empty,
    add_zero, Zcross_Zsigma_Zsigma', map_sub, Zphi_Zsigma, zero_sub, neg_inj]
  simp only [map_sum, map_smul]
  have key : ∀ m ∈ (Q j i).support, MvPolynomial.coeff m (Q j i) •
      ∑ r ∈ Finset.range (m 0), Zphi a ((1, i) :: ur) j (D.toNat - 1) v
        ((Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m 1)
          ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (m 0 - 1 - r))
            (Zcounit a ((1, i) :: ur) j v (Zunit a ur j ((1, i) :: v)
              ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r)
                (Zpsi a ur j j ((1, i) :: v) f)))))) =
      if m = Finsupp.single 0 A then (t j i : k) • Zunit a ur j ((1, i) :: v)
        ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ (-D').toNat)
          (Zpsi a ur j j ((1, i) :: v) f)) else 0 := by
    intro m hm
    have hm0 := fst_le_of_mem_support_Q C hQ hij.symm hm
    have term : ∀ r ∈ Finset.range (m 0), Zphi a ((1, i) :: ur) j (D.toNat - 1) v
        ((Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m 1)
          ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (m 0 - 1 - r))
            (Zcounit a ((1, i) :: ur) j v (Zunit a ur j ((1, i) :: v)
              ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r)
                (Zpsi a ur j j ((1, i) :: v) f)))))) =
        if r = (-D').toNat ∧ m 0 = A then (Zdot a ur i v ^ m 1) (Zunit a ur j ((1, i) :: v)
          ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ (-D').toNat)
            (Zpsi a ur j j ((1, i) :: v) f))) else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← sw_dots_phi_0]
      by_cases hr' : r < (-D').toNat
      · rw [Zunit_Zdot_Zpsi a ur j ((1, i) :: v) hr' f, if_neg (by omega)]
        simp
      · rw [Zphi_Zdots_Zcounit_eq_ite a _ j v _ (by omega)]
        by_cases hs : m 0 - 1 - r = D.toNat - 1
        · have hr2 : r = (-D').toNat := by omega
          subst hr2
          rw [if_pos hs, if_pos ⟨rfl, by omega⟩, P_Zunit a _ _ _ _ _ (by simp)]
        · rw [if_neg hs, if_neg (by omega), map_zero]
    rw [Finset.sum_congr rfl term]
    by_cases he : m = Finsupp.single 0 A
    · subst he
      have e1 : (Finsupp.single (0 : Fin 2) A) 0 = A := by simp
      have e2 : (Finsupp.single (0 : Fin 2) A) 1 = 0 := by simp
      rw [if_pos rfl, ht j i hij.symm, e1, e2]
      simp only [and_true, pow_zero, Module.End.one_apply]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
    · rw [if_neg he, Finset.sum_eq_zero, smul_zero]
      intro r _
      rw [if_neg]
      intro hh
      exact he (eq_single_zero_of_mem_support_Q C hQ hij.symm hm hh.2)
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · have h4 : MvPolynomial.coeff (Finsupp.single 0 A) (Q j i) = 0 :=
      MvPolynomial.notMem_support_iff.1 hs
    rw [ht j i hij.symm] at h4
    rw [h4, zero_smul]

/-- The mixed pitchfork for the dotted composites of the unit and `ψ`: for `i ≠ j` and a
weight `μ` with `d = ⟨h_j, μ⟩ ≤ 0` and `d' = ⟨h_j, μ + α_i⟩`, the composite
`(E_i (η_j ; (F_j x)^(-d) ; ψ_jj)) ; (τ_ij F_j) ; (E_j σ_ij)` is
`t_ji ((η_j ; (F_j x)^(-d') ; ψ_jj) E_i)`. -/
theorem Zunit_Zdots_Zpsi_Zcross_Zsigma [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (hd : h j (wordAct (act α) v a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ((1, i) :: ur) j v
        ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ (-h j (wordAct (act α) v a)).toNat)
          (Zpsi a ((1, i) :: ur) j j v
            (Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v f)))) =
      (t j i : k) • Zunit a ur j ((1, i) :: v)
        ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^
            (-h j (wordAct (act α) ((1, i) :: v) a)).toNat)
          (Zpsi a ur j j ((1, i) :: v) f)) := by
  classical
  have hμ : h j (wordAct (act α) ((1, i) :: v) a) =
      h j (wordAct (act α) v a) + C.cartan j i := by
    rw [wordAct_cons, act_one, map_add, hα]
  have hc := C.cartan_nonpos j i hij.symm
  set D := h j (wordAct (act α) v a) with hD
  set D' := h j (wordAct (act α) ((1, i) :: v) a) with hD'
  set A := (-C.cartan j i).toNat with hA
  have hD0 : D'.toNat = 0 := by omega
  -- vanishing of `η ; x^r ; ψ` after dots on the strand `E_i`
  have van : ∀ (r q : ℕ), r < (-D').toNat → Zunit a ur j ((1, i) :: v)
      ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r)
        ((Zdot a ((1, j) :: (-1, j) :: ur) i v ^ q) (Zpsi a ur j j ((1, i) :: v) f))) = 0 := by
    intro r q hr
    rw [← sw_psi_dots_0, Zunit_Zdot_Zpsi a ur j ((1, i) :: v) hr]
  -- the composite `η ; x^n ; σ_ij ; τ_ij ; ψ'`
  have dt : ∀ n : ℕ, Zunit a ((1, i) :: ur) j v ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ n)
      (Zsigma a ur i j ((1, j) :: v) (Zcross a ((-1, j) :: ur) i j v
        (Zpsi a ur j j ((1, i) :: v) f)))) =
      if n = (-D).toNat then (t j i : k) • Zunit a ur j ((1, i) :: v)
        ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ (-D').toNat)
          (Zpsi a ur j j ((1, i) :: v) f)) else
      if n < (-D).toNat then 0 else
        Zunit a ((1, i) :: ur) j v ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ n)
          (Zsigma a ur i j ((1, j) :: v) (Zcross a ((-1, j) :: ur) i j v
            (Zpsi a ur j j ((1, i) :: v) f)))) := by
    intro n
    split_ifs with h1 h2
    · subst h1
      rw [Zunit_Zdots_Zsigma_Zcross hQsymm a ur hij]
      have key : ∀ m ∈ (Q j i).support, MvPolynomial.coeff m (Q j i) •
          Zunit a ur j ((1, i) :: v) ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ ((-D).toNat + m 0))
            ((Zdot a ((1, j) :: (-1, j) :: ur) i v ^ m 1) (Zpsi a ur j j ((1, i) :: v) f))) =
          if m = Finsupp.single 0 A then (t j i : k) • Zunit a ur j ((1, i) :: v)
            ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ (-D').toNat)
              (Zpsi a ur j j ((1, i) :: v) f)) else 0 := by
        intro m hm
        have hm0 := fst_le_of_mem_support_Q C hQ hij.symm hm
        by_cases he : m = Finsupp.single 0 A
        · subst he
          have e1 : (Finsupp.single (0 : Fin 2) A) 0 = A := by simp
          have e2 : (Finsupp.single (0 : Fin 2) A) 1 = 0 := by simp
          rw [if_pos rfl, ht j i hij.symm, e1, e2, pow_zero, Module.End.one_apply,
            show (-D).toNat + A = (-D').toNat by omega]
        · have hne : m 0 ≠ A := fun hh => he (eq_single_zero_of_mem_support_Q C hQ hij.symm hm hh)
          rw [if_neg he, van _ _ (by omega), smul_zero]
      rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
      split_ifs with hs
      · rfl
      · have h4 : MvPolynomial.coeff (Finsupp.single 0 A) (Q j i) = 0 :=
          MvPolynomial.notMem_support_iff.1 hs
        rw [ht j i hij.symm] at h4
        rw [h4, zero_smul]
    · rw [Zunit_Zdots_Zsigma_Zcross hQsymm a ur hij]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm0 := fst_le_of_mem_support_Q C hQ hij.symm hm
      rw [van _ _ (by omega), smul_zero]
    · rfl
  rw [← Zsigma_P a ((1, j) :: ur) ur i j v ((1, j) :: (-1, j) :: (1, i) :: v) (by simp) f,
    ← Zsigma_Zpsi a ur j ((1, i) :: v) f, ← hD', hD0, Finset.range_zero, Finset.sum_empty,
    add_zero, Zcross_Zsigma_Zsigma']
  have hps := Zpsi_Zsigma a ((1, i) :: ur) j v (Zsigma a ur i j ((1, j) :: v)
    (Zcross a ((-1, j) :: ur) i j v (Zpsi a ur j j ((1, i) :: v) f)))
  rw [← hD] at hps
  simp only [map_sub, map_sum, map_smul]
  rw [eq_sub_of_add_eq hps]
  simp only [map_sub, map_sum]
  rw [← P_Zdot_pow a _ _ _ _ _ (by simp), Zunit_P a _ _ _ _ _ (by simp), dt, if_pos rfl]
  have z1 : ∑ n ∈ Finset.range (-D).toNat, Zunit a ((1, i) :: ur) j v
      ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ (-D).toNat) (Zchi a ((1, i) :: ur) j n v
        (Zunit a ((1, i) :: ur) j v ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ n)
          (Zsigma a ur i j ((1, j) :: v) (Zcross a ((-1, j) :: ur) i j v
            (Zpsi a ur j j ((1, i) :: v) f))))))) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [dt, if_neg (by omega), if_pos hn]
    simp
  have z2 : ∑ m ∈ (Q j i).support, MvPolynomial.coeff m (Q j i) •
      ∑ r ∈ Finset.range (m 0), Zunit a ((1, i) :: ur) j v
        ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ (-D).toNat) (Zpsi a ((1, i) :: ur) j j v
          ((Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m 1)
            ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (m 0 - 1 - r))
              (Zcounit a ((1, i) :: ur) j v (Zunit a ur j ((1, i) :: v)
                ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r)
                  (Zpsi a ur j j ((1, i) :: v) f)))))))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 := fst_le_of_mem_support_Q C hQ hij.symm hm
    rw [Finset.sum_eq_zero, smul_zero]
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Zunit_Zdot_Zpsi a ur j ((1, i) :: v) (by omega)]
    simp
  rw [z1, z2, sub_zero, sub_zero]

end Pitchfork

end KacMoody
