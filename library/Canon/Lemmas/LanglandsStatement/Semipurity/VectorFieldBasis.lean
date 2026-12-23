import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.LanglandsStatement.Semipurity.LatticeVanishing
import Mathlib.Data.Finsupp.Weight

/-!
# Bases of differential operators adapted to commuting vector fields

Let `w_i` be commuting operators of order one in a frame whose symbols are `ξ_{ι i}` plus
combinations of the `ξ_l` outside the range of `ι`. The products of monomials in the other lifts
and in the `w_i` form a basis of the operators as a right module over the functions, and the
operators of bounded order give finite lattices stable under commutators with the `w_i`.

## Main results

* `Semipurity.exists_adaptedBasis`: the basis.
* `Semipurity.exists_stable_orderLT`: the lattices.
-/

universe u

open MvPolynomial

noncomputable section

namespace Semipurity

variable {R D : Type u} [CommRing R] [Ring D] {n e : ℕ} (Φ : DifferentialFrame R D n)

/-- Products of operators of bounded order. -/
theorem mul_mem_orderLT' {a b : ℕ} {P Q : D} (hP : P ∈ Φ.orderLT a) (hQ : Q ∈ Φ.orderLT (b + 1)) :
    P * Q ∈ Φ.orderLT (a + b) := by
  rcases a with _ | a
  · rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [hP, zero_mul]
    exact zero_mem _
  · exact Φ.orderLT_mono (by omega) (Φ.mul_mem_orderLT hP hQ)

/-- Products of operators known up to lower order. -/
theorem mul_sub_nf_mem {a b : ℕ} {P Q : D} {s t : MvPolynomial (Fin n) R}
    (hs : s ∈ DifferentialFrame.polyLT R n (a + 1)) (hP : P - Φ.nf s ∈ Φ.orderLT a)
    (ht : t ∈ DifferentialFrame.polyLT R n (b + 1)) (hQ : Q - Φ.nf t ∈ Φ.orderLT b) :
    P * Q - Φ.nf (s * t) ∈ Φ.orderLT (a + b) := by
  have h : P * Q - Φ.nf (s * t) = (P - Φ.nf s) * Q + Φ.nf s * (Q - Φ.nf t) +
      (Φ.nf s * Φ.nf t - Φ.nf (s * t)) := by noncomm_ring
  rw [h]
  refine add_mem (add_mem (mul_mem_orderLT' Φ hP ?_) ?_) (Φ.nf_mul_sub_mem hs ht)
  · rw [← sub_add_cancel Q (Φ.nf t)]
    exact add_mem (Φ.orderLT_mono (Nat.le_succ b) hQ) (Φ.nf_mem_orderLT ht)
  · exact Φ.mul_mem_orderLT (Φ.nf_mem_orderLT hs) hQ

variable (ι : Fin e ↪ Fin n) {w : Fin e → D} (hwc : ∀ i j, Commute (w i) (w j))
  {ℓ : Fin e → MvPolynomial (Fin n) R}
  (hℓ : ∀ i, ∃ b : Fin n → R, (∀ i', b (ι i') = 0) ∧ ℓ i = X (ι i) + ∑ l, C (b l) * X l)
  (hlead : ∀ i, w i - Φ.nf (ℓ i) ∈ Φ.orderLT 1)

/-- The substitution with symbols `ℓ i` and its inverse. -/
theorem exists_substitution
    (hℓ : ∀ i, ∃ b : Fin n → R, (∀ i', b (ι i') = 0) ∧ ℓ i = X (ι i) + ∑ l, C (b l) * X l) :
    ∃ σ σ' : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R,
      (∀ s, σ' (σ s) = s) ∧ (∀ s, σ (σ' s) = s) ∧ (∀ i, σ (X (ι i)) = ℓ i) ∧
      (∀ l, (∀ i, ι i ≠ l) → σ (X l) = X l) ∧ (∀ l, (σ (X l)).IsHomogeneous 1) ∧
      ∀ l, (σ' (X l)).IsHomogeneous 1 := by
  classical
  choose c hc hcℓ using hℓ
  let ex : Fin n → Option (Fin e) := fun l => if h : ∃ i, ι i = l then some h.choose else none
  have hex : ∀ i, ex (ι i) = some i := fun i => by
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    simp only [ex, dif_pos h, ι.injective h.choose_spec]
  have hex' : ∀ l, (∀ i, ι i ≠ l) → ex l = none := fun l h => dif_neg fun ⟨i, hi⟩ => h i hi
  let T : Fin e → MvPolynomial (Fin n) R := fun i => ∑ l, C (c i l) * X l
  let σ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval fun l => (ex l).elim (X l) fun i => X l + T i
  let σ' : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval fun l => (ex l).elim (X l) fun i => X l - T i
  have hσι : ∀ i, σ (X (ι i)) = X (ι i) + T i ∧ σ' (X (ι i)) = X (ι i) - T i := fun i => by
    simp [σ, σ', hex]
  have hσ0 : ∀ l, (∀ i, ι i ≠ l) → σ (X l) = X l ∧ σ' (X l) = X l := fun l h => by
    simp [σ, σ', hex' l h]
  have hTfix : ∀ i, σ (T i) = T i ∧ σ' (T i) = T i := fun i => by
    constructor <;>
    · simp only [T, map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : ∃ i', ι i' = l
      · obtain ⟨i', rfl⟩ := hl
        simp [hc]
      · push Not at hl
        simp [σ, σ', hex' l hl]
  have h1 : σ'.comp σ = AlgHom.id R _ := MvPolynomial.algHom_ext fun l => by
    by_cases hl : ∃ i, ι i = l
    · obtain ⟨i, rfl⟩ := hl
      rw [AlgHom.comp_apply, (hσι i).1, map_add, (hTfix i).2, (hσι i).2, sub_add_cancel]
      rfl
    · push Not at hl
      rw [AlgHom.comp_apply, (hσ0 l hl).1, (hσ0 l hl).2]
      rfl
  have h2 : σ.comp σ' = AlgHom.id R _ := MvPolynomial.algHom_ext fun l => by
    by_cases hl : ∃ i, ι i = l
    · obtain ⟨i, rfl⟩ := hl
      rw [AlgHom.comp_apply, (hσι i).2, map_sub, (hTfix i).1, (hσι i).1, add_sub_cancel_right]
      rfl
    · push Not at hl
      rw [AlgHom.comp_apply, (hσ0 l hl).2, (hσ0 l hl).1]
      rfl
  have hT : ∀ i, (T i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _
  refine ⟨σ, σ', DFunLike.congr_fun h1, DFunLike.congr_fun h2,
    fun i => (hσι i).1.trans (hcℓ i).symm, fun l h => (hσ0 l h).1, fun l => ?_, fun l => ?_⟩ <;>
  · by_cases hl : ∃ i, ι i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [(hσι i).1, (hσι i).2]
      first
      | exact (isHomogeneous_X R _).add (hT i)
      | exact (isHomogeneous_X R _).sub (hT i)
    · push Not at hl
      simp only [(hσ0 l hl).1, (hσ0 l hl).2]
      exact isHomogeneous_X R _

/-- The product of a monomial in the other lifts and one in the vector fields. -/
def adaptedMonomial (γ : Fin n →₀ ℕ) : D :=
  Φ.opMonomial (γ.filter fun l => ∀ i, ι i ≠ l) *
    DifferentialFrame.monomialHom w hwc
      (Multiplicative.ofAdd (γ.comapDomain ι ι.injective.injOn))

theorem adaptedMonomial_add_single (γ : Fin n →₀ ℕ) (j : Fin e) :
    adaptedMonomial Φ ι hwc (γ + Finsupp.single (ι j) 1) = adaptedMonomial Φ ι hwc γ * w j := by
  have h1 : (γ + Finsupp.single (ι j) 1).filter (fun l => ∀ i, ι i ≠ l) =
      γ.filter (fun l => ∀ i, ι i ≠ l) := by
    rw [Finsupp.filter_add, Finsupp.filter_single_of_neg (p := fun l => ∀ i, ι i ≠ l)
      (fun h => h j rfl), add_zero]
  have h2 : (γ + Finsupp.single (ι j) 1).comapDomain ι ι.injective.injOn =
      γ.comapDomain ι ι.injective.injOn + Finsupp.single j 1 := Finsupp.ext fun i => by
    simp [Finsupp.single_apply, ι.injective.eq_iff]
  simp only [adaptedMonomial, h1, h2, ofAdd_add, map_mul, monomialHom_single, mul_assoc]

theorem adaptedMonomial_of_forall_eq_zero {γ : Fin n →₀ ℕ} (h : ∀ i, γ (ι i) = 0) :
    adaptedMonomial Φ ι hwc γ = Φ.opMonomial γ := by
  have h1 : γ.filter (fun l => ∀ i, ι i ≠ l) = γ := Finsupp.ext fun l => by
    rw [Finsupp.filter_apply]
    split_ifs with hl
    · rfl
    · push Not at hl
      obtain ⟨i, rfl⟩ := hl
      exact (h i).symm
  have h2 : γ.comapDomain ι ι.injective.injOn = 0 := Finsupp.ext fun i => h i
  simp only [adaptedMonomial, h1, h2, ofAdd_zero, map_one, mul_one]

section

variable {σ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R}
  (hσι : ∀ i, σ (X (ι i)) = ℓ i) (hσ0 : ∀ l, (∀ i, ι i ≠ l) → σ (X l) = X l)
  (hhom : ∀ l, (σ (X l)).IsHomogeneous 1)

include hhom in
theorem substitution_monomial_mem (γ : Fin n →₀ ℕ) (r : R) :
    σ (monomial γ r) ∈ DifferentialFrame.polyLT R n (γ.degree + 1) := by
  rw [monomial_eq, map_mul, show σ (C r) = C r from σ.commutes r, Finsupp.prod, map_prod, C_mul']
  refine Submodule.smul_mem _ r (DifferentialFrame.isHomogeneous_mem_polyLT ?_)
  rw [Finsupp.degree_apply]
  refine IsHomogeneous.prod _ _ _ fun l _ => ?_
  rw [map_pow]
  simpa using (hhom l).pow (γ l)

include hσι hσ0 hhom hlead in
theorem adaptedMonomial_sub_nf_mem : ∀ (d : ℕ) (γ : Fin n →₀ ℕ), γ.degree = d →
    adaptedMonomial Φ ι hwc γ - Φ.nf (σ (monomial γ 1)) ∈ Φ.orderLT d := by
  intro d
  induction d with
  | zero =>
    intro γ hγ
    rw [(Finsupp.degree_eq_zero_iff γ).1 hγ,
      adaptedMonomial_of_forall_eq_zero Φ ι hwc (fun i => rfl), monomial_zero', C_1, map_one,
      Φ.nf_one, Φ.opMonomial_zero, sub_self]
    exact zero_mem _
  | succ d ih =>
    intro γ hγ
    by_cases h : ∃ j, γ (ι j) ≠ 0
    · obtain ⟨j, hj⟩ := h
      obtain ⟨γ', rfl⟩ : ∃ γ', γ = γ' + Finsupp.single (ι j) 1 :=
        ⟨_, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
      rw [map_add, Finsupp.degree_single] at hγ
      have hd : γ'.degree = d := by omega
      rw [← mul_one (1 : R), ← monomial_mul, map_mul,
        show monomial (Finsupp.single (ι j) 1) (1 : R) = X (ι j) from rfl, hσι,
        adaptedMonomial_add_single]
      exact mul_sub_nf_mem Φ (hd ▸ substitution_monomial_mem hhom γ' 1) (ih γ' hd)
        (hσι j ▸ DifferentialFrame.isHomogeneous_mem_polyLT (hhom (ι j))) (hlead j)
    · push Not at h
      have h3 : σ (monomial γ (1 : R)) = monomial γ 1 := by
        rw [monomial_eq, map_mul, show σ (C (1 : R)) = C 1 from σ.commutes 1, Finsupp.prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [map_pow, hσ0 l fun i hi => Finsupp.mem_support_iff.1 hl (hi ▸ h i)]
      rw [adaptedMonomial_of_forall_eq_zero Φ ι hwc h, h3, Φ.nf_monomial, map_one, one_mul,
        sub_self]
      exact zero_mem _

end

include hwc hℓ hlead in
/-- The operators are free as a right module on monomials in the other lifts times monomials in
the `w_i`. -/
theorem exists_adaptedBasis [Module R D] (hright : ∀ (r : R) (P : D), r • P = P * Φ.coeff r) :
    ∃ (B : Type) (b : Module.Basis (B × (Fin e →₀ ℕ)) R D),
      ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w j := by
  classical
  obtain ⟨σ, σ', hσ'σ, hσσ', hσι, hσ0, hhom, hhom'⟩ := exists_substitution ι hℓ
  let mon := adaptedMonomial Φ ι hwc
  let g : MvPolynomial (Fin n) R →ₗ[R] D :=
    (MvPolynomial.basisMonomials (Fin n) R).constr ℕ mon
  have hg : ∀ γ r, g (monomial γ r) = mon γ * Φ.coeff r := fun γ r => by
    rw [show monomial γ r = r • MvPolynomial.basisMonomials (Fin n) R γ by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one], map_smul,
      Module.Basis.constr_basis, hright]
  have hbound : ∀ d s, s ∈ DifferentialFrame.polyLT R n (d + 1) →
      g s - Φ.nf (σ s) ∈ Φ.orderLT d := by
    intro d s hs
    refine DifferentialFrame.polyLT_induction (P := fun s => g s - Φ.nf (σ s) ∈ Φ.orderLT d)
      (by simp) (fun p q hp hq => by simpa only [map_add, add_sub_add_comm] using add_mem hp hq)
      (fun γ r hγ => ?_) hs
    have hm := adaptedMonomial_sub_nf_mem Φ ι hwc hlead hσι hσ0 hhom _ γ rfl
    have hp := substitution_monomial_mem hhom γ (1 : R)
    rw [hg, show monomial γ r = C r * monomial γ (1 : R) by rw [C_mul_monomial, mul_one], map_mul,
      show σ (C r) = C r from σ.commutes r, Φ.nf_C_mul,
      show mon γ * Φ.coeff r - Φ.coeff r * Φ.nf (σ (monomial γ 1)) =
        (mon γ * Φ.coeff r - Φ.coeff r * mon γ) +
          Φ.coeff r * (mon γ - Φ.nf (σ (monomial γ 1))) by noncomm_ring]
    refine Φ.orderLT_mono (Nat.lt_succ_iff.1 hγ) (add_mem (Φ.commutator_coeff_mem ?_ r)
      (Φ.coeff_mul_mem_orderLT hm r))
    rw [← sub_add_cancel (mon γ) (Φ.nf (σ (monomial γ 1)))]
    exact add_mem (Φ.orderLT_mono (Nat.le_succ _) hm) (Φ.nf_mem_orderLT hp)
  have hσ' : ∀ d s, s ∈ DifferentialFrame.polyLT R n d →
      σ' s ∈ DifferentialFrame.polyLT R n d := fun d s hs =>
    DifferentialFrame.polyLT_induction (P := fun s => σ' s ∈ DifferentialFrame.polyLT R n d)
      (by simp) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
      (fun γ r hγ => DifferentialFrame.polyLT_mono hγ (substitution_monomial_mem hhom' γ r)) hs
  have hbij : Function.Bijective (g.toAddMonoidHom.comp σ'.toRingHom.toAddMonoidHom) :=
    Φ.bijective_of_sub_nf_mem _ fun d s hs => by
      have h := hbound d (σ' s) (hσ' _ _ hs)
      rwa [hσσ'] at h
  have hgbij : Function.Bijective g := by
    refine (Function.Bijective.of_comp_iff g ?_).1 hbij
    exact Function.bijective_iff_has_inverse.2 ⟨σ, hσσ', hσ'σ⟩
  let E : {β : Fin n →₀ ℕ // ∀ i, β (ι i) = 0} × (Fin e →₀ ℕ) ≃ (Fin n →₀ ℕ) :=
    { toFun := fun p => p.1.1 + p.2.embDomain ι
      invFun := fun γ => (⟨γ.filter (fun l => ∀ i, ι i ≠ l), fun i =>
        Finsupp.filter_apply_neg (fun l => ∀ i, ι i ≠ l) γ fun h => h i rfl⟩,
        γ.comapDomain ι ι.injective.injOn)
      left_inv := fun ⟨⟨β, hβ⟩, α⟩ => by
        refine Prod.ext (Subtype.ext (Finsupp.ext fun l => ?_)) (Finsupp.ext fun i => ?_)
        · rw [Finsupp.filter_apply]
          split_ifs with hl
          · rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _
              (fun ⟨i, hi⟩ => hl i hi), add_zero]
          · push Not at hl
            obtain ⟨i, rfl⟩ := hl
            exact (hβ i).symm
        · simp [hβ i]
      right_inv := fun γ => Finsupp.ext fun l => by
        by_cases hl : ∃ i, ι i = l
        · obtain ⟨i, rfl⟩ := hl
          simp
        · push Not at hl
          rw [Finsupp.add_apply, Finsupp.filter_apply_pos _ _ hl,
            Finsupp.embDomain_of_notMem_range _ _ _ (fun ⟨i, hi⟩ => hl i hi), add_zero] }
  let b := ((MvPolynomial.basisMonomials (Fin n) R).map (LinearEquiv.ofBijective g hgbij)).reindex
    E.symm
  have hb : ∀ p, b p = mon (E p) := fun p => by simp [b, hg]
  refine ⟨_, b, fun β α j => ?_⟩
  rw [hb, hb, ← adaptedMonomial_add_single]
  congr 1
  simp [E, Finsupp.embDomain_add, Finsupp.embDomain_single, add_assoc]

/-- The operators of bounded order are combinations over the functions of finitely many. -/
theorem exists_combination_orderLT (d : ℕ) :
    ∃ (r : ℕ) (t : Fin r → D), (∀ a, t a ∈ Φ.orderLT d) ∧
      ∀ P ∈ Φ.orderLT d, P ∈ (combination Φ.coeff t).range := by
  classical
  have hfin : {γ : Fin n →₀ ℕ | Finsupp.degree γ < d}.Finite :=
    (Finsupp.finite_of_degree_le d).subset fun γ hγ => le_of_lt (show Finsupp.degree γ < d from hγ)
  let S := hfin.toFinset
  let t : Fin S.card → D := fun a => Φ.opMonomial (S.equivFin.symm a).1
  refine ⟨_, t, fun a => ?_, ?_⟩
  · have h := hfin.mem_toFinset.1 (S.equivFin.symm a).2
    have := Φ.nf_mem_orderLT (DifferentialFrame.monomial_mem_polyLT (1 : R) h)
    rwa [Φ.nf_monomial, map_one, one_mul] at this
  rintro _ ⟨p, hp, rfl⟩
  refine DifferentialFrame.polyLT_induction
    (P := fun p => Φ.nf p ∈ (combination Φ.coeff t).range)
    (by rw [map_zero]; exact zero_mem _) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun γ r hγ => ?_) hp
  rw [Φ.nf_monomial]
  refine smul_mem_range_combination Φ.coeff (N := D) r ?_
  have := self_mem_range_combination Φ.coeff t (S.equivFin ⟨γ, hfin.mem_toFinset.2 hγ⟩)
  simpa [t] using this

/-- Commutators with operators of order one keep the order. -/
theorem commutator_mem_orderLT {V P : D} (hV : V ∈ Φ.orderLT 2) {d : ℕ} (hP : P ∈ Φ.orderLT d) :
    V * P - P * V ∈ Φ.orderLT d := by
  obtain ⟨s, hs, rfl⟩ := hV
  obtain ⟨p, hp, rfl⟩ := hP
  rcases d with _ | d
  · rw [show p = 0 by simpa [DifferentialFrame.polyLT_zero] using hp]
    simp
  have := sub_mem (Φ.orderLT_mono (by omega : 1 + d ≤ d + 1) (Φ.nf_mul_sub_mem (a := 1) hs hp))
    (Φ.orderLT_mono (by omega : d + 1 ≤ d + 1) (Φ.nf_mul_sub_mem (b := 1) hp hs))
  rwa [mul_comm p s, sub_sub_sub_cancel_right] at this

/-- Multiplication by a function from the right keeps the order. -/
theorem mul_coeff_mem_orderLT {P : D} {d : ℕ} (hP : P ∈ Φ.orderLT d) (x : R) :
    P * Φ.coeff x ∈ Φ.orderLT d :=
  mul_mem_orderLT' Φ (b := 0) hP (Φ.coeff_mem_orderLT x)

/-- Operators of bounded order form finite lattices stable under commutators with operators of
order one and under functions on the right. -/
theorem exists_stable_orderLT {v : Fin e → D} (hv : ∀ j, v j ∈ Φ.orderLT 2) (s : Finset D) :
    ∃ (r : ℕ) (t : Fin r → D), (∀ P ∈ s, P ∈ (combination Φ.coeff t).range) ∧
      (∀ j a, v j * t a - t a * v j ∈ (combination Φ.coeff t).range) ∧
      ∀ a x, t a * Φ.coeff x ∈ (combination Φ.coeff t).range := by
  choose dP hdP using Φ.exists_mem_orderLT
  obtain ⟨r, t, ht, hmem⟩ := exists_combination_orderLT Φ (s.sup fun P => dP P + 1)
  exact ⟨r, t,
    fun P hP => hmem P (Φ.orderLT_mono (Finset.le_sup (f := fun P => dP P + 1) hP) (hdP P)),
    fun j a => hmem _ (commutator_mem_orderLT Φ (hv j) (ht a)),
    fun a x => hmem _ (mul_coeff_mem_orderLT Φ (ht a) x)⟩

end Semipurity
