/-
The absolute Maslov grading of a Heegaard diagram of the three-sphere: the normalisation by the
top class of the homology over `F₂[U_1, …, U_l]` and by the homology of a torus.
-/
import Canon.Lemmas.FloerAnalysis.INV.TorusHomology
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# The normalisation of the Maslov grading

The Maslov gradings of the generators of a Heegaard Floer complex are given by the classes of
disks up to a constant.  For a diagram of the three-sphere with `n + 1` basepoints `w_i`,
Manolescu, Ozsváth and Sarkar fix this constant by the complex in which every variable `U_i` is
set to zero: its homology is that of the torus `T^n` up to a shift, and its part of grading `e` has
to be `H_{e + n}(T^n; F₂)`.  The definition `HeegaardFloer.IsGrading` asks instead that the homology
over `F₂[U_1, …, U_{n+1}]` has its top class in grading `0`.  Both give the same grading.

The proof compares the top degrees of the two homologies, for any free complex over
`F₂[U_1, …, U_l]` on finitely many graded generators.  Filter it by the degree of the monomials;
the successive quotients are sums of copies of the complex with all variables set to zero, moved
down by even numbers.  So above the top degree `t` of the homology of the latter every cycle is a
boundary, and a cycle of grading `t` of the latter that is not a boundary lifts.

## Main results

* `HeegaardFloer.MaslovNormalisation.topClass_iff_eq_zero`: the homology of the free complex has
  the same top degree as the homology of the complex with all variables set to zero.
* `HeegaardFloer.MaslovNormalisation.isGrading_iff_hasTorusHomology`: in the definition of the
  gradings the top class of the homology may be replaced by the homology of the torus.
-/

open CategoryTheory AlgebraicTopology FloerAnalysis MvPolynomial

open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.MaslovNormalisation

variable {G : Type*} {l : ℕ}

/-! ### The parts of a chain at the monomials -/

/-- The part of an element of the free module over `F₂[U_1, …, U_l]` on `G` at the monomial `U^m`:
its coefficients there, a combination of elements of `G`. -/
def monomialPart (G : Type*) {l : ℕ} (m : Fin l →₀ ℕ) :
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.mapRange.linearMap (lcoeff (ZMod 2) m)

theorem monomialPart_apply (m : Fin l →₀ ℕ) (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) (x : G) :
    monomialPart G m c x = coeff m (c x) := rfl

/-- An element lies in the Maslov piece `e` exactly when, for every `m`, its part at `U^m` is a
combination of generators of grading `e + 2 |m|`. -/
theorem mem_maslovPiece_iff_monomialPart (M : G → ℤ) (e : ℤ)
    (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    c ∈ maslovPiece M e ↔ ∀ m, monomialPart G m c ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 2 * (m.degree : ℤ)} := by
  rw [MinusLaws.mem_maslovPiece_iff]
  simp only [Finsupp.mem_supported, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    monomialPart_apply, Set.mem_ofPred_eq, MvPolynomial.mem_support_iff, Finsupp.degree_eq_sum,
    Nat.cast_sum, sub_eq_iff_eq_add]
  exact forall_comm

theorem degree_lt_degree {m' m : Fin l →₀ ℕ} (h : m' < m) : m'.degree < m.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 (Finsupp.coe_lt_coe.2 h)
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, hi⟩

/-! ### The top degree of the homology -/

section Top

variable {M : G → ℤ}
  {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (G →₀ MvPolynomial (Fin l) (ZMod 2))}
  {δ₀ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- If no proper divisor of `U^m` occurs in `c`, the part of `δ c` at `U^m` is the image of the
part of `c` at `U^m` under the differential `δ₀` with all variables set to zero. -/
theorem monomialPart_differential
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    {m : Fin l →₀ ℕ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hc : ∀ m' < m, monomialPart G m' c = 0) :
    monomialPart G m (δ c) = δ₀ (monomialPart G m c) := by
  classical
  have e₁ : δ c = ∑ x ∈ c.support, c x • δ (Finsupp.single x 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have e₂ : monomialPart G m c =
      ∑ x ∈ c.support, coeff m (c x) • Finsupp.single x (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [monomialPart, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  ext y
  rw [monomialPart_apply, e₁, e₂, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    coeff_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, coeff_mul, map_smul, Finsupp.smul_apply, ← h₀, smul_eq_mul,
    Finset.sum_eq_single (m, 0)]
  · rfl
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    simp only at hij ⊢
    have hi : i < m := by
      refine lt_of_le_of_ne (hij ▸ le_self_add) ?_
      rintro rfl
      exact hne (by rw [Prod.mk.injEq]; exact ⟨rfl, by simpa using hij⟩)
    have := DFunLike.congr_fun (hc i hi) x
    rw [monomialPart_apply, Finsupp.zero_apply] at this
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) h

/-- Suppose that above the grading `t` every cycle of the complex with all variables set to zero is
a boundary.  Then a cycle of grading `e` of the free complex whose monomials have degree at least
`p` is the boundary of a chain with the same property, if `t < e + 2 p`. -/
theorem exists_differential_eq
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hδ : ∀ c, δ (δ c) = 0)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) {t : ℤ}
    (ht : ∀ e, t < e → ∀ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}, δ₀ c = 0 →
      ∃ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 1}, δ₀ b = c)
    {B : ℤ} (hB : ∀ x, M x ≤ B) (e : ℤ) (N p : ℕ) (hN : B - e - 2 * p < N) (hp : t < e + 2 * p)
    (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) (hc : c ∈ maslovPiece M e) (hδc : δ c = 0)
    (hcp : ∀ m : Fin l →₀ ℕ, m.degree < p → monomialPart G m c = 0) :
    ∃ b ∈ maslovPiece M (e + 1), δ b = c ∧
      ∀ m : Fin l →₀ ℕ, m.degree < p → monomialPart G m b = 0 := by
  classical
  induction N generalizing p c with
  | zero =>
    have hc0 : c = 0 := by
      rw [mem_maslovPiece_iff_monomialPart] at hc
      ext x m
      rw [← monomialPart_apply, Finsupp.zero_apply, coeff_zero]
      by_cases hm : m.degree < p
      · rw [hcp m hm, Finsupp.zero_apply]
      · by_contra hne
        have h1 : M x = e + 2 * (m.degree : ℤ) :=
          (Finsupp.mem_supported _ _).1 (hc m) (Finsupp.mem_support_iff.2 hne)
        have h2 := hB x
        have h3 : (p : ℤ) ≤ m.degree := by exact_mod_cast not_lt.1 hm
        push_cast at hN
        linarith
    exact ⟨0, AddSubgroup.zero_mem _, by rw [map_zero, hc0], fun m _ => map_zero _⟩
  | succ N ih =>
    have hlow : ∀ m : Fin l →₀ ℕ, m.degree = p →
        ∃ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 2 * p + 1},
          δ₀ b = monomialPart G m c := by
      intro m hm
      refine ht (e + 2 * p) hp _ ?_ ?_
      · have := (mem_maslovPiece_iff_monomialPart M e c).1 hc m
        rwa [hm] at this
      · rw [← monomialPart_differential h₀ fun m' hm' => hcp m' (hm ▸ degree_lt_degree hm'), hδc,
          map_zero]
    choose! f hf hfδ using hlow
    let b₀ : G →₀ MvPolynomial (Fin l) (ZMod 2) :=
      ∑ m ∈ Finset.finsuppAntidiag Finset.univ p, Finsupp.mapRange.linearMap (monomial m) (f m)
    have hb₀ : ∀ m, monomialPart G m b₀ = if m.degree = p then f m else 0 := by
      intro m
      ext x
      simp only [monomialPart_apply, b₀, Finsupp.finsetSum_apply, coeff_sum,
        Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
        Finsupp.degree_eq_sum]
      split_ifs <;> rfl
    have hb₀M : b₀ ∈ maslovPiece M (e + 1) := by
      rw [mem_maslovPiece_iff_monomialPart]
      intro m
      rw [hb₀]
      split_ifs with hm
      · have := hf m hm
        rw [← hm] at this
        rwa [add_right_comm]
      · exact Submodule.zero_mem _
    have hb₀p : ∀ m : Fin l →₀ ℕ, m.degree < p → monomialPart G m b₀ = 0 := fun m hm => by
      rw [hb₀, if_neg hm.ne]
    obtain ⟨b₁, hb₁M, hb₁, hb₁p⟩ := ih (p + 1) (by push_cast at hN ⊢; linarith)
      (by push_cast; linarith) (c - δ b₀)
      (AddSubgroup.sub_mem _ hc (by simpa using hM _ _ hb₀M))
      (by rw [map_sub, hδc, hδ, sub_zero]) (fun m hm => by
        rw [map_sub, monomialPart_differential h₀ fun m' hm' =>
          hb₀p m' ((degree_lt_degree hm').trans_le (Nat.lt_succ_iff.1 hm)), hb₀]
        split_ifs with h
        · rw [hfδ m h, sub_self]
        · rw [map_zero, sub_zero, hcp m (lt_of_le_of_ne (Nat.lt_succ_iff.1 hm) h)])
    exact ⟨b₁ + b₀, AddSubgroup.add_mem _ hb₁M hb₀M, by rw [map_add, hb₁, sub_add_cancel],
      fun m hm => by rw [map_add, hb₁p m (hm.trans (Nat.lt_succ_self p)), hb₀p m hm, add_zero]⟩

/-- The differential with all variables set to zero lowers the grading by one. -/
theorem grading_eq_sub_one
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) {x y : G}
    (h : δ₀ (Finsupp.single x 1) y ≠ 0) : M y = M x - 1 := by
  have hx : (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈ maslovPiece M (M x) :=
    AddSubgroup.subset_closure ⟨x, 0, by simp, by rw [monomial_zero', C_1]⟩
  have := MinusLaws.mem_maslovPiece_iff.1 (hM _ _ hx) y 0
    (MvPolynomial.mem_support_iff.2 (by rwa [← constantCoeff_eq, h₀]))
  simpa using this

/-- With all variables set to zero, a boundary of grading `t` is the boundary of a chain of grading
`t + 1`. -/
theorem exists_supported_differential_eq
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) {t : ℤ} (b : G →₀ ZMod 2)
    (hb : δ₀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = t}) :
    ∃ b' ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = t + 1}, δ₀ b' = δ₀ b := by
  classical
  have key : ∀ (c : G →₀ ZMod 2) (y : G), (∀ x ∈ c.support, M y ≠ M x - 1) → δ₀ c y = 0 := by
    intro c y hc
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← mul_one (c x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]
    by_contra hne
    exact hc x hx (grading_eq_sub_one h₀ hM (right_ne_zero_of_smul hne))
  refine ⟨b.filter fun x => M x = t + 1, fun x hx => ?_, ?_⟩
  · by_contra hne
    exact Finsupp.mem_support_iff.1 hx (Finsupp.filter_apply_neg _ _ hne)
  · ext y
    by_cases hy : M y = t
    · conv_rhs =>
        rw [← Finsupp.filter_add_filter_not b fun x => M x = t + 1, map_add, Finsupp.add_apply]
      rw [key (b.filter fun x => ¬ M x = t + 1) y, add_zero]
      intro x hx h
      rw [Finsupp.support_filter, Finset.mem_filter] at hx
      exact hx.2 (by linarith)
    · rw [key _ y fun x hx h => ?_]
      · by_contra hne
        exact hy ((Finsupp.mem_supported _ _).1 hb (Finsupp.mem_support_iff.2 (Ne.symm hne)))
      · rw [Finsupp.support_filter, Finset.mem_filter] at hx
        exact hy (by linarith [hx.2])

/-- A free complex over `F₂[U_1, …, U_l]` on finitely many graded generators, every variable having
grading `-2`, has the same top degree of homology as the complex with all variables set to zero: if
`t` is the largest grading in which the latter has homology, the free complex has its top class in
grading `0` exactly when `t = 0`. -/
theorem topClass_iff_eq_zero [Finite G]
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hδ : ∀ c, δ (δ c) = 0)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) {t : ℤ}
    (ht : ∀ e, t < e → ∀ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}, δ₀ c = 0 →
      ∃ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 1}, δ₀ b = c)
    (ht' : ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = t}, δ₀ c = 0 ∧
      ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = t + 1}, δ₀ b ≠ c) :
    ((∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ) ∧
      ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) ↔ t = 0 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, M x ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  have hN : ∀ z : ℤ, ∃ N : ℕ, z < N :=
    fun z => ⟨z.toNat + 1, by push_cast; linarith [Int.self_le_toNat z]⟩
  have h1 : ∀ e, t < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ := by
    intro e he c hc hδc
    obtain ⟨N, hN⟩ := hN (B - e - 2 * (0 : ℕ))
    obtain ⟨b, -, hb, -⟩ := exists_differential_eq h₀ hδ hM ht hB e N 0 hN (by simpa using he) c hc
      hδc fun m hm => absurd hm (Nat.not_lt_zero _)
    exact ⟨b, hb⟩
  have h2 : ∃ c ∈ maslovPiece M t, δ c = 0 ∧ c ∉ LinearMap.range δ := by
    obtain ⟨c₀, hc₀, hδc₀, hne⟩ := ht'
    let c₁ : G →₀ MvPolynomial (Fin l) (ZMod 2) := Finsupp.mapRange.linearMap (monomial 0) c₀
    have hc₁ : ∀ m, monomialPart G m c₁ = if m = 0 then c₀ else 0 := by
      intro m
      ext x
      simp only [monomialPart_apply, c₁, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        coeff_monomial, eq_comm (a := (0 : Fin l →₀ ℕ))]
      split_ifs <;> rfl
    have hc₁M : c₁ ∈ maslovPiece M t := by
      rw [mem_maslovPiece_iff_monomialPart]
      intro m
      rw [hc₁]
      split_ifs with hm
      · simpa [hm] using hc₀
      · exact Submodule.zero_mem _
    have hzero : ∀ c : G →₀ MvPolynomial (Fin l) (ZMod 2),
        monomialPart G 0 (δ c) = δ₀ (monomialPart G 0 c) := fun c =>
      monomialPart_differential h₀ fun m hm => absurd hm (not_lt_bot (a := m))
    obtain ⟨N, hN⟩ := hN (B - (t - 1) - 2 * (1 : ℕ))
    obtain ⟨b, hbM, hb, hb0⟩ := exists_differential_eq h₀ hδ hM ht hB (t - 1) N 1 hN
      (by push_cast; linarith) (δ c₁) (hM _ _ hc₁M) (hδ _) (fun m hm => by
        have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).1 (Nat.lt_one_iff.1 hm)
        rw [hm0, hzero, hc₁, if_pos rfl, hδc₀])
    refine ⟨c₁ - b, AddSubgroup.sub_mem _ hc₁M (by simpa using hbM), by
      rw [map_sub, hb, sub_self], ?_⟩
    rintro ⟨a, ha⟩
    have h3 : δ₀ (monomialPart G 0 a) = c₀ := by
      rw [← hzero, ha, map_sub, hc₁, if_pos rfl, hb0 0 (by simp), sub_zero]
    obtain ⟨a', ha', h4⟩ := exists_supported_differential_eq h₀ hM (t := t) (monomialPart G 0 a)
      (by rwa [h3])
    exact hne a' ha' (h4.trans h3)
  constructor
  · rintro ⟨⟨c, hc, hδc, hcr⟩, h3⟩
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => hcr (h1 0 h c hc hδc))
    obtain ⟨c', hc', hδc', hcr'⟩ := h2
    exact hcr' (h3 t h c' hc' hδc')
  · rintro rfl
    exact ⟨h2, h1⟩

end Top

/-! ### The homology of the torus -/

section Torus

variable {M : G → ℤ} {δ₀ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- The homology vanishes in grading `e` exactly when every cycle of this grading is the boundary
of a chain of grading `e + 1`. -/
theorem subsingleton_bigradedHomology_iff {e : ℤ} :
    Subsingleton (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0) ↔
      ∀ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}, δ₀ c = 0 →
        ∃ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e + 1}, δ₀ b = c := by
  have h : ∀ (e : ℤ) (c : G →₀ ZMod 2), c ∈ bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) e 0 ↔
      c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e} := fun e c => by simp [bigradedPiece]
  rw [bigradedHomology, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.subtype_apply, Subtype.forall,
    Submodule.mem_inf, h, LinearMap.mem_ker, and_imp]

/-- The homology of the complex over the field with two elements with the basis `G`, the
differential `δ₀` and the grading `M` is that of the torus of dimension `n`, lowered by `s`: in the
grading `m - s` it is `H_m(T^n; F₂)`, for every `m`, and below `-s` it vanishes. -/
def HasTorusHomology (δ₀ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) (n : ℕ) (s : ℤ) :
    Prop :=
  (∀ m : ℕ, Nonempty (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) (m - s) 0 ≃ₗ[ZMod 2]
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin n → Circle)))) ∧
    ∀ e < -s, Subsingleton (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) e 0)

/-- If the complex with all variables set to zero has the homology of the torus of dimension `n`,
lowered by `s`, then the free complex has its top class in grading `0` exactly when `s = n`. -/
theorem topClass_iff_eq [Finite G]
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h₀ : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) = δ₀ (Finsupp.single x 1) y)
    (hδ : ∀ c, δ (δ c) = 0)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) {n : ℕ} {s : ℤ}
    (hT : HasTorusHomology δ₀ M n s) :
    ((∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ) ∧
      ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) ↔ s = n := by
  have hn : Nontrivial (bigradedHomology δ₀ M (fun _ => (0 : Fin 0 → ℚ)) (n - s) 0) := by
    obtain ⟨f⟩ := hT.1 n
    have := Module.nontrivial_of_finrank_pos (R := ZMod 2) (one_pos.trans_eq
      ((FloerAnalysis.INV.finite_torusHomology_and_finrank_eq n n).2.trans n.choose_self).symm)
    exact f.toEquiv.nontrivial
  rw [topClass_iff_eq_zero h₀ hδ hM (t := n - s), sub_eq_zero, eq_comm]
  · intro e he
    rw [← subsingleton_bigradedHomology_iff]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := e + s) (by linarith [Int.natCast_nonneg n])
    obtain ⟨f⟩ := hT.1 m
    have hfin := (FloerAnalysis.INV.finite_torusHomology_and_finrank_eq n m).1
    have := (Module.finrank_zero_iff (R := ZMod 2)).1
      ((FloerAnalysis.INV.finite_torusHomology_and_finrank_eq n m).2.trans
        (Nat.choose_eq_zero_of_lt (by exact_mod_cast (show (n : ℤ) < m by linarith))))
    have h := f.toEquiv.subsingleton
    rwa [← hm, add_sub_cancel_right] at h
  · by_contra hne
    push Not at hne
    exact not_subsingleton _ (subsingleton_bigradedHomology_iff.2 hne)

end Torus

/-! ### The gradings of a Heegaard Floer complex -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n r : ℕ} (a b : Fin d → Set S) (w z : Fin (n + 1) → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The differential `∂⁻` lowers the Maslov grading by one. -/
theorem minusDifferential_mem_maslovPiece [Finite ↥(torus a ∩ torus b)]
    {M : ↥(torus a ∩ torus b) → ℤ}
    (hM : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
      (nw : Fin (n + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
    (e : ℤ) (c : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin (n + 1)) (ZMod 2))
    (hc : c ∈ maslovPiece M e) : minusDifferential a b w J c ∈ maslovPiece M (e - 1) := by
  rw [MinusLaws.mem_maslovPiece_iff] at hc ⊢
  intro y m hm
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map _ hm
  have h3 := MvPolynomial.mem_support_iff.1 h₂
  rw [Link.coeff_minusDifferential_apply hM] at h3
  obtain ⟨φ, hφ, ⟨-, hφ'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h3
  have h4 := hM x y φ 1 (fun i => (m₂ i : ℤ)) hφ fun i => (hφ' i _).2 rfl
  have h5 := hc x m₁ h₁
  simp only [maslovDifference] at h4
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  linarith

/-- **The absolute Maslov grading.**  Let the curves `a`, `b` with the `n + 1` basepoints `w_i`, for
the path `J` of almost complex structures, have finitely many generators and `∂⁻ ∘ ∂⁻ = 0`; and let
the homology of the complex with every `U_i` set to zero, which counts the disks that miss every
`w_i`, be that of the torus `T^n` up to a shift of the Maslov grading.  By Ozsváth and Szabó this is
so for an admissible diagram of the three-sphere and a generic `J`.

Then `HeegaardFloer.IsGrading`, which fixes the constant of the Maslov grading by asking that the
homology of `CF⁻` has its top class in grading `0`, is unchanged when this clause is replaced by the
normalisation of Manolescu, Ozsváth and Sarkar: with every `U_i` set to zero, the homology in
grading `e` is `H_{e + n}(T^n; F₂)`. -/
theorem isGrading_iff_hasTorusHomology [Finite ↥(torus a ∩ torus b)]
    (hδ : ∀ c, minusDifferential a b w J (minusDifferential a b w J c) = 0)
    {comp : Fin (n + 1) → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
    (hT : ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M n s) :
    IsGrading a b w z J comp M A ↔
      (∀ (x y : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw : Fin (n + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) ∧
      (∀ (x y : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin r)
        (nw nz : Fin (n + 1) → ℤ),
        (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
          A x j - A y j = alexanderDifference comp nw nz j) ∧
      HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M n n ∧
      ∀ s : Fin r → ℚ,
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
            (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s) =
          ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
            (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e
              (alexanderReflection comp s)) := by
  obtain ⟨s, hT⟩ := hT
  refine and_congr_right fun hM => and_congr_right fun _ => ?_
  rw [← and_assoc]
  refine and_congr_left fun _ => ?_
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  have key := fun {s} => topClass_iff_eq (n := n) (s := s)
    (fun x y => (Link.constantCoeff_minusDifferential_apply hM x y).trans
      (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (w := w) x y).symm) hδ
    (minusDifferential_mem_maslovPiece a b w J hM)
  refine (key hT).trans ⟨?_, fun h => (key hT).1 ((key h).2 rfl)⟩
  rintro rfl
  exact hT

end HeegaardFloer.MaslovNormalisation
