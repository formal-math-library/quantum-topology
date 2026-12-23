import Canon.Lemmas.KhovanovRozansky.CirclesInside
import Canon.Lemmas.KhovanovRozansky.ForgetBijective
import Mathlib.Data.Finset.Finsupp

/-!
# Chains expanded in the marks of circles with one mark

A component without crossings that has one mark `x` contributes to the complex of a marked link
diagram the factorization of the arc from `x` to itself, whose cohomology is spanned by
`1, x, …, xⁿ⁻¹` times the odd generator.  The coefficients of these powers are chain maps, and up to
what is erased with the marks each chain is the sum of the powers times its coefficients.

## Main results

* `KhovanovRozansky.LinkMarking.circleCoeff`: the coefficients of the powers of such marks.
* `KhovanovRozansky.LinkMarking.IsCycle.circleCoeff`: those of a cycle are cycles.
* `KhovanovRozansky.LinkMarking.forget_eq_sum_circleCoeff`: the expansion of a chain.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

section Polynomials

variable {σ : Type} (U : Finset σ) (κ : σ →₀ ℕ)

open Classical in
/-- The coefficient of a monomial in some variables, a polynomial in the others. -/
def partialCoeff : MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial σ ℚ :=
  (basisMonomials σ ℚ).constr ℚ fun b =>
    if b.filter (· ∈ U) = κ then monomial (b.filter (· ∉ U)) 1 else 0

open Classical in
/-- The coefficient in a monomial. -/
theorem partialCoeff_monomial (b : σ →₀ ℕ) (r : ℚ) : partialCoeff U κ (monomial b r) =
    if b.filter (· ∈ U) = κ then monomial (b.filter (· ∉ U)) r else 0 := by
  have h := (basisMonomials σ ℚ).constr_basis ℚ (fun b : σ →₀ ℕ =>
    if b.filter (· ∈ U) = κ then (monomial (b.filter (· ∉ U)) (1 : ℚ) : MvPolynomial σ ℚ) else 0) b
  rw [show (monomial b r : MvPolynomial σ ℚ) = r • basisMonomials σ ℚ b by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine (congrArg (r • ·) h).trans ?_
  split_ifs
  · rw [smul_monomial, smul_eq_mul, mul_one]
  · rw [smul_zero]

/-- Multiplication by a polynomial in the other variables. -/
theorem partialCoeff_mul {q : MvPolynomial σ ℚ} (hq : q ∈ supported ℚ (U : Set σ)ᶜ)
    (p : MvPolynomial σ ℚ) : partialCoeff U κ (q * p) = q * partialCoeff U κ p := by
  classical
  induction hq using Algebra.adjoin_induction generalizing p with
  | mem q hq =>
    obtain ⟨x, hx, rfl⟩ := hq
    have hx' : x ∉ U := by simpa using hx
    induction p using MvPolynomial.induction_on' with
    | monomial b r =>
      rw [X, monomial_mul, one_mul, partialCoeff_monomial, partialCoeff_monomial,
        Finsupp.filter_add, Finsupp.filter_add, Finsupp.filter_single_of_neg (· ∈ U) hx',
        Finsupp.filter_single_of_pos (· ∉ U) hx', zero_add]
      split_ifs
      · rw [monomial_mul, one_mul]
      · rw [mul_zero]
    | add p p' hp hp' => rw [mul_add, map_add, map_add, hp, hp', mul_add]
  | algebraMap r => rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add q q' _ _ hq hq' => rw [add_mul, add_mul, map_add, hq, hq']
  | mul q q' _ _ hq hq' => rw [mul_assoc, mul_assoc, hq, hq']

/-- The coefficients are polynomials in the other variables. -/
theorem partialCoeff_mem_supported (p : MvPolynomial σ ℚ) :
    partialCoeff U κ p ∈ supported ℚ (U : Set σ)ᶜ := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [partialCoeff_monomial]
    split_ifs
    · by_cases hr : r = 0
      · rw [hr, map_zero]
        exact zero_mem _
      · rw [mem_supported, vars_monomial hr, Finsupp.support_filter]
        exact fun x hx => (Finset.mem_filter.1 hx).2
    · exact zero_mem _
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'

/-- The coefficient vanishes on multiples of a higher power. -/
theorem partialCoeff_X_pow_mul {x : σ} {n : ℕ} (hx : x ∈ U) (hn : κ x < n) (p : MvPolynomial σ ℚ) :
    partialCoeff U κ (X x ^ n * p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [X_pow_eq_monomial, monomial_mul, partialCoeff_monomial, if_neg]
    rintro rfl
    rw [Finsupp.filter_apply_pos _ _ hx] at hn
    simp at hn
  | add p p' hp hp' => rw [mul_add, map_add, hp, hp', add_zero]

open Classical in
/-- The coefficients of a coefficient. -/
theorem coeff_partialCoeff (p : MvPolynomial σ ℚ) (b : σ →₀ ℕ) : coeff b (partialCoeff U κ p) =
    if κ.filter (· ∈ U) = κ ∧ b.filter (· ∈ U) = 0 then coeff (b + κ) p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial b' r =>
    have hb' : b'.filter (· ∈ U) + b'.filter (· ∉ U) = b' :=
      Finsupp.filter_add_filter_not b' (· ∈ U)
    rw [partialCoeff_monomial]
    by_cases h₁ : b'.filter (· ∈ U) = κ
    · rw [if_pos h₁, coeff_monomial, coeff_monomial]
      by_cases h₂ : b'.filter (· ∉ U) = b
      · rw [if_pos h₂, if_pos, if_pos (by rw [← hb', h₁, h₂, add_comm])]
        refine ⟨?_, ?_⟩
        · rw [← h₁]
          ext x
          by_cases hx : x ∈ U <;> simp [hx]
        · rw [← h₂]
          ext x
          by_cases hx : x ∈ U <;> simp [hx]
      · rw [if_neg h₂, if_neg (c := b' = b + κ) fun e => h₂ ?_, ite_self]
        rw [← hb', h₁, add_comm] at e
        exact add_right_cancel e
    · rw [if_neg h₁, coeff_zero, coeff_monomial]
      split_ifs with h h₂
      · refine absurd ?_ h₁
        rw [h₂, Finsupp.filter_add, h.2, h.1, zero_add]
      · rfl
      · rfl
  | add p p' hp hp' =>
    rw [map_add, coeff_add, hp, hp', coeff_add]
    split_ifs
    exacts [rfl, add_zero 0]

open Classical in
/-- The powers smaller than `n` times the coefficients give the part where all exponents are
smaller than `n`. -/
theorem sum_monomial_mul_partialCoeff (n : ℕ) (b : σ →₀ ℕ) (r : ℚ) :
    ∑ κ ∈ U.finsupp fun _ => Finset.range n, monomial κ 1 * partialCoeff U κ (monomial b r) =
      if ∀ x ∈ U, b x < n then monomial b r else 0 := by
  have hsum : ∀ κ : σ →₀ ℕ, monomial κ 1 * partialCoeff U κ (monomial b r) =
      if b.filter (· ∈ U) = κ then monomial b r else 0 := fun κ => by
    rw [partialCoeff_monomial]
    by_cases h : b.filter (· ∈ U) = κ
    · rw [if_pos h, if_pos h, monomial_mul, one_mul, ← h, Finsupp.filter_add_filter_not]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun κ _ => hsum κ, Finset.sum_ite_eq]
  refine if_congr (Finset.mem_finsupp_iff.trans ⟨fun h x hx => ?_, fun h => ⟨fun x hx => ?_,
    fun x hx => ?_⟩⟩) rfl rfl
  · have := h.2 x hx
    rwa [Finsupp.filter_apply_pos _ _ hx, Finset.mem_range] at this
  · rw [Finsupp.support_filter] at hx
    exact (Finset.mem_filter.1 hx).2
  · rw [Finsupp.filter_apply_pos _ _ hx, Finset.mem_range]
    exact h x hx

/-- The maps of a crossing at four marks are those at four variables, renamed. -/
theorem rename_chiBlocks {ι : Type} (n : ℕ) (f : Fin 4 → ι) (b : Bool) (c a : Fin 2 ⊕ Fin 2) :
    rename f (chiBlocks n b (0 : Fin 4) 1 2 3 c a) =
      chiBlocks n b (f 0) (f 1) (f 2) (f 3) c a := by
  let φ := (rename f : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
  have h₀ := map_chiZeroMatrices φ n (X 0) (X 1) (X 2) (X 3) 0
  have h₁ := map_chiOneMatrices φ n (X 0) (X 1) (X 2) (X 3) 0
  simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at h₀ h₁
  rcases c with c | c <;> rcases a with a | a <;> cases b <;>
    simp [chiBlocks, h₀, h₁]

/-- A renamed polynomial is one in the new names. -/
theorem rename_mem_supported {ι τ : Type} {f : ι → τ} {S : Set τ} (h : ∀ i, f i ∈ S)
    (p : MvPolynomial ι ℚ) : rename f p ∈ supported ℚ S := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename f p)).trans fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact h i

end Polynomials

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {n : ℕ}

/-- The entries of the matrix of a factor are polynomials in the marks at its ends. -/
theorem dEntry_mem_supported {r : m.Position} {S : Set m.MarkVar} (hS : ∀ x ∈ m.ends r, x ∈ S)
    (b a : FactorGen n (m.kind r)) : m.dEntry n r b a ∈ supported ℚ S := by
  obtain ⟨κ, _, f, ε, A, hf, -, hA, -⟩ := m.exists_matrix_of_ends n r
  rw [← hA]
  exact rename_mem_supported (fun k => hS _ ((hf _).2 ⟨k, rfl⟩)) _

/-- The entries of the map of a factor to the next term are polynomials in the marks at its
ends. -/
theorem eEntry_mem_supported {r : m.Position} {S : Set m.MarkVar} (hS : ∀ x ∈ m.ends r, x ∈ S)
    (b a : FactorGen n (m.kind r)) : m.eEntry n r b a ∈ supported ℚ S := by
  rcases r with c | r
  · set i := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    have key : ∀ s (b a : Fin 2 ⊕ Fin 2),
        chiBlocks n s i.1 i.2.1 i.2.2.1 i.2.2.2 b a ∈ supported ℚ S := fun s b a => by
      have h := rename_chiBlocks n ![i.1, i.2.1, i.2.2.1, i.2.2.2] s b a
      refine h ▸ rename_mem_supported (fun k => hS _ ?_) _
      show _ ∈ [i.1, i.2.1, i.2.2.1, i.2.2.2]
      fin_cases k <;> simp
    show (if _ then chiBlocks n _ i.1 i.2.1 i.2.2.1 i.2.2.2 _ _ else 0) ∈ supported ℚ S
    split_ifs
    exacts [key _ _ _, zero_mem _]
  · exact zero_mem _

/-- The basis element has the odd generator on the arcs that start at some marks. -/
def IsOddOn (U : Finset m.MarkVar) (γ : m.Index n) : Prop :=
  ∀ a, (m.linkArcs.get a).1 ∈ U → γ (.inr (.inl a)) = (1 : Fin 2)

open Classical in
/-- The coefficient of a monomial in the marks of some circles with one mark. -/
def circleCoeff (U : Finset m.MarkVar) (κ : m.MarkVar →₀ ℕ) : m.Chain n →ₗ[ℚ] m.Chain n :=
  Finsupp.lsum ℚ fun γ => if IsOddOn U γ then Finsupp.lsingle γ ∘ₗ partialCoeff U κ else 0

open Classical in
/-- The coordinates of the coefficient of a monomial. -/
theorem circleCoeff_apply (U : Finset m.MarkVar) (κ : m.MarkVar →₀ ℕ) (v : m.Chain n)
    (γ : m.Index n) :
    circleCoeff U κ v γ = if IsOddOn U γ then partialCoeff U κ (v γ) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, map_add]
    split_ifs
    exacts [rfl, add_zero 0]
  | single δ p =>
    rw [circleCoeff, Finsupp.lsum_single]
    by_cases h : γ = δ
    · subst h
      split_ifs <;> simp
    · rw [Finsupp.single_eq_of_ne h, map_zero, ite_self]
      split_ifs
      · exact Finsupp.single_eq_of_ne h
      · rfl

variable {U : Finset m.MarkVar}
  (hU : ∀ x ∈ U, ∀ r, x ∈ m.ends r → ∃ a, r = .inr (.inl a) ∧ m.linkArcs.get a = (x, x))

include hU in
/-- The coefficients commute with a map given by matrices of the factors, if these do not involve
the marks `U` except on the arcs there. -/
theorem circleCoeff_comm {F : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n}
    {M : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
      MvPolynomial m.MarkVar ℚ} {σ : m.Position → m.Index n → ℤ}
    (hF : ∀ v γ, F v γ = ∑ r, σ r γ • ∑ h ∈ genFinset n (m.kind r), M r (γ r) h *
      v (open Classical in Function.update γ r h))
    (hM : ∀ r, (∀ x ∈ m.ends r, x ∉ U) → ∀ b a, M r b a ∈ supported ℚ (U : Set m.MarkVar)ᶜ)
    {κ : m.MarkVar →₀ ℕ}
    (hκ : ∀ a, (m.linkArcs.get a).1 ∈ U → (∀ i : Fin 2, M (.inr (.inl a)) i (1 : Fin 2) = 0) ∧
      ∀ p, partialCoeff U κ (M (.inr (.inl a)) (1 : Fin 2) (0 : Fin 2) * p) = 0) (v : m.Chain n) :
    F (circleCoeff U κ v) = circleCoeff U κ (F v) := by
  classical
  ext1 γ
  rw [hF, circleCoeff_apply, hF]
  have hne : ∀ {r : m.Position} {a : Fin m.linkArcs.length}, (∀ x ∈ m.ends r, x ∉ U) →
      (m.linkArcs.get a).1 ∈ U → (.inr (.inl a) : m.Position) ≠ r := by
    rintro r a hr ha rfl
    exact hr _ (List.mem_cons_self ..) ha
  split_ifs with h
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, map_sum]
    refine congrArg _ ?_
    by_cases hr : ∀ x ∈ m.ends r, x ∉ U
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [partialCoeff_mul U κ (hM r hr _ _), circleCoeff_apply, if_pos]
      intro a ha
      rw [Function.update_of_ne (hne hr ha), h a ha]
    · push Not at hr
      obtain ⟨x, hx, hxU⟩ := hr
      obtain ⟨a, rfl, ha⟩ := hU x hxU r hx
      have haU : (m.linkArcs.get a).1 ∈ U := by rw [ha]; exact hxU
      obtain ⟨h₁, h₂⟩ := hκ a haU
      rw [h a haU]
      show ∑ g ∈ (Finset.univ : Finset (Fin 2)), _ = ∑ g ∈ (Finset.univ : Finset (Fin 2)), _
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      erw [h₁ 1, h₂]
      rw [zero_mul, zero_mul, map_zero, add_zero, add_zero, circleCoeff_apply, if_neg, mul_zero]
      intro h'
      have := h' a haU
      rw [Function.update_self] at this
      exact absurd this (show (0 : Fin 2) ≠ 1 by decide)
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_eq_zero fun g _ => ?_, smul_zero]
    rw [circleCoeff_apply]
    split_ifs with h'
    · simp only [IsOddOn, not_forall] at h
      obtain ⟨a, ha, hγ⟩ := h
      have e := h' a ha
      by_cases hr : (.inr (.inl a) : m.Position) = r
      · subst hr
        rw [Function.update_self] at e
        rw [e]
        rw [(hκ a ha).1, zero_mul]
      · rw [Function.update_of_ne hr] at e
        exact absurd e hγ
    · exact mul_zero _

include hU in
/-- An arc that starts at such a mark ends there. -/
theorem get_eq_of_mem {a : Fin m.linkArcs.length} (ha : (m.linkArcs.get a).1 ∈ U) :
    (m.linkArcs.get a).1 = (m.linkArcs.get a).2 := by
  obtain ⟨a', h, h'⟩ := hU _ ha (.inr (.inl a)) (List.mem_cons_self ..)
  obtain rfl : a = a' := by simpa using h
  rw [h']

include hU in
/-- The coefficients of small powers commute with the differential of the factorizations. -/
theorem circleCoeff_factorDifferential {κ : m.MarkVar →₀ ℕ} (hκ : ∀ x ∈ U, κ x < n)
    (v : m.Chain n) :
    m.factorDifferential n (circleCoeff U κ v) = circleCoeff U κ (m.factorDifferential n v) := by
  refine circleCoeff_comm hU (m.factorDifferential_apply n)
    (fun r hr => m.dEntry_mem_supported hr) (fun a ha => ⟨fun i => ?_, fun p => ?_⟩) v
  · exact CirclesInside.dEntry_circle (get_eq_of_mem hU ha) i
  · show partialCoeff U κ (arcPoly n (MvPolynomial.X (m.linkArcs.get a).2)
      (MvPolynomial.X (m.linkArcs.get a).1) * p) = 0
    rw [← get_eq_of_mem hU ha, arcPoly_diagonal, mul_assoc, ← nsmul_eq_mul, map_nsmul,
      partialCoeff_X_pow_mul U κ ha (hκ _ ha), smul_zero]

include hU in
/-- The coefficients commute with the differential of the complex. -/
theorem circleCoeff_edgeDifferential (κ : m.MarkVar →₀ ℕ) (v : m.Chain n) :
    m.edgeDifferential n (circleCoeff U κ v) = circleCoeff U κ (m.edgeDifferential n v) :=
  circleCoeff_comm hU (m.edgeDifferential_apply n) (fun _ hr => m.eEntry_mem_supported hr)
    (fun _ _ => ⟨fun _ => rfl, fun p => (congrArg _ (zero_mul p)).trans (map_zero _)⟩) v

/-- The coefficient of a monomial has smaller internal degree. -/
theorem HasTridegree.circleCoeff {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (hv : m.HasTridegree n ε i j v) (κ : m.MarkVar →₀ ℕ) :
    m.HasTridegree n ε i (j - 2 * (κ.degree : ℕ)) (LinkMarking.circleCoeff U κ v) := by
  classical
  intro γ b hb
  rw [mem_support_iff, circleCoeff_apply] at hb
  split_ifs at hb with h
  · rw [coeff_partialCoeff] at hb
    split_ifs at hb
    · obtain ⟨h₁, h₂, h₃⟩ := hv γ (b + κ) (mem_support_iff.2 hb)
      refine ⟨h₁, h₂, ?_⟩
      rw [← h₃, map_add]
      push_cast
      ring
    · exact absurd rfl hb
  · exact absurd (coeff_zero b) hb

include hU in
/-- The coefficients of a cycle are cycles. -/
theorem IsCycle.circleCoeff {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (hv : m.IsCycle n ε i j v)
    {κ : m.MarkVar →₀ ℕ} (hκ : ∀ x ∈ U, κ x < n) :
    m.IsCycle n ε i (j - 2 * (κ.degree : ℕ)) (LinkMarking.circleCoeff U κ v) := by
  obtain ⟨h, hd, u, hu⟩ := hv
  refine ⟨h.circleCoeff κ, ?_, LinkMarking.circleCoeff U κ u, ?_⟩
  · rw [circleCoeff_factorDifferential hU hκ, hd, map_zero]
  · rw [circleCoeff_factorDifferential hU hκ, hu, circleCoeff_edgeDifferential hU]

include hU in
/-- An arc that starts at such a mark closes a component without crossings. -/
theorem isClosingArc_of_mem {a : Fin m.linkArcs.length} (ha : (m.linkArcs.get a).1 ∈ U) :
    m.IsClosingArc a := by
  by_contra h
  have := (arc_next h).2
  rw [get_eq_of_mem hU ha] at this
  omega

include hU in
/-- Such a mark becomes the variable of a component without crossings. -/
theorem collapse_of_mem {x : m.MarkVar} (hx : x ∈ U) :
    ∃ l, m.collapse (MvPolynomial.X x) = MvPolynomial.X l := by
  obtain ⟨r, hr⟩ := m.exists_mem_ends x
  obtain ⟨a, rfl, ha⟩ := hU x hx r hr
  obtain ⟨l, first, last, -, -, h⟩ := isClosingArc_of_mem hU (a := a) (by rw [ha]; exact hx)
  refine ⟨l, ?_⟩
  rw [show x = m.loopMark _ l last from congrArg Prod.fst (ha.symm.trans h)]
  simp [collapse, Marking.loopMark]

include hU in
/-- When the marks are erased, a chain is the sum of the powers of the marks of the circles times
its coefficients. -/
theorem forget_eq_sum_circleCoeff (hm : ∀ l, 0 < m.loopMarks l) (v : m.Chain n) :
    m.forget n v = ∑ κ ∈ U.finsupp fun _ => Finset.range n,
      m.forget n (monomial κ (1 : ℚ) • circleCoeff U κ v) := by
  classical
  ext1 μ
  rw [Finsupp.finsetSum_apply, forget_apply hm]
  simp only [forget_apply hm, Finsupp.smul_apply, smul_eq_mul]
  have hodd : IsOddOn U (m.survivor n hm μ) := fun a ha => by
    show (if m.IsClosingArc a then 1 else 0 : Fin 2) = 1
    rw [if_pos (isClosingArc_of_mem hU ha)]
  simp only [circleCoeff_apply, if_pos hodd]
  generalize v (m.survivor n hm μ) = p
  induction p using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [← coeff_sum, ← map_sum, sum_monomial_mul_partialCoeff]
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨x, hx, hb⟩ := h
      rw [map_zero, coeff_zero]
      obtain ⟨l, hl⟩ := collapse_of_mem hU hx
      have hle : Finsupp.single x n ≤ b := by
        rwa [Finsupp.single_le_iff]
      rw [← tsub_add_cancel_of_le hle, add_comm, ← one_mul r, ← monomial_mul,
        ← X_pow_eq_monomial, map_mul, map_pow, hl, X_pow_eq_monomial, coeff_monomial_mul', if_neg]
      rw [Finsupp.single_le_iff, not_le]
      exact loopExponent_lt n μ l
  | add p p' hp hp' =>
    simp only [map_add, mul_add, coeff_add, Finset.sum_add_distrib, hp, hp']

end LinkMarking

end KhovanovRozansky
