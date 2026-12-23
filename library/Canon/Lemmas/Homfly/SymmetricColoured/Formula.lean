/-
The formula for the quantum trace of a braid on symmetric powers, uniform in the rank.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.SymmetricColoured.SingularMultiplicity

/-!
# The quantum trace of a braid on symmetric powers, uniformly in the rank

For a braid word on `k` strands, `Homfly.SymColour.colouredSum` is the sum over the decreasing
`l : Fin k → ℕ` of size `k n` of the alternating sum of the weight traces of the word at
`l + δ - δ ∘ σ` times `colourDim` at `l`; it depends on the rank only through `a`.

## Main results

* `Homfly.SymColour.trace_twoRho_mul_eq_colouredSum`: for a module of type `A` whose weight
  traces are those of the monomials and whose singular weights have at most `k` rows, the quantum
  trace is `colouredSum` at `a = v ^ (m + 1)`.
-/

noncomputable section

namespace Homfly.SymColour

open Finset QuantumGroup QuantumGroup.CartanDatum

variable {K : Type*} [Field K] (v : Kˣ)

/-- A vector of integers as a content, negative entries being read as zero. -/
def content {r : ℕ} (c : Fin r → ℤ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range r) (fun i => if h : i < r then (c ⟨i, h⟩).toNat else 0) fun i hi => by
    by_contra h
    exact hi (dif_neg (by simpa using h))

/-- A function on `Fin r` extended by zero. -/
def extendRows {r : ℕ} (l : Fin r → ℕ) (i : ℕ) : ℕ :=
  if h : i < r then l ⟨i, h⟩ else 0

variable {k : ℕ}

/-- The trace of a braid word on the states of content `c`, zero if an entry is negative. -/
def weightTraceInt (n : ℕ) (u : List (Fin (k - 1) × Bool)) {r : ℕ} (c : Fin r → ℤ) : K :=
  if ∀ i, 0 ≤ c i then weightTrace v n u (content c) else 0

/-- The alternating sum of the weight traces at `l + δ - δ ∘ σ` over the permutations of `r`
rows. -/
def alternatingTrace (n : ℕ) (u : List (Fin (k - 1) × Bool)) (r : ℕ) (l : ℕ → ℕ) : K :=
  ∑ σ : Equiv.Perm (Fin r), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
    weightTraceInt v n u fun i : Fin r => (l i : ℤ) + (σ i : ℕ) - (i : ℕ)

/-- The decreasing vectors of `k` rows of total `S`. -/
def rowVectors (k S : ℕ) : Finset (Fin k → ℕ) :=
  {l ∈ Finset.piAntidiag Finset.univ S | Antitone l}

/-- The quantum trace of a braid word on symmetric powers, as a function of `v` and `a`. -/
def colouredSum (a : Kˣ) (n : ℕ) (u : List (Fin (k - 1) × Bool)) : K :=
  ∑ l ∈ rowVectors k (k * n),
    alternatingTrace v n u k (extendRows l) * colourDim v a k (extendRows l)

/-- Adding rows of length zero does not change a content. -/
theorem content_castAdd {r R : ℕ} (h : r ≤ R) (c : Fin R → ℤ)
    (hc : ∀ i : Fin R, r ≤ (i : ℕ) → c i = 0) :
    content (fun i : Fin r => c (Fin.castLE h i)) = content c := by
  ext i
  simp only [content, Finsupp.onFinset_apply]
  by_cases h1 : i < r
  · rw [dif_pos h1, dif_pos (h1.trans_le h)]
    rfl
  · rw [dif_neg h1]
    split_ifs with h2
    · rw [hc ⟨i, h2⟩ (not_lt.1 h1)]
      rfl
    · rfl

/-- A permutation that moves no element above `r` down fixes all elements from `r` on. -/
theorem perm_eq_of_forall_le {r R : ℕ} (σ : Equiv.Perm (Fin R))
    (h : ∀ i : Fin R, r ≤ (i : ℕ) → i ≤ σ i) (i : Fin R) (hi : r ≤ (i : ℕ)) : σ i = i := by
  by_contra hne
  have hlt : ∀ j : ℕ, r ≤ ((σ ^ j) i : ℕ) ∧ i ≤ (σ ^ j) i ∧ (j ≠ 0 → i < (σ ^ j) i) := by
    intro j
    induction j with
    | zero => exact ⟨hi, le_rfl, fun h => absurd rfl h⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h4 := h _ h1
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨h1.trans h4, h2.trans h4, fun _ => ?_⟩
      rcases eq_or_ne j 0 with rfl | hj
      · exact lt_of_le_of_ne (h i hi) (Ne.symm hne)
      · exact (h3 hj).trans_le h4
  obtain ⟨j, hj, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite σ)
  exact ((hlt j).2.2 hj.ne').ne (by rw [h1]; rfl)

/-- The alternating trace does not see rows of length zero. -/
theorem alternatingTrace_eq_of_le (n : ℕ) (u : List (Fin (k - 1) × Bool)) {r R : ℕ} (h : r ≤ R)
    {l : ℕ → ℕ} (hl : ∀ i, r ≤ i → l i = 0) :
    alternatingTrace v n u R l = alternatingTrace v n u r l := by
  classical
  let e : Fin r ≃ {i : Fin R // (i : ℕ) < r} :=
    { toFun := fun i => ⟨Fin.castLE h i, i.isLt⟩
      invFun := fun i => ⟨i.1, i.2⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }
  let f : Equiv.Perm (Fin r) → Equiv.Perm (Fin R) := fun σ => σ.extendDomain e
  have hf : ∀ (σ : Equiv.Perm (Fin r)) (i : Fin r), f σ (Fin.castLE h i) = Fin.castLE h (σ i) :=
    fun σ i => Equiv.Perm.extendDomain_apply_image σ e i
  have hf' : ∀ (σ : Equiv.Perm (Fin r)) (i : Fin R), r ≤ (i : ℕ) → f σ i = i := fun σ i hi =>
    Equiv.Perm.extendDomain_apply_not_subtype σ e (not_lt.2 hi)
  symm
  refine Finset.sum_of_injOn f ?_ (fun _ _ => mem_univ _) ?_ fun σ _ => ?_
  · exact (Equiv.Perm.extendDomainHom_injective e).injOn
  · intro σ _ hσ
    rw [mul_eq_zero]
    right
    rw [weightTraceInt, if_neg]
    intro hpos
    have hfix : ∀ i : Fin R, r ≤ (i : ℕ) → σ i = i := perm_eq_of_forall_le σ fun i hi => by
      have h1 := hpos i
      rw [hl i hi] at h1
      exact Fin.le_def.2 (by omega)
    refine hσ ⟨(e.permCongr.symm) (σ.subtypePerm fun i => ?_), mem_univ _, ?_⟩
    · constructor
      · intro hi
        by_contra hlt
        exact hlt ((hfix i (not_lt.1 hlt)) ▸ hi)
      · intro hi
        by_contra hlt
        have h1 := σ.injective (hfix _ (not_lt.1 hlt))
        rw [h1] at hlt
        exact hlt hi
    · refine Equiv.ext fun i => ?_
      by_cases hi : (i : ℕ) < r
      · rw [show i = Fin.castLE h ⟨i, hi⟩ from rfl, hf]
        rfl
      · rw [hf' _ i (not_lt.1 hi), hfix i (not_lt.1 hi)]
  · rw [Equiv.Perm.sign_extendDomain]
    congr 1
    have hzero : ∀ i : Fin R, r ≤ (i : ℕ) → (l i : ℤ) + (f σ i : ℕ) - (i : ℕ) = 0 := fun i hi => by
      rw [hf' σ i hi, hl i hi]
      simp
    have hcast : ∀ i : Fin r, (l (Fin.castLE h i) : ℤ) + (f σ (Fin.castLE h i) : ℕ) -
        (Fin.castLE h i : ℕ) = (l i : ℤ) + (σ i : ℕ) - (i : ℕ) := fun i => by
      rw [hf]
      simp
    simp only [weightTraceInt]
    rw [← content_castAdd h _ hzero]
    simp only [hcast]
    refine if_congr ⟨fun hp i => ?_, fun hp i => (hcast i).symm ▸ hp (Fin.castLE h i)⟩ rfl rfl
    by_cases hi : (i : ℕ) < r
    · have := hp ⟨i, hi⟩
      rwa [← hcast ⟨i, hi⟩] at this
    · rw [hzero i (not_lt.1 hi)]

variable {v}

/-- `colourDim` does not depend on the number of rows allowed. -/
theorem colourDim_eq_of_le (hv : ¬ IsOfFinOrder v) (a : Kˣ) {r k : ℕ} (h : r ≤ k) {l : ℕ → ℕ}
    (hl : ∀ i, r ≤ i → l i = 0) : colourDim v a k l = colourDim v a r l := by
  simp only [colourDim]
  rw [← prod_range_mul_prod_Ico _ h, prod_eq_one (s := Ico r k) fun i hi => ?_, mul_one]
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← prod_Ico_consecutive _ (by omega : i + 1 ≤ r) h, mul_assoc]
    congr 1
    rw [prod_congr rfl fun j hj => by rw [hl j (mem_Ico.1 hj).1, Nat.cast_zero, sub_zero],
      prod_Ico_qInt_div hv hi (l i) k h, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    have h1 : qInt v ((k : ℤ) - i + t) ≠ 0 := qInt_ne_zero hv (by omega)
    rw [mul_comm, div_mul_div_cancel₀ h1]
  · rw [hl i (mem_Ico.1 hi).1, range_zero, prod_empty, mul_one]
    refine prod_eq_one fun j hj => ?_
    rw [hl j (by have := mem_Ico.1 hi; have := mem_Ico.1 hj; omega), Nat.cast_zero, sub_zero,
      zero_add, div_self]
    exact qInt_ne_zero hv (by have := mem_Ico.1 hj; omega)

/-- `colourDim` at `a = v ^ M` vanishes for more than `M` rows. -/
theorem colourDim_eq_zero (M : ℕ) {k : ℕ} {l : ℕ → ℕ} (hMk : M < k) (hM : l M ≠ 0) :
    colourDim v (v ^ (M : ℤ)) k l = 0 := by
  refine prod_eq_zero (mem_range.2 hMk) (mul_eq_zero_of_right _ (prod_eq_zero
    (mem_range.2 (Nat.pos_of_ne_zero hM)) ?_))
  rw [shiftedQInt_zpow]
  simp [qInt]

/-- The weights of type `A` of two vectors of the same total agree only if the vectors do. -/
theorem typeAWeight_injective {m : ℕ} {f g : Fin (m + 1) → ℤ}
    (hsum : ∑ i, f i = ∑ i, g i) (h : typeAWeight m f = typeAWeight m g) : f = g := by
  have hd : ∀ i : Fin (m + 1), f i - g i = f 0 - g 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := congrFun h i
      simp only [typeAWeight_apply] at this
      linarith
  have h0 : (m + 1 : ℤ) * (f 0 - g 0) = 0 := by
    have h1 : ∑ i, (f i - g i) = ((m : ℤ) + 1) * (f 0 - g 0) := by
      rw [sum_congr rfl fun i _ => hd i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [← h1, sum_sub_distrib, hsum, sub_self]
  funext i
  have h00 := (mul_eq_zero.1 h0).resolve_left (by omega)
  linarith [hd i]

/-- A vector of the rows of a smaller number of rows, extended to `Fin (m + 1)`. -/
theorem sum_extendRows {r : ℕ} (l : Fin r → ℕ) {R : ℕ}
    (h : ∀ i, R ≤ i → extendRows l i = 0) :
    ∑ i : Fin R, extendRows l i = ∑ i, l i := by
  rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_congr rfl fun (i : Fin r) _ =>
    show extendRows l (i : ℕ) = l i from dif_pos i.isLt, Fin.sum_univ_eq_sum_range]
  rcases le_total R r with h1 | h1
  · exact sum_subset (range_mono h1) fun i _ hi => h i (by simpa using hi)
  · exact (sum_subset (range_mono h1) fun i _ hi => dif_neg (by simpa using hi)).symm

variable {m : ℕ} {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) →ₐ[K] Matrix ι ι K}

/-- **The quantum trace on symmetric powers, uniformly in the rank.**  Let `Z` commute with a
weight module of type `A_m`; suppose that its trace on the weight space of a content of size
`k n` is the weight trace of a braid word on monomials, and that the singular vectors have the
weights of decreasing contents of size `k n` with at most `k` rows.  Then the quantum trace of
`Z` is `colouredSum` at `a = v ^ (m + 1)`. -/
theorem trace_twoRho_mul_eq_colouredSum (h2 : (2 : K) ≠ 0) (hs : ¬ IsOfFinOrder s)
    (hW : ⨆ μ, weightVectors (typeA m) s ρ μ = ⊤) {Z : Matrix ι ι K}
    (hZ : ∀ x, Commute Z (ρ x)) {n : ℕ} (u : List (Fin (k - 1) × Bool))
    (htr : ∀ c : Fin (m + 1) → ℤ, ∑ i, c i = (k * n : ℕ) →
      Matrix.trace (weightProj (typeA m) s ρ (typeAWeight m c) * Z) =
        weightTraceInt (s ^ (typeA m).index) n u c)
    (hsupp : ∀ μ, singularVectors (typeA m) s ρ μ ≠ ⊥ → ∃ c : Fin (m + 1) → ℕ, Antitone c ∧
      (∀ i : Fin (m + 1), k ≤ (i : ℕ) → c i = 0) ∧ ∑ i, c i = k * n ∧
        typeAWeight m (fun i => (c i : ℤ)) = μ) :
    Matrix.trace (ρ (Uq.K K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m))
        (-(typeA m).twoRho)) * Z) =
      colouredSum (s ^ (typeA m).index) ((s ^ (typeA m).index) ^ ((m + 1 : ℕ) : ℤ)) n u := by
  classical
  have hC := isFiniteType_typeA m
  have hq := QuantumInvariant.pow_index_pow_ne_one _ s hC hs
  have hv : ¬ IsOfFinOrder (s ^ (typeA m).index) := fun h => by
    obtain ⟨j, hj, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hq j hj.ne' h1
  let T := {l ∈ rowVectors k (k * n) | ∀ i, m + 1 ≤ i → extendRows l i = 0}
  let w : (Fin k → ℕ) → Fin m → ℤ := fun l =>
    typeAWeight m fun i => (extendRows l i : ℤ)
  have hmem : ∀ l ∈ T, (∑ i : Fin (m + 1), (extendRows l i : ℤ)) = (k * n : ℕ) ∧
      Antitone (extendRows l) ∧ ∀ i, k ≤ i → extendRows l i = 0 := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hl3, hl4⟩ := mem_filter.1 hl1
    refine ⟨?_, fun i j hij => ?_, fun i hi => dif_neg (not_lt.2 hi)⟩
    · rw [← Nat.cast_sum, sum_extendRows l hl2, (mem_piAntidiag.1 hl3).1]
    · simp only [extendRows]
      split_ifs with h1 h2
      · exact hl4 hij
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
  have hinj : Set.InjOn w T := by
    intro l hl l' hl' h
    have h1 := typeAWeight_injective ((hmem l hl).1.trans (hmem l' hl').1.symm) h
    funext i
    have h2 : ∀ j, extendRows l j = extendRows l' j := fun j => by
      by_cases hj : j < m + 1
      · exact_mod_cast congrFun h1 ⟨j, hj⟩
      · rw [(mem_filter.1 hl).2 j (not_lt.1 hj), (mem_filter.1 hl').2 j (not_lt.1 hj)]
    simpa [extendRows] using h2 i
  rw [trace_K_neg_twoRho_mul_eq_finsum h2 hC hs hW hZ]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image w), sum_image hinj]
  · rw [colouredSum, ← sum_filter_add_sum_filter_not (rowVectors k (k * n))
      fun l => ∀ i, m + 1 ≤ i → extendRows l i = 0]
    refine (add_zero _).symm.trans (congrArg₂ (· + ·) ?_ (sum_eq_zero ?_).symm)
    · refine sum_congr rfl fun l hl => ?_
      obtain ⟨h1, h3, h4⟩ := hmem l hl
      have h5 := (mem_filter.1 hl).2
      have hr : ∀ i, min k (m + 1) ≤ i → extendRows l i = 0 := fun i hi =>
        (min_le_iff.1 hi).elim (h4 i) (h5 i)
      congr 1
      · rw [singularTrace_typeAWeight_eq_sum h2 hq hW hZ
            (fun i j hij => by exact_mod_cast h3 (Fin.le_def.1 hij)),
          alternatingTrace_eq_of_le _ n u (min_le_left k (m + 1)) hr,
          ← alternatingTrace_eq_of_le _ n u (min_le_right k (m + 1)) hr]
        refine sum_congr rfl fun σ _ => congrArg _ ?_
        have hδ : ((fun i : Fin (m + 1) => (extendRows l i : ℤ)) +
            (fun i : Fin (m + 1) => (typeADelta m i : ℤ)) -
            fun i : Fin (m + 1) => (typeADelta m (σ i) : ℤ)) =
            fun i : Fin (m + 1) => (extendRows l i : ℤ) + (σ i : ℕ) - (i : ℕ) := by
          funext i
          have := i.isLt
          have := (σ i).isLt
          simp only [Pi.add_apply, Pi.sub_apply, typeADelta]
          omega
        rw [hδ, htr]
        rw [sum_sub_distrib, sum_add_distrib, h1, Equiv.sum_comp σ fun i : Fin (m + 1) =>
          ((i : ℕ) : ℤ), add_sub_cancel_right]
      · rw [colourDim_eq_of_le hv _ (min_le_left k (m + 1)) hr]
        exact weylQuantumDim_eq_colourDim hs (min_le_right _ _) hr h3
    · intro l hl
      obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      push Not at hl2
      obtain ⟨i, hi, hne⟩ := hl2
      have hik : i < k := by
        by_contra h
        exact hne (dif_neg h)
      refine mul_eq_zero_of_right _ (colourDim_eq_zero (m + 1) (by omega) ?_)
      have hanti := (mem_filter.1 hl1).2
      simp only [extendRows, dif_pos hik] at hne
      simp only [extendRows, dif_pos (show m + 1 < k by omega)]
      have := hanti (show (⟨m + 1, by omega⟩ : Fin k) ≤ ⟨i, hik⟩ from hi)
      omega
  · intro μ hμ
    rw [Function.mem_support] at hμ
    have hne : singularVectors (typeA m) s ρ μ ≠ ⊥ := fun h => by
      apply hμ
      rw [singularTrace, h, traceOn_bot, zero_mul]
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hsupp μ hne
    refine Finset.mem_coe.2 (mem_image.2 ⟨fun i => extendRows c i, mem_filter.2 ?_, ?_⟩)
    · have hzero : ∀ i, m + 1 ≤ i → extendRows (fun j : Fin k => extendRows c j) i = 0 :=
        fun i hi => by
          simp only [extendRows]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      refine ⟨mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun _ _ => mem_univ _⟩, fun i j hij => ?_⟩,
        hzero⟩
      · rw [sum_extendRows c fun i hi => ?_, hc3]
        simp only [extendRows]
        split_ifs with h1
        · exact hc2 _ hi
        · rfl
      · simp only [extendRows]
        split_ifs with h1 h2
        · exact hc1 (show (⟨i, _⟩ : Fin (m + 1)) ≤ ⟨j, h1⟩ from hij)
        · have : (i : ℕ) ≤ j := hij
          omega
        · exact Nat.zero_le _
        · exact le_rfl
    · rw [← hc4]
      refine congrArg (typeAWeight m) (funext fun i => ?_)
      simp only [extendRows]
      split_ifs with h1 h2
      · rfl
      · exact absurd i.isLt h2
      · rw [hc2 i (not_lt.1 h1), Nat.cast_zero]

end Homfly.SymColour
