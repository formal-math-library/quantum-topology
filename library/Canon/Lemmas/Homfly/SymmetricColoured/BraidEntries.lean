/-
The entries of the braiding of symmetric powers are multisums of `q`-proper functions.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Homfly.SymmetricColoured.Formula
import Canon.Lemmas.QHolonomic.MultisumClosure

/-!
# The entries of the braiding of symmetric powers are multisums

Fix a number `k` of colours.  As functions of the four occupation vectors, zero at negative
entries, the entries of `Homfly.SymColour.symBraid` and of `symBraidInv` are multisums of
`q`-proper functions.  The proof is an induction on the last colour of the monomial of the
recursion: the expansion along the colour `L + 1` writes the entries with no colour above `L + 1`
as a double sum, with `q`-proper weights, of shifted entries with no colour above `L`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isQMultisum_entry_symBraid`;
* `Homfly.SymColour.isQMultisum_entry_symBraidInv`.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] {k : ℕ}

/-- The entries of a content. -/
theorem content_apply (c : Fin k → ℤ) (e : ℕ) :
    content c e = if h : e < k then (c ⟨e, h⟩).toNat else 0 :=
  Finsupp.onFinset_apply

/-- The entry of a content at a colour. -/
theorem content_apply_fin (c : Fin k → ℤ) (e : Fin k) : content c e = (c e).toNat := by
  rw [content_apply, dif_pos e.isLt]

/-- The entries of a content at the colours out of range vanish. -/
theorem content_apply_of_le (c : Fin k → ℤ) {e : ℕ} (h : k ≤ e) : content c e = 0 := by
  rw [content_apply, dif_neg (not_lt.2 h)]

/-- Non-negative vectors with the same content are equal. -/
theorem content_injOn {c c' : Fin k → ℤ} (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i)
    (h : content c = content c') : c = c' := by
  funext i
  have h1 := DFunLike.congr_fun h (i : ℕ)
  rw [content_apply_fin, content_apply_fin] at h1
  have := hc i
  have := hc' i
  omega

/-- The entry of a map from pairs of monomials at four vectors, zero if one entry is negative. -/
def entryInt (R : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K)
    (x : Fin 4 × Fin k → ℤ) : K :=
  if ∀ p, 0 ≤ x p then
    R (content fun c => x (0, c)) (content fun c => x (1, c))
      (content fun c => x (2, c), content fun c => x (3, c))
  else 0

/-- The indicator of the vanishing of a vector above the colour `L`. -/
def topCut (K : Type*) [Field K] (L : ℕ) (b : Fin k → ℤ) : K :=
  ∏ c : Fin k, if L < (c : ℕ) then kron K (b c) else 1

/-- The value of `topCut`. -/
theorem topCut_eq (L : ℕ) (b : Fin k → ℤ) :
    topCut K L b = if ∀ c : Fin k, L < (c : ℕ) → b c = 0 then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun c _ => ?_
    split_ifs with hc
    · simp [h c hc, kron]
    · rfl
  · push Not at h
    obtain ⟨c, hc, hb⟩ := h
    exact prod_eq_zero (mem_univ c) (by simp [hc, kron, hb])

/-- The product of the Heaviside functions of all entries. -/
def nonnegCut (K : Type*) [Field K] {ι : Type*} [Fintype ι] (x : ι → ℤ) : K :=
  ∏ i, heav K (x i)

/-- The value of `nonnegCut`. -/
theorem nonnegCut_eq {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    nonnegCut K x = if ∀ i, 0 ≤ x i then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i _ => by simp [heav, h i]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ i) (by simp [heav, hi])

/-- Move `t` boxes from the colour `i` to the colour `i + 1` in a vector of integers. -/
def moveInt (i : ℕ) (t : ℤ) (a : Fin k → ℤ) : Fin k → ℤ := fun c =>
  a c + (if (c : ℕ) = i + 1 then t else 0) - if (c : ℕ) = i then t else 0

/-- Moving forwards on contents. -/
theorem content_moveInt {i s : ℕ} (hi : i + 1 < k) {a : Fin k → ℤ} (ha : ∀ c, 0 ≤ a c)
    (hs : (s : ℤ) ≤ a ⟨i, by omega⟩) : content (moveInt i s a) = moveMono i s (content a) := by
  ext e
  rw [moveMono_apply, content_apply, content_apply]
  by_cases he : e < k
  · rw [dif_pos he, dif_pos he]
    have := ha ⟨e, he⟩
    simp only [moveInt]
    split_ifs <;> subst_vars <;> omega
  · rw [dif_neg he, dif_neg he]
    split_ifs <;> omega

/-- Moving backwards on contents. -/
theorem content_moveInt_neg {i s : ℕ} (hi : i + 1 < k) {a : Fin k → ℤ} (ha : ∀ c, 0 ≤ a c)
    (hs : (s : ℤ) ≤ a ⟨i + 1, hi⟩) :
    content (moveInt i (-(s : ℤ)) a) = unmoveMono i s (content a) := by
  ext e
  rw [unmoveMono_apply, content_apply, content_apply]
  by_cases he : e < k
  · rw [dif_pos he, dif_pos he]
    have := ha ⟨e, he⟩
    simp only [moveInt]
    split_ifs <;> subst_vars <;> omega
  · rw [dif_neg he, dif_neg he]
    split_ifs <;> omega

/-- An affine amount moved in an affine vector gives an affine vector. -/
theorem isAff_moveInt {α : Type*} {t : (α → ℤ) → ℤ} (ht : IsAff t) {a : Fin k → (α → ℤ) → ℤ}
    (ha : ∀ c, IsAff (a c)) (i : ℕ) (c : Fin k) :
    IsAff fun z => moveInt i (t z) (fun c => a c z) c := by
  simp only [moveInt]
  split_ifs
  · exact ((ha c).add ht).sub ht
  · exact ((ha c).add ht).sub (isAff_const 0)
  · exact ((ha c).add (isAff_const 0)).sub ht
  · exact ((ha c).add (isAff_const 0)).sub (isAff_const 0)

variable (v : Kˣ)

/-- The amounts moved in the four slots of one step of the induction, from the number `r` of
boxes at the new colour and the two summation variables. -/
def stepAmount (L : Fin k) (z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ) : Fin 4 → ℤ :=
  ![z (Sum.inr 0), -z (Sum.inl (1, L)), -z (Sum.inr 1),
    -(z (Sum.inl (1, L)) - z (Sum.inr 0) - z (Sum.inr 1))]

/-- The shifted variables of one step of the induction from the colour `i0` to `i1`. -/
def stepShift (i0 i1 : Fin k) (z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ) : Fin 4 × Fin k → ℤ := fun p =>
  moveInt i0 (stepAmount i1 z p.1) (fun c => z (Sum.inl (p.1, c))) p.2

/-- The five arguments of the exponent of one step. -/
def stepArgs (i0 i1 : Fin k) (z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ) : Fin 5 → ℤ :=
  ![z (Sum.inl (1, i1)), z (Sum.inr 0), z (Sum.inl (0, i0)), z (Sum.inl (0, i1)),
    z (Sum.inl (1, i0)) + z (Sum.inl (1, i1))]

/-- The cutoff of one step of the induction. -/
def stepCut (K : Type*) [Field K] (i1 : Fin k) (z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ) : K :=
  topCut K i1 (fun c => z (Sum.inl (1, c))) * nonnegCut K (fun p => z (Sum.inl p)) *
    heav K (z (Sum.inr 0)) * heav K (z (Sum.inr 1)) *
      heav K (z (Sum.inl (1, i1)) - z (Sum.inr 0) - z (Sum.inr 1))

/-- The weight of one step of the induction. -/
def stepWeight (ε : (Fin 5 → ℤ) → ℤ) (i0 i1 : Fin k) (z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ) : K :=
  qFact v (z (Sum.inl (1, i1))) * qFact v (z (Sum.inl (1, i0))) *
      qFactInv v (z (Sum.inl (1, i0)) + z (Sum.inl (1, i1))) * sgn K (z (Sum.inr 0)) *
    ((v ^ ε (stepArgs i0 i1 z) : Kˣ) : K) * zBinom v (z (Sum.inl (0, i0))) (z (Sum.inr 0)) *
    ((v ^ (z (Sum.inr 1) * ((z (Sum.inl (1, i1)) - z (Sum.inr 0) - z (Sum.inr 1)) -
      (stepShift i0 i1 z (3, i0) - stepShift i0 i1 z (3, i1)))) : Kˣ) : K) *
    zBinom v (stepShift i0 i1 z (2, i0)) (z (Sum.inr 1)) *
    zBinom v (stepShift i0 i1 z (3, i0))
      (z (Sum.inl (1, i1)) - z (Sum.inr 0) - z (Sum.inr 1))

variable {v}

/-- The shifted variables are affine. -/
theorem isAff_stepShift (i0 i1 : Fin k) (p : Fin 4 × Fin k) :
    IsAff fun z => stepShift i0 i1 z p := by
  have h : ∀ d : Fin 4, IsAff fun z => stepAmount i1 z d := by
    intro d
    fin_cases d
    · exact isAff_coord _
    · exact (isAff_coord _).neg
    · exact (isAff_coord _).neg
    · exact (((isAff_coord _).sub (isAff_coord _)).sub (isAff_coord _)).neg
  exact isAff_moveInt (h p.1) (fun c => isAff_coord _) i0 p.2

/-- The cutoff of one step is `q`-proper. -/
theorem isQProper_stepCut (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i1 : Fin k) :
    IsQProper v (stepCut K i1) := by
  have hheav : ∀ {f : ((Fin 4 × Fin k) ⊕ Fin 2 → ℤ) → ℤ}, IsAff f →
      IsQProper v fun z => heav K (f z) := fun hf => (isQProperOne_heav v hv).comp_aff hf
  have h1 : IsQProper v (∏ c : Fin k, fun z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ =>
      if (i1 : ℕ) < (c : ℕ) then kron K (z (Sum.inl (1, c))) else 1) := by
    refine isQProper_prod _ _ fun c _ => ?_
    split_ifs
    · exact (isQProperOne_kron v hv).comp_aff (isAff_coord _)
    · exact isQProper_const v 1
  have h2 : IsQProper v (∏ p : Fin 4 × Fin k, fun z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ =>
      heav K (z (Sum.inl p))) := isQProper_prod _ _ fun p _ => hheav (isAff_coord _)
  have h3 := (((h1.mul h2).mul (hheav (isAff_coord (Sum.inr 0)))).mul
    (hheav (isAff_coord (Sum.inr 1)))).mul
      (hheav (((isAff_coord (Sum.inl (1, i1))).sub (isAff_coord (Sum.inr 0))).sub
        (isAff_coord (Sum.inr 1))))
  refine (congrArg (IsQProper v) (funext fun z => ?_)).mp h3
  simp [stepCut, topCut, nonnegCut, Finset.prod_apply]

/-- The weight of one step is `q`-proper. -/
theorem isQProper_stepWeight (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {ε : (Fin 5 → ℤ) → ℤ}
    (hε : IsQProper v fun z => ((v ^ ε z : Kˣ) : K)) (i0 i1 : Fin k) :
    IsQProper v (stepWeight v ε i0 i1) := by
  have hF : IsQProperOne v (qFact v) := by simpa using isQProperOne_qFact v hv 1
  have hI : IsQProperOne v (qFactInv v) := by simpa using isQProperOne_qFactInv v hv one_ne_zero
  have hB : ∀ {f g : ((Fin 4 × Fin k) ⊕ Fin 2 → ℤ) → ℤ}, IsAff f → IsAff g →
      IsQProper v fun z => zBinom v (f z) (g z) := fun hf hg => by
    simpa using isQProper_zBinom_aff v hv one_ne_zero hf hg
  have hargs : ∀ d : Fin 5, IsAff fun z => stepArgs i0 i1 z d := by
    intro d
    fin_cases d
    · exact isAff_coord _
    · exact isAff_coord _
    · exact isAff_coord _
    · exact isAff_coord _
    · exact (isAff_coord _).add (isAff_coord _)
  have ht := ((isAff_coord (ι := (Fin 4 × Fin k) ⊕ Fin 2) (Sum.inl (1, i1))).sub
    (isAff_coord (Sum.inr 0))).sub (isAff_coord (Sum.inr 1))
  exact ((((((((hF.comp_aff (isAff_coord _)).mul (hF.comp_aff (isAff_coord _))).mul
    (hI.comp_aff ((isAff_coord _).add (isAff_coord _)))).mul
      ((isQProperOne_sgn v).comp_aff (isAff_coord _))).mul (hε.comp_aff hargs)).mul
        (hB (isAff_coord _) (isAff_coord _))).mul
          (isQProper_bilin_aff v (isAff_coord _) (ht.sub
            ((isAff_stepShift i0 i1 (3, i0)).sub (isAff_stepShift i0 i1 (3, i1)))))).mul
              (hB (isAff_stepShift i0 i1 (2, i0)) (isAff_coord _))).mul
                (hB (isAff_stepShift i0 i1 (3, i0)) ht)

/-- Where the cutoff of one step does not vanish the summation variables are non-negative and
their sum is at most the number of boxes at the new colour. -/
theorem stepCut_ne_zero {i1 : Fin k} {z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ}
    (h : stepCut K i1 z ≠ 0) :
    0 ≤ z (Sum.inr 0) ∧ 0 ≤ z (Sum.inr 1) ∧
      z (Sum.inr 0) + z (Sum.inr 1) ≤ z (Sum.inl (1, i1)) := by
  have hh : ∀ {n : ℤ}, heav K n ≠ 0 → 0 ≤ n := fun {n} hn => by
    by_contra hlt
    exact hn (if_neg hlt)
  have h' := left_ne_zero_of_mul h
  refine ⟨hh (right_ne_zero_of_mul (left_ne_zero_of_mul h')), hh (right_ne_zero_of_mul h'), ?_⟩
  have := hh (right_ne_zero_of_mul h)
  omega

/-- The inverse of a Gaussian binomial coefficient as a quotient of factorials. -/
theorem inv_symBinom {n r : ℕ} (h : r ≤ n) :
    (symBinom v n r)⁻¹ = qFact v r * qFact v ((n : ℤ) - r) * qFactInv v n := by
  rw [symBinom_eq, qFactInv_of_nonneg v (Int.natCast_nonneg r),
    qFactInv_of_nonneg v (by omega : (0 : ℤ) ≤ (n : ℤ) - r),
    qFactInv_of_nonneg v (Int.natCast_nonneg n)]
  simp only [mul_inv, inv_inv]
  ring

/-- **One step of the induction on the last colour.** -/
theorem topCut_mul_entryInt_succ (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    {R : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K} {ε : (Fin 5 → ℤ) → ℤ}
    (hR : ∀ (i r : ℕ) (a b : ℕ →₀ ℕ), (∀ c, i < c → b c = 0) → r ≤ b i →
      symBinom v (b i) r • R a (moveMono i r b) = ∑ s ∈ range (r + 1),
        ((-1) ^ s * ((v ^ ε ![(r : ℤ), s, a i, a (i + 1), b i] : Kˣ) : K) *
          symBinom v (a i) s) • divLower v i (r - s) (R (moveMono i s a) b))
    {L : ℕ} (hL : L + 1 < k) (x : Fin 4 × Fin k → ℤ) :
    topCut K (L + 1) (fun c => x (1, c)) * entryInt R x =
      ∑ᶠ y : Fin 2 → ℤ,
        (topCut K L (fun c => stepShift ⟨L, by omega⟩ ⟨L + 1, hL⟩ (Sum.elim x y) (1, c)) *
          entryInt R (stepShift ⟨L, by omega⟩ ⟨L + 1, hL⟩ (Sum.elim x y))) *
        (stepCut K ⟨L + 1, hL⟩ (Sum.elim x y) *
          stepWeight v ε ⟨L, by omega⟩ ⟨L + 1, hL⟩ (Sum.elim x y)) := by
  classical
  set i0 : Fin k := ⟨L, by omega⟩ with hi0
  set i1 : Fin k := ⟨L + 1, hL⟩ with hi1
  by_cases hx : (∀ c : Fin k, L + 1 < (c : ℕ) → x (1, c) = 0) ∧ ∀ p, 0 ≤ x p
  swap
  · have hcut : ∀ y : Fin 2 → ℤ, stepCut K i1 (Sum.elim x y) = 0 := by
      intro y
      rcases not_and_or.1 hx with h | h
      · simp [stepCut, topCut_eq, hi1, h]
      · simp only [stepCut, nonnegCut_eq, Sum.elim_inl, if_neg h, mul_zero, zero_mul]
    rw [finsum_eq_zero_of_forall_eq_zero fun y => by rw [hcut, zero_mul, mul_zero]]
    rcases not_and_or.1 hx with h | h
    · rw [topCut_eq, if_neg h, zero_mul]
    · rw [entryInt, if_neg h, mul_zero]
  obtain ⟨hx1, hx0⟩ := hx
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (hx0 (1, i1))
  set A := content fun c => x (0, c) with hA
  set B' := content fun c => x (1, c) with hB'
  set P := content fun c => x (2, c) with hP
  set Q := content fun c => x (3, c) with hQ
  set B := unmoveMono L r B' with hB
  have hB'1 : B' (L + 1) = r := by
    rw [hB', show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin, hr]
    simp
  have hB'top : ∀ c, L + 1 < c → B' c = 0 := fun c hc => by
    rw [hB', content_apply]
    split_ifs with h
    · simp [hx1 ⟨c, h⟩ hc]
    · rfl
  have hBtop : ∀ c, L < c → B c = 0 := by
    intro c hc
    rw [hB, unmoveMono_apply, if_neg (by omega)]
    split_ifs with h
    · subst h
      omega
    · exact hB'top c (by omega)
  have hBL : B L = B' L + r := by rw [hB, unmoveMono_apply, if_pos rfl]
  have hmove : moveMono L r B = B' := by
    ext c
    simp only [hB, moveMono_apply, unmoveMono_apply]
    split_ifs <;> subst_vars <;> omega
  have hne : symBinom v (B L) r ≠ 0 := symBinom_ne_zero hv (by omega)
  have hexp := hR L r A B hBtop (by omega)
  rw [hmove] at hexp
  -- the left-hand side as a finite double sum
  rw [topCut_eq, if_pos hx1, one_mul, entryInt, if_pos hx0, ← hA, ← hB', ← hP, ← hQ,
    eq_inv_smul_iff₀ hne |>.2 hexp, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul,
    Finset.mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, divLower_apply hv, Finset.mul_sum]
  rw [Finset.sum_sigma']
  -- the summation over a finite set
  let e : (_ : ℕ) × ℕ → Fin 2 → ℤ := fun p => ![(p.1 : ℤ), p.2]
  have he : Set.InjOn e ((range (r + 1)).sigma fun s => range (r - s + 1)) := by
    rintro ⟨s, j⟩ _ ⟨s', j'⟩ _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
    subst h0 h1
    rfl
  rw [finsum_eq_sum_of_support_subset _
    (s := ((range (r + 1)).sigma fun s => range (r - s + 1)).image e) ?_, sum_image he]
  swap
  · intro y hy
    rw [Function.mem_support] at hy
    have hcut := left_ne_zero_of_mul (right_ne_zero_of_mul hy)
    obtain ⟨hs, hj, hrs⟩ := stepCut_ne_zero hcut
    simp only [Sum.elim_inl, Sum.elim_inr] at hs hj hrs
    rw [hr] at hrs
    refine Finset.mem_coe.2 (mem_image.2 ⟨⟨(y 0).toNat, (y 1).toNat⟩, ?_, ?_⟩)
    · simp only [mem_sigma, mem_range]
      omega
    · funext d
      fin_cases d
      · simp [e, hs]
      · simp [e, hj]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨s, j⟩ := p
  simp only [mem_sigma, mem_range] at hp
  have hsr : s ≤ r := by omega
  have hjt : j ≤ r - s := by omega
  set z : (Fin 4 × Fin k) ⊕ Fin 2 → ℤ := Sum.elim x (e ⟨s, j⟩) with hz
  have hz0 : z (Sum.inr 0) = s := by simp [hz, e]
  have hz1 : z (Sum.inr 1) = j := by simp [hz, e]
  have hzx : ∀ p, z (Sum.inl p) = x p := fun p => by simp [hz]
  have hzr : z (Sum.inl (1, i1)) = r := by rw [hzx, hr]
  have ht : z (Sum.inl (1, i1)) - z (Sum.inr 0) - z (Sum.inr 1) = ((r - s - j : ℕ) : ℤ) := by
    rw [hzr, hz0, hz1]
    omega
  have hcutz : stepCut K i1 z = 1 := by
    rw [stepCut, ht, hz0, hz1]
    simp only [hzx, topCut_eq, nonnegCut_eq, hi1]
    rw [if_pos hx1, if_pos hx0]
    simp [heav]
  have hA0 : z (Sum.inl (0, i0)) = (A L : ℤ) := by
    rw [hzx, hA, show L = ((i0 : Fin k) : ℕ) from rfl, content_apply_fin,
      Int.toNat_of_nonneg (hx0 _)]
  have hA1 : z (Sum.inl (0, i1)) = (A (L + 1) : ℤ) := by
    rw [hzx, hA, show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin,
      Int.toNat_of_nonneg (hx0 _)]
  have hB0 : z (Sum.inl (1, i0)) = (B' L : ℤ) := by
    rw [hzx, hB', show L = ((i0 : Fin k) : ℕ) from rfl, content_apply_fin,
      Int.toNat_of_nonneg (hx0 _)]
  have hargs : stepArgs i0 i1 z = ![(r : ℤ), s, A L, A (L + 1), B L] := by
    rw [stepArgs, hzr, hz0, hA0, hA1, hB0, hBL]
    push_cast
    rfl
  have hinv : (symBinom v (B L) r)⁻¹ = qFact v (z (Sum.inl (1, i1))) *
      qFact v (z (Sum.inl (1, i0))) * qFactInv v (z (Sum.inl (1, i0)) + z (Sum.inl (1, i1))) := by
    rw [inv_symBinom (by omega), hzr, hB0, hBL]
    congr 2
    · congr 1
      push_cast
      ring
  have hsgn : ((-1 : K) ^ s) = sgn K (z (Sum.inr 0)) := by
    rw [hz0, sgn, zpow_natCast]
    simp
  by_cases hcond : (s : ℤ) ≤ x (0, i0) ∧ j ≤ P (L + 1) ∧ r - s - j ≤ Q (L + 1)
  · obtain ⟨hs0, hjP, hjQ⟩ := hcond
    have hj2 : (j : ℤ) ≤ x (2, i1) := by
      rw [hP, show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin] at hjP
      have := hx0 (2, i1)
      omega
    have hj3 : ((r - s - j : ℕ) : ℤ) ≤ x (3, i1) := by
      rw [hQ, show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin] at hjQ
      have := hx0 (3, i1)
      omega
    have hg : ∀ d, (fun c => stepShift i0 i1 z (d, c)) =
        moveInt L (![(s : ℤ), -(r : ℤ), -(j : ℤ), -((r - s - j : ℕ) : ℤ)] d)
          fun c => x (d, c) := by
      intro d
      funext c
      simp only [stepShift, hzx]
      rw [stepAmount, ht, hzr, hz0, hz1]
    have hnn : ∀ q, 0 ≤ stepShift i0 i1 z q := by
      rintro ⟨d, c⟩
      rw [show stepShift i0 i1 z (d, c) = (fun c => stepShift i0 i1 z (d, c)) c from rfl, hg]
      have := hx0 (d, c)
      simp only [moveInt]
      by_cases h0 : (c : ℕ) = L
      · obtain rfl : c = i0 := Fin.ext h0
        rw [if_neg (show ¬ ((i0 : ℕ) = L + 1) by omega), if_pos h0]
        fin_cases d <;> simp at this ⊢ <;> omega
      · rw [if_neg h0]
        split_ifs with h1
        · obtain rfl : c = i1 := Fin.ext h1
          fin_cases d <;> simp at this ⊢ <;> omega
        · omega
    have g0 : content (fun c => stepShift i0 i1 z (0, c)) = moveMono L s A := by
      rw [hg]
      exact content_moveInt hL (fun c => hx0 _) hs0
    have g1 : content (fun c => stepShift i0 i1 z (1, c)) = B := by
      rw [hg]
      exact content_moveInt_neg hL (fun c => hx0 _) (le_of_eq hr.symm)
    have g2 : content (fun c => stepShift i0 i1 z (2, c)) = unmoveMono L j P := by
      rw [hg]
      exact content_moveInt_neg hL (fun c => hx0 _) hj2
    have g3 : content (fun c => stepShift i0 i1 z (3, c)) = unmoveMono L (r - s - j) Q := by
      rw [hg]
      exact content_moveInt_neg hL (fun c => hx0 _) hj3
    have htop : ∀ c : Fin k, L < (c : ℕ) → stepShift i0 i1 z (1, c) = 0 := by
      intro c hc
      rw [show stepShift i0 i1 z (1, c) = (fun c => stepShift i0 i1 z (1, c)) c from rfl, hg]
      simp only [moveInt, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [if_neg (show ¬ ((c : ℕ) = L) by omega)]
      split_ifs with h
      · rw [show c = i1 from Fin.ext h, hr]
        ring
      · rw [hx1 c (by omega)]
        ring
    have hcoord : ∀ (d : Fin 4) (c : Fin k),
        stepShift i0 i1 z (d, c) = ((content fun c => stepShift i0 i1 z (d, c)) c : ℤ) :=
      fun d c => by rw [content_apply_fin, Int.toNat_of_nonneg (hnn _)]
    rw [hcutz, one_mul, topCut_eq, if_pos htop, one_mul, entryInt, if_pos hnn, g0, g1, g2, g3,
      if_pos ⟨hjP, hjQ⟩, hinv, stepWeight, hargs, ht, hA0, ← hsgn, hz0, hz1, hcoord 2 i0,
      hcoord 3 i0, hcoord 3 i1, g2, g3]
    simp only [symBinom, hi0, hi1, rootDegree]
    rw [show ((r - s : ℕ) : ℤ) - j = ((r - s - j : ℕ) : ℤ) by omega]
    ring
  · rcases not_and_or.1 hcond with h | h
    · have hAs : A L < s := by
        rw [hA, show L = ((i0 : Fin k) : ℕ) from rfl, content_apply_fin]
        have := hx0 (0, i0)
        omega
      have h0 : zBinom v (z (Sum.inl (0, i0))) (z (Sum.inr 0)) = 0 := by
        rw [hA0, hz0]
        exact symBinom_eq_zero hAs
      simp only [symBinom_eq_zero hAs, stepWeight, h0, mul_zero, zero_mul]
    · rw [if_neg h, mul_zero, mul_zero]
      have hneg : ¬ ∀ q, 0 ≤ stepShift i0 i1 z q := by
        intro hall
        rcases not_and_or.1 h with h' | h'
        · have h2 := hall (2, i1)
          simp only [stepShift, stepAmount, moveInt, hzx, hz1, Matrix.cons_val, hi0, hi1] at h2
          rw [hP, show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin] at h'
          have := hx0 (2, i1)
          simp only [hi1] at h'
          rw [if_pos True.intro, if_neg (by omega)] at h2
          omega
        · have h2 := hall (3, i1)
          simp only [stepShift, stepAmount, moveInt, hzx, hz1, hz0, Matrix.cons_val, hi0, hi1]
            at h2
          rw [hQ, show L + 1 = ((i1 : Fin k) : ℕ) from rfl, content_apply_fin] at h'
          simp only [hi1] at h' hr
          rw [if_pos True.intro, if_neg (by omega), hr] at h2
          omega
      rw [entryInt, if_neg hneg, mul_zero, zero_mul]

/-- The entries are multisums up to every colour, when those up to the colour `0` are and the
expansion along the last colour holds. -/
theorem isQMultisum_entryInt (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    {R : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K} {ε : (Fin 5 → ℤ) → ℤ}
    (hε : IsQProper v fun z => ((v ^ ε z : Kˣ) : K))
    (hR : ∀ (i r : ℕ) (a b : ℕ →₀ ℕ), (∀ c, i < c → b c = 0) → r ≤ b i →
      symBinom v (b i) r • R a (moveMono i r b) = ∑ s ∈ range (r + 1),
        ((-1) ^ s * ((v ^ ε ![(r : ℤ), s, a i, a (i + 1), b i] : Kˣ) : K) *
          symBinom v (a i) s) • divLower v i (r - s) (R (moveMono i s a) b))
    (h0 : IsQMultisum v fun x : Fin 4 × Fin k → ℤ =>
      topCut K 0 (fun c => x (1, c)) * entryInt R x) :
    IsQMultisum v (entryInt (k := k) R) := by
  have key : ∀ L, L < k → IsQMultisum v fun x : Fin 4 × Fin k → ℤ =>
      topCut K L (fun c => x (1, c)) * entryInt R x := by
    intro L
    induction L with
    | zero => exact fun _ => h0
    | succ L ih =>
      intro hL
      set i0 : Fin k := ⟨L, by omega⟩ with hi0
      set i1 : Fin k := ⟨L + 1, hL⟩ with hi1
      have hC := (isQProper_stepCut (K := K) hv i1).mul (isQProper_stepWeight hv hε i0 i1)
      have hfin : ∀ x : Fin 4 × Fin k → ℤ, (Function.support fun y : Fin 2 → ℤ =>
          (stepCut K i1 * stepWeight v ε i0 i1) (Sum.elim x y)).Finite := by
        intro x
        refine ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc 0 (x (1, i1))).finite_toSet).subset
          fun y hy => ?_
        rw [Function.mem_support, Pi.mul_apply] at hy
        have hcut := left_ne_zero_of_mul hy
        obtain ⟨hs, hj, hrs⟩ := stepCut_ne_zero hcut
        simp only [Sum.elim_inl, Sum.elim_inr] at hs hj hrs
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
        intro d
        fin_cases d <;> simp <;> omega
      have h1 := ((ih (by omega)).comp_aff (g := fun p z => stepShift i0 i1 z p)
        (isAff_stepShift i0 i1)).finsum_mul hC hfin
      refine (congrArg (IsQMultisum v) (funext fun x => ?_)).mp h1
      rw [topCut_mul_entryInt_succ hv hR hL x]
      rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (congrArg (IsQMultisum v) (funext fun x => ?_)).mp h0
    simp [topCut]
  · refine (congrArg (IsQMultisum v) (funext fun x => ?_)).mp (key (k - 1) (by omega))
    rw [topCut_eq, if_pos fun c hc => absurd c.isLt (by omega), one_mul]

/-- The delta factors of the entries at the colour `0`. -/
def baseKron (K : Type*) [Field K] (o o' : Fin 4) (x : Fin 4 × Fin k → ℤ) : K :=
  (∏ c, kron K (x (2, c) - x (o, c))) * ∏ c, kron K (x (3, c) - x (o', c))

/-- The value of `baseKron`. -/
theorem baseKron_eq (o o' : Fin 4) (x : Fin 4 × Fin k → ℤ) :
    baseKron K o o' x =
      if (∀ c, x (2, c) = x (o, c)) ∧ ∀ c, x (3, c) = x (o', c) then 1 else 0 := by
  split_ifs with h
  · simp [baseKron, h.1, h.2, kron]
  · rw [baseKron, mul_eq_zero]
    rcases not_and_or.1 h with h' | h'
    · obtain ⟨c, hc⟩ := not_forall.1 h'
      exact Or.inl (prod_eq_zero (mem_univ c) (by simp [kron, sub_ne_zero.2 hc]))
    · obtain ⟨c, hc⟩ := not_forall.1 h'
      exact Or.inr (prod_eq_zero (mem_univ c) (by simp [kron, sub_ne_zero.2 hc]))

/-- The entries up to the colour `0` are multisums, when there the map is a rearrangement of the
two monomials with a factor `v ^ (σ a₀ b₀)`. -/
theorem isQMultisum_entryInt_zero (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    {R : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K} (σ : ℤ) (o o' : Fin 2)
    (hR : ∀ a b : ℕ →₀ ℕ, b.support ⊆ {0} →
      R a b = Finsupp.single (![a, b] o, ![a, b] o')
        ((v ^ (σ * ((a 0 : ℤ) * b 0)) : Kˣ) : K)) :
    IsQMultisum v fun x : Fin 4 × Fin k → ℤ =>
      topCut K 0 (fun c => x (1, c)) * entryInt R x := by
  classical
  let e : Fin 4 → (Fin 4 × Fin k → ℤ) → ℤ := fun d x =>
    if h : 0 < k then x (d, ⟨0, h⟩) else 0
  have he : ∀ d, IsAff (e d) := by
    intro d
    simp only [e]
    split_ifs
    · exact isAff_coord _
    · exact isAff_const 0
  have h1 : IsQProper v (∏ c : Fin k, fun x : Fin 4 × Fin k → ℤ =>
      if 0 < (c : ℕ) then kron K (x (1, c)) else 1) := by
    refine isQProper_prod _ _ fun c _ => ?_
    split_ifs
    · exact (isQProperOne_kron v hv).comp_aff (isAff_coord _)
    · exact isQProper_const v 1
  have h2 : IsQProper v (∏ p : Fin 4 × Fin k, fun x : Fin 4 × Fin k → ℤ => heav K (x p)) :=
    isQProper_prod _ _ fun p _ => (isQProperOne_heav v hv).comp_aff (isAff_coord _)
  have hk : ∀ d d' : Fin 4, IsQProper v (∏ c : Fin k, fun x : Fin 4 × Fin k → ℤ =>
      kron K (x (d, c) - x (d', c))) := fun d d' => isQProper_prod _ _ fun c _ =>
    (isQProperOne_kron v hv).comp_aff ((isAff_coord _).sub (isAff_coord _))
  have h3 := (h1.mul h2).mul (((hk 2 (o.castLE (by omega))).mul (hk 3 (o'.castLE (by omega)))).mul
    (isQProper_bilin_aff v ((he 0).const_mul σ) (he 1)))
  refine (congrArg (IsQMultisum v) (funext fun x => ?_)).mp h3.isQMultisum
  simp only [Pi.mul_apply, Finset.prod_apply]
  change topCut K 0 (fun c => x (1, c)) * nonnegCut K x *
    (baseKron K (o.castLE (by omega)) (o'.castLE (by omega)) x * _) = _
  rw [mul_assoc, topCut_eq]
  split_ifs with htop
  swap
  · rw [zero_mul, zero_mul]
  rw [one_mul, one_mul, entryInt, nonnegCut_eq]
  split_ifs with hnn
  swap
  · rw [zero_mul]
  have hsupp : (content fun c => x (1, c)).support ⊆ {0} := by
    intro e he
    rw [Finsupp.mem_support_iff, content_apply] at he
    rw [Finset.mem_singleton]
    by_contra h0
    split_ifs at he with h
    · exact he (by simp [htop ⟨e, h⟩ (Nat.pos_of_ne_zero h0)])
    · exact he rfl
  have hcoord : ∀ d, (((content fun c => x (d, c)) 0 : ℕ) : ℤ) = e d x := by
    intro d
    simp only [e, content_apply]
    split_ifs with h
    · rw [Int.toNat_of_nonneg (hnn _)]
    · rfl
  rw [hR _ _ hsupp, Finsupp.single_apply, hcoord, hcoord, baseKron_eq, one_mul, mul_assoc σ]
  have hpick : ∀ d : Fin 2, ![content fun c => x (0, c), content fun c => x (1, c)] d =
      content fun c => x (d.castLE (by omega), c) := by
    intro d
    fin_cases d <;> rfl
  simp only [hpick]
  by_cases h : (∀ c, x (2, c) = x (o.castLE (by omega), c)) ∧
      ∀ c, x (3, c) = x (o'.castLE (by omega), c)
  · rw [if_pos h, if_pos, one_mul]
    rw [funext h.1, funext h.2]
  · rw [if_neg h, if_neg, zero_mul]
    intro heq
    rw [Prod.ext_iff] at heq
    exact h ⟨fun c => congrFun (content_injOn (fun c => hnn (2, c))
        (fun c => hnn (o.castLE (by omega), c)) heq.1.symm) c,
      fun c => congrFun (content_injOn (fun c => hnn (3, c))
        (fun c => hnn (o'.castLE (by omega), c)) heq.2.symm) c⟩

/-- **The entries of the braiding are multisums of `q`-proper functions.** -/
theorem isQMultisum_entry_symBraid (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsQMultisum v (entryInt (k := k) fun a b => symBraid v a b) := by
  refine isQMultisum_entryInt hv (ε := fun z => z 1 * (z 0 - 1 - z 4))
    (isQProper_bilin_aff v (isAff_coord _)
      (((isAff_coord _).sub (isAff_const 1)).sub (isAff_coord _)))
    (fun i r a b hb hr => ?_) (isQMultisum_entryInt_zero hv 1 1 0 fun a b hb => ?_)
  · rw [symBraid_expansion hv hb hr]
    rfl
  · rw [symBraid, if_pos hb, one_mul]
    rfl

/-- **The entries of the inverse braiding are multisums of `q`-proper functions**; the second
argument is the monomial of the recursion. -/
theorem isQMultisum_entry_symBraidInv (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsQMultisum v (entryInt (k := k) fun a b => symBraidInv v b a) := by
  refine isQMultisum_entryInt hv (ε := fun z => z 0 * (z 2 - z 3) + -z 1 * (z 0 - 1))
    ?_ (fun i r a b hb hr => ?_) (isQMultisum_entryInt_zero hv (-1) 0 1 fun a b hb => ?_)
  · refine (congrArg (IsQProper v) (funext fun z => ?_)).mp
      ((isQProper_bilin_aff v (isAff_coord (0 : Fin 5))
        ((isAff_coord (2 : Fin 5)).sub (isAff_coord 3))).mul
        (isQProper_bilin_aff v (isAff_coord (1 : Fin 5)).neg
          ((isAff_coord (0 : Fin 5)).sub (isAff_const 1))))
    simp [zpow_add]
  · rw [symBraidInv_expansion hv hb hr]
    refine sum_congr rfl fun s _ => ?_
    congr 3
    simp [rootDegree]
    ring_nf
  · rw [symBraidInv, if_pos hb, neg_one_mul]
    rfl

end Homfly.SymColour

end
