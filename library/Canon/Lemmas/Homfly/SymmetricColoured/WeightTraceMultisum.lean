/-
The weight traces of braid words on symmetric powers are multisums of `q`-proper functions.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidEntries

/-!
# The weight traces of braid words are multisums

A letter acts on the states of `r` colours by an entry of the braiding and Kronecker deltas on the
other strands, so its entries are multisums of `q`-proper functions.  A word is composed by
summing over the intermediate state, which lies in a finite box because the letters preserve the
content, and the trace at given content and strand size is one more such sum.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isQMultisum_wordInt`: the entries of a braid word;
* `Homfly.SymColour.exists_isQMultisum_weightTraceInt`: the weight traces, as functions of the
  number of boxes of a strand and the content.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] {v : Kˣ} {k r : ℕ}

/-- The states of the strands of a matrix of occupation numbers. -/
def stateMono (f : Fin k × Fin r → ℤ) (j : Fin k) : ℕ →₀ ℕ :=
  content fun c => f (j, c)

/-- Non-negative matrices with the same states are equal. -/
theorem stateMono_injOn {f g : Fin k × Fin r → ℤ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (h : stateMono f = stateMono g) : f = g := by
  funext p
  exact congrFun (content_injOn (fun c => hf (p.1, c)) (fun c => hg (p.1, c)) (congrFun h p.1)) p.2

/-- The two strands of a letter are different. -/
theorem siteLeft_ne_siteRight (l : Fin (k - 1) × Bool) :
    (siteLeft l : Fin k) ≠ siteRight l := by
  simp [siteLeft, siteRight, Fin.ext_iff]

variable (v) in
/-- The action of a letter on a pair of monomials. -/
def sitePair (l : Fin (k - 1) × Bool) (x y : ℕ →₀ ℕ) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K :=
  if l.2 then symBraid v x y else symBraidInv v x y

/-- The action of a letter on a pair preserves the content. -/
theorem sitePair_content (l : Fin (k - 1) × Bool) (x y : ℕ →₀ ℕ) :
    sitePair v l x y ∈
      Finsupp.supported K K {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) | p.1 + p.2 = x + y} := by
  unfold sitePair
  split_ifs
  · exact symBraid_content x y
  · exact symBraidInv_content x y

/-- The image of a basis state under a letter. -/
theorem symSite_single (l : Fin (k - 1) × Bool) (f : Fin k → ℕ →₀ ℕ) :
    symSite v l (Finsupp.single f 1) = Finsupp.mapDomain
      (fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) =>
        Function.update (Function.update f (siteLeft l) p.1) (siteRight l) p.2)
      (sitePair v l (f (siteLeft l)) (f (siteRight l))) := by
  simp [symSite, sitePair, Finsupp.linearCombination_single]

/-- The entries of a letter. -/
theorem symSite_single_apply (l : Fin (k - 1) × Bool) (f h : Fin k → ℕ →₀ ℕ) :
    symSite v l (Finsupp.single f 1) h =
      if ∀ j, j ≠ siteLeft l → j ≠ siteRight l → h j = f j then
        sitePair v l (f (siteLeft l)) (f (siteRight l)) (h (siteLeft l), h (siteRight l))
      else 0 := by
  classical
  have hne := siteLeft_ne_siteRight l
  set upd := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) =>
    Function.update (Function.update f (siteLeft l) p.1) (siteRight l) p.2 with hupd
  have hinj : Function.Injective upd := by
    intro p p' hp
    refine Prod.ext ?_ ?_
    · simpa [hupd, hne] using congrFun hp (siteLeft l)
    · simpa [hupd] using congrFun hp (siteRight l)
  rw [symSite_single, ← hupd]
  split_ifs with h0
  · have : h = upd (h (siteLeft l), h (siteRight l)) := by
      funext j
      by_cases h1 : j = siteRight l
      · subst h1
        simp [hupd]
      · by_cases h2 : j = siteLeft l
        · subst h2
          simp [hupd, h1]
        · simp [hupd, h1, h2, h0 j h2 h1]
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply hinj]
  · refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ => h0 fun j h2 h1 => ?_
    rw [← hp]
    simp [hupd, h1, h2]

/-- A state in the image of a letter has colours and column sums bounded by those of the original
state. -/
theorem le_sum_of_symSite_ne_zero (l : Fin (k - 1) × Bool) (f h : Fin k → ℕ →₀ ℕ)
    (hne : symSite v l (Finsupp.single f 1) h ≠ 0) (j : Fin k) (c : ℕ) :
    h j c ≤ ∑ i, f i c := by
  rw [symSite_single_apply] at hne
  split_ifs at hne with h0
  swap
  · exact absurd rfl hne
  have hc := sitePair_content (v := v) l (f (siteLeft l)) (f (siteRight l))
    (Finsupp.mem_support_iff.2 hne)
  have hc' : h (siteLeft l) c + h (siteRight l) c = f (siteLeft l) c + f (siteRight l) c := by
    have := DFunLike.congr_fun hc c
    simpa using this
  have hpair : f (siteLeft l) c + f (siteRight l) c ≤ ∑ i, f i c :=
    Finset.add_le_sum (f := fun i => f i c) (fun i _ => Nat.zero_le _) (mem_univ _) (mem_univ _)
      (siteLeft_ne_siteRight l)
  by_cases h1 : j = siteLeft l
  · subst h1
    omega
  · by_cases h2 : j = siteRight l
    · subst h2
      omega
    · rw [h0 j h1 h2]
      exact single_le_sum (f := fun i => f i c) (fun i _ => Nat.zero_le _) (mem_univ j)

/-- The variables of the entry of a letter: the moved monomial, the monomial of the recursion and
the two results. -/
def letterVars (l : Fin (k - 1) × Bool) (p : Fin 4 × Fin r) :
    (Fin k × Fin r) ⊕ (Fin k × Fin r) :=
  ![Sum.inl (if l.2 then siteLeft l else siteRight l, p.2),
    Sum.inl (if l.2 then siteRight l else siteLeft l, p.2),
    Sum.inr (siteLeft l, p.2), Sum.inr (siteRight l, p.2)] p.1

variable (v) in
/-- The map of pairs of monomials of a letter, the monomial of the recursion second. -/
def letterMap (l : Fin (k - 1) × Bool) (a b : ℕ →₀ ℕ) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K :=
  if l.2 then symBraid v a b else symBraidInv v b a

variable (v) in
/-- The entries of a letter as a function of two matrices of integers. -/
def letterInt (l : Fin (k - 1) × Bool) (z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ) : K :=
  entryInt (letterMap v l) (fun p => z (letterVars l p)) *
    ∏ p : Fin k × Fin r, if p.1 ≠ siteLeft l ∧ p.1 ≠ siteRight l then
      kron K (z (Sum.inr p) - z (Sum.inl p)) else 1

/-- The entries of a letter are multisums of `q`-proper functions. -/
theorem isQMultisum_letterInt (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (l : Fin (k - 1) × Bool) :
    IsQMultisum v (letterInt (r := r) v l) := by
  have h1 : IsQMultisum v (entryInt (k := r) (letterMap v l)) := by
    by_cases h : l.2
    · have : letterMap v l = fun a b => symBraid v a b := by
        funext a b
        simp [letterMap, h]
      rw [this]
      exact isQMultisum_entry_symBraid hv
    · have : letterMap v l = fun a b => symBraidInv v b a := by
        funext a b
        simp [letterMap, h]
      rw [this]
      exact isQMultisum_entry_symBraidInv hv
  have h2 : IsQProper v (∏ p : Fin k × Fin r,
      fun z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ =>
        if p.1 ≠ siteLeft l ∧ p.1 ≠ siteRight l then kron K (z (Sum.inr p) - z (Sum.inl p))
        else 1) := by
    refine isQProper_prod _ _ fun p _ => ?_
    split_ifs
    · exact (isQProperOne_kron v hv).comp_aff ((isAff_coord _).sub (isAff_coord _))
    · exact isQProper_const v 1
  refine (congrArg (IsQMultisum v) (funext fun z => ?_)).mp
    ((h1.comp_aff (g := fun p (z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ) =>
      z (letterVars l p)) fun p => isAff_coord _).mul_isQProper h2)
  simp [letterInt, Finset.prod_apply]

/-- The entries of a letter at non-negative matrices. -/
theorem letterInt_eq (l : Fin (k - 1) × Bool) {f h : Fin k × Fin r → ℤ} (hf : ∀ p, 0 ≤ f p)
    (hh : ∀ p, 0 ≤ h p) :
    letterInt v l (Sum.elim f h) =
      symSite v l (Finsupp.single (stateMono f) 1) (stateMono h) := by
  classical
  have hprod : (∏ p : Fin k × Fin r, if p.1 ≠ siteLeft l ∧ p.1 ≠ siteRight l then
      kron K (h p - f p) else 1) =
      if ∀ j, j ≠ siteLeft l → j ≠ siteRight l → stateMono h j = stateMono f j then 1 else 0 := by
    split_ifs with h0
    · refine prod_eq_one fun p _ => ?_
      split_ifs with h1
      · have := congrFun (content_injOn (fun c => hh (p.1, c)) (fun c => hf (p.1, c))
          (h0 p.1 h1.1 h1.2)) p.2
        simp [this, kron]
      · rfl
    · push Not at h0
      obtain ⟨j, hj1, hj2, hne⟩ := h0
      obtain ⟨c, hc⟩ := Function.ne_iff.1
        (fun heq : (fun c => h (j, c)) = fun c => f (j, c) => hne (congrArg content heq))
      exact prod_eq_zero (mem_univ (j, c))
        (by simp [hj1, hj2, kron, sub_ne_zero.2 hc])
  rw [symSite_single_apply, letterInt, entryInt, if_pos ?_]
  · simp only [Sum.elim_inl, Sum.elim_inr, hprod, mul_ite, mul_one, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    by_cases h : l.2 <;> simp [sitePair, letterMap, letterVars, stateMono, h]
  · rintro ⟨d, c⟩
    fin_cases d <;> simp [letterVars, hf _, hh _]

variable (v) in
/-- The entries of a braid word as a function of two matrices of integers, zero if one entry is
negative. -/
def wordInt (w : List (Fin (k - 1) × Bool)) (z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ) : K :=
  if ∀ p, 0 ≤ z p then
    symWord v w (Finsupp.single (stateMono fun p => z (Sum.inl p)) 1)
      (stateMono fun p => z (Sum.inr p))
  else 0

/-- The cutoff of the intermediate state by the column sums of the first state. -/
def columnCut (K : Type*) [Field K]
    (z : ((Fin k × Fin r) ⊕ (Fin k × Fin r)) ⊕ (Fin k × Fin r) → ℤ) : K :=
  nonnegCut K (fun p => z (Sum.inl p)) * nonnegCut K (fun p => z (Sum.inr p)) *
    ∏ p : Fin k × Fin r, heav K ((∑ j, z (Sum.inl (Sum.inl (j, p.2)))) - z (Sum.inr p))

/-- Where the cutoff does not vanish the intermediate state is in a box. -/
theorem columnCut_ne_zero {z : ((Fin k × Fin r) ⊕ (Fin k × Fin r)) ⊕ (Fin k × Fin r) → ℤ}
    (h : columnCut K z ≠ 0) : (∀ p, 0 ≤ z (Sum.inl p)) ∧ ∀ p : Fin k × Fin r,
      0 ≤ z (Sum.inr p) ∧ z (Sum.inr p) ≤ ∑ j, z (Sum.inl (Sum.inl (j, p.2))) := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h3 := right_ne_zero_of_mul h
  refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
  · by_contra hcon
    exact h1 (by rw [nonnegCut_eq, if_neg hcon])
  · by_contra hcon
    exact h2 (by rw [nonnegCut_eq, if_neg fun hall => hcon (hall p)])
  · by_contra hcon
    exact h3 (prod_eq_zero (mem_univ p) (if_neg (by omega)))

/-- **The entries of a braid word are multisums of `q`-proper functions.** -/
theorem isQMultisum_wordInt (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    (w : List (Fin (k - 1) × Bool)) : IsQMultisum v (wordInt (r := r) v w) := by
  classical
  induction w with
  | nil =>
    have h1 : IsQProper v (∏ p : (Fin k × Fin r) ⊕ (Fin k × Fin r),
        fun z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ => heav K (z p)) :=
      isQProper_prod _ _ fun p _ => (isQProperOne_heav v hv).comp_aff (isAff_coord _)
    have h2 : IsQProper v (∏ p : Fin k × Fin r,
        fun z : (Fin k × Fin r) ⊕ (Fin k × Fin r) → ℤ =>
          kron K (z (Sum.inr p) - z (Sum.inl p))) :=
      isQProper_prod _ _ fun p _ =>
        (isQProperOne_kron v hv).comp_aff ((isAff_coord _).sub (isAff_coord _))
    refine (congrArg (IsQMultisum v) (funext fun z => ?_)).mp (h1.mul h2).isQMultisum
    simp only [Pi.mul_apply, Finset.prod_apply]
    change nonnegCut K z * _ = _
    rw [nonnegCut_eq, wordInt]
    split_ifs with hz
    swap
    · rw [zero_mul]
    rw [one_mul, symWord, LinearMap.id_apply, Finsupp.single_apply]
    split_ifs with heq
    · have := stateMono_injOn (fun p => hz (Sum.inl p)) (fun p => hz (Sum.inr p)) heq
      exact prod_eq_one fun p _ => by simp [congrFun this p, kron]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1
        (fun h : (fun p => z (Sum.inr p)) = fun p => z (Sum.inl p) => heq (by rw [h]))
      exact prod_eq_zero (mem_univ p) (by simp [kron, sub_ne_zero.2 hp])
  | cons l w ih =>
    let W := Fin k × Fin r
    have hL := (isQMultisum_letterInt (r := r) hv l).comp_reindex
      (Sum.elim (fun p => Sum.inl (Sum.inl p)) Sum.inr : W ⊕ W → (W ⊕ W) ⊕ W)
    have hW := ih.comp_reindex
      (Sum.elim Sum.inr (fun p => Sum.inl (Sum.inr p)) : W ⊕ W → (W ⊕ W) ⊕ W)
    have hC : IsQProper v (columnCut (k := k) (r := r) K) := by
      have hh : ∀ {f : ((W ⊕ W) ⊕ W → ℤ) → ℤ}, IsAff f → IsQProper v fun z => heav K (f z) :=
        fun hf => (isQProperOne_heav v hv).comp_aff hf
      have h1 : IsQProper v (∏ p : W ⊕ W, fun z : (W ⊕ W) ⊕ W → ℤ => heav K (z (Sum.inl p))) :=
        isQProper_prod _ _ fun p _ => hh (isAff_coord _)
      have h2 : IsQProper v (∏ p : W, fun z : (W ⊕ W) ⊕ W → ℤ => heav K (z (Sum.inr p))) :=
        isQProper_prod _ _ fun p _ => hh (isAff_coord _)
      have h3 : IsQProper v (∏ p : W, fun z : (W ⊕ W) ⊕ W → ℤ =>
          heav K ((∑ j, z (Sum.inl (Sum.inl (j, p.2)))) - z (Sum.inr p))) :=
        isQProper_prod _ _ fun p _ =>
          hh ((isAff_sum _ _ fun j _ => isAff_coord _).sub (isAff_coord _))
      refine (congrArg (IsQProper v) (funext fun z => ?_)).mp ((h1.mul h2).mul h3)
      simp [columnCut, nonnegCut, Finset.prod_apply, W]
    let H : (W ⊕ W → ℤ) → Finset (W → ℤ) := fun z =>
      Fintype.piFinset fun p => Finset.Icc 0 (∑ j, z (Sum.inl (j, p.2)))
    have hfin : ∀ z : W ⊕ W → ℤ,
        Function.support (fun y : W → ℤ => columnCut K (Sum.elim z y)) ⊆ ↑(H z) := by
      intro z y hy
      obtain ⟨-, h2⟩ := columnCut_ne_zero (Function.mem_support.1 hy)
      simp only [H, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun p => h2 p
    refine (congrArg (IsQMultisum v) (funext fun z => ?_)).mp
      ((hL.mul hW).finsum_mul hC fun z => (H z).finite_toSet.subset (hfin z))
    rw [finsum_eq_sum_of_support_subset _ (s := H z) fun y hy => hfin z
      (right_ne_zero_of_mul (Function.mem_support.1 hy))]
    rw [wordInt]
    split_ifs with hz
    swap
    · refine sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
      simp only [columnCut, nonnegCut_eq, Sum.elim_inl, if_neg hz, zero_mul]
    set f : W → ℤ := fun p => z (Sum.inl p) with hf
    set S := symSite v l (Finsupp.single (stateMono f) 1) with hS
    have hy : ∀ y ∈ H z, ∀ p, 0 ≤ y p := fun y hy p =>
      (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy p)).1
    have hsub : S.support ⊆ (H z).image stateMono := by
      intro u hu
      have hb := le_sum_of_symSite_ne_zero l (stateMono f) u (Finsupp.mem_support_iff.1 hu)
      refine mem_image.2 ⟨fun p => (u p.1 p.2 : ℤ), ?_, ?_⟩
      · simp only [H, Fintype.mem_piFinset, Finset.mem_Icc]
        intro p
        refine ⟨Int.natCast_nonneg _, ?_⟩
        have h1 := hb p.1 p.2
        simp only [stateMono, content_apply_fin] at h1
        refine (Int.ofNat_le.2 h1).trans_eq ?_
        push_cast
        exact sum_congr rfl fun j _ => Int.toNat_of_nonneg (hz _)
      · funext j
        ext c
        rw [stateMono, content_apply]
        split_ifs with hc
        · simp
        · have h1 := hb j c
          simp only [stateMono, content_apply_of_le _ (not_lt.1 hc)] at h1
          simp only [sum_const_zero] at h1
          omega
    have hdec : symWord v w S = ∑ y ∈ H z,
        S (stateMono y) • symWord v w (Finsupp.single (stateMono y) 1) := by
      conv_lhs => rw [← Finsupp.sum_single S, Finsupp.sum_of_support_subset S hsub _ (by simp),
        sum_image fun y h1 y' h2 h => stateMono_injOn (hy y h1) (hy y' h2) h, map_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [symWord, LinearMap.comp_apply, ← hS, hdec, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun y hyH => ?_
    have hcut : columnCut K (Sum.elim z y) = 1 := by
      simp only [columnCut, nonnegCut_eq, Sum.elim_inl, Sum.elim_inr, if_pos hz, one_mul]
      rw [if_pos (hy y hyH), one_mul]
      exact prod_eq_one fun p _ =>
        if_pos (sub_nonneg.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hyH p)).2)
    simp only [hcut, mul_one]
    rw [Finsupp.smul_apply, smul_eq_mul, hS,
      ← letterInt_eq l (fun p => hz (Sum.inl p)) (hy y hyH)]
    congr 1
    · congr 1
      funext p
      rcases p with p | p <;> rfl
    · rw [wordInt, if_pos]
      · rfl
      · rintro (p | p)
        · exact hy y hyH p
        · exact hz (Sum.inr p)

/-- The sum of the natural numbers of non-negative integers. -/
theorem sum_toNat {α : Type*} [Fintype α] {g : α → ℤ} (hg : ∀ i, 0 ≤ g i) :
    ∑ i, (g i).toNat = (∑ i, g i).toNat := by
  refine Int.ofNat_inj.1 ?_
  rw [Nat.cast_sum, Int.toNat_of_nonneg (sum_nonneg fun i _ => hg i)]
  exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hg i)

/-- The cutoff of the trace: the strand sizes, the content and a finite box. -/
def traceCut (K : Type*) [Field K] (z : Option (Fin r) ⊕ (Fin k × Fin r) → ℤ) : K :=
  (∏ j : Fin k, kron K ((∑ c, z (Sum.inr (j, c))) - z (Sum.inl none))) *
    (∏ c : Fin r, kron K ((∑ j, z (Sum.inr (j, c))) - z (Sum.inl (some c)))) *
      ∏ p : Fin k × Fin r, heav K (z (Sum.inr p)) * heav K (z (Sum.inl (some p.2)) - z (Sum.inr p))

/-- The value of the cutoff of the trace. -/
theorem traceCut_eq (z : Option (Fin r) ⊕ (Fin k × Fin r) → ℤ) :
    traceCut K z = if (∀ j, ∑ c, z (Sum.inr (j, c)) = z (Sum.inl none)) ∧
      (∀ c, ∑ j, z (Sum.inr (j, c)) = z (Sum.inl (some c))) ∧
        ∀ p : Fin k × Fin r, 0 ≤ z (Sum.inr p) ∧ z (Sum.inr p) ≤ z (Sum.inl (some p.2))
      then 1 else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [traceCut, prod_eq_one fun j _ => by simp [kron, h1 j],
      prod_eq_one fun c _ => by simp [kron, h2 c],
      prod_eq_one fun p _ => by simp [heav, (h3 p).1, (h3 p).2]]
    simp
  · rw [traceCut, mul_eq_zero, mul_eq_zero]
    rcases not_and_or.1 h with h1 | h1
    · obtain ⟨j, hj⟩ := not_forall.1 h1
      exact Or.inl (Or.inl (prod_eq_zero (mem_univ j) (by simp [kron, sub_ne_zero.2 hj])))
    rcases not_and_or.1 h1 with h2 | h2
    · obtain ⟨c, hc⟩ := not_forall.1 h2
      exact Or.inl (Or.inr (prod_eq_zero (mem_univ c) (by simp [kron, sub_ne_zero.2 hc])))
    · obtain ⟨p, hp⟩ := not_forall.1 h2
      refine Or.inr (prod_eq_zero (mem_univ p) ?_)
      rcases not_and_or.1 hp with h' | h'
      · simp [heav, h']
      · simp [heav, h']

/-- **The weight traces of a braid word are multisums of `q`-proper functions** of the number of
boxes of a strand and of the content. -/
theorem exists_isQMultisum_weightTraceInt (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    (w : List (Fin (k - 1) × Bool)) (r : ℕ) :
    ∃ F : (Option (Fin r) → ℤ) → K, IsQMultisum v F ∧
      ∀ (n : ℕ) (c : Fin r → ℤ),
        F (fun o => o.elim (n : ℤ) c) = weightTraceInt v n w c := by
  classical
  let W := Fin k × Fin r
  have hW := (isQMultisum_wordInt (r := r) hv w).comp_reindex
    (Sum.elim Sum.inr Sum.inr : W ⊕ W → Option (Fin r) ⊕ W)
  have hC : IsQProper v (traceCut (k := k) (r := r) K) := by
    have h1 : IsQProper v (∏ j : Fin k, fun z : Option (Fin r) ⊕ W → ℤ =>
        kron K ((∑ c, z (Sum.inr (j, c))) - z (Sum.inl none))) :=
      isQProper_prod _ _ fun j _ => (isQProperOne_kron v hv).comp_aff
        ((isAff_sum _ _ fun c _ => isAff_coord _).sub (isAff_coord _))
    have h2 : IsQProper v (∏ c : Fin r, fun z : Option (Fin r) ⊕ W → ℤ =>
        kron K ((∑ j, z (Sum.inr (j, c))) - z (Sum.inl (some c)))) :=
      isQProper_prod _ _ fun c _ => (isQProperOne_kron v hv).comp_aff
        ((isAff_sum _ _ fun j _ => isAff_coord _).sub (isAff_coord _))
    have h3 : IsQProper v (∏ p : W, fun z : Option (Fin r) ⊕ W → ℤ =>
        heav K (z (Sum.inr p)) * heav K (z (Sum.inl (some p.2)) - z (Sum.inr p))) :=
      isQProper_prod _ _ fun p _ => ((isQProperOne_heav v hv).comp_aff (isAff_coord _)).mul
        ((isQProperOne_heav v hv).comp_aff ((isAff_coord _).sub (isAff_coord _)))
    refine (congrArg (IsQProper v) (funext fun z => ?_)).mp ((h1.mul h2).mul h3)
    simp [traceCut, Finset.prod_apply, W]
  let H : (Option (Fin r) → ℤ) → Finset (W → ℤ) := fun z =>
    Fintype.piFinset fun p => Finset.Icc 0 (z (some p.2))
  have hfin : ∀ z : Option (Fin r) → ℤ,
      Function.support (fun y : W → ℤ => traceCut K (Sum.elim z y)) ⊆ ↑(H z) := by
    intro z y hy
    rw [Function.mem_support, traceCut_eq] at hy
    obtain ⟨-, -, h3⟩ := (ite_ne_right_iff.1 hy).1
    simp only [H, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun p => h3 p
  refine ⟨_, hW.finsum_mul hC fun z => (H z).finite_toSet.subset (hfin z), fun n c => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := H _) fun y hy => hfin _
    (right_ne_zero_of_mul (Function.mem_support.1 hy))]
  have hcut : ∀ y : W → ℤ, traceCut K (Sum.elim (fun o => o.elim (n : ℤ) c) y) =
      if (∀ j, ∑ e, y (j, e) = n) ∧ (∀ e, ∑ j, y (j, e) = c e) ∧
        ∀ p : W, 0 ≤ y p ∧ y p ≤ c p.2 then 1 else 0 := fun y => by
    rw [traceCut_eq]
    rfl
  simp only [hcut, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  rw [weightTraceInt]
  split_ifs with hc
  swap
  · obtain ⟨c₀, hc₀⟩ := not_forall.1 hc
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨-, -, h2, h3⟩ := mem_filter.1 hy
    have h4 : (0 : ℤ) ≤ ∑ j, y (j, c₀) := sum_nonneg fun j _ => (h3 (j, c₀)).1
    exact absurd (h2 c₀ ▸ h4) hc₀
  rw [weightTrace]
  refine sum_nbij' (fun y => stateMono y) (fun u p => (u p.1 p.2 : ℤ))
    (fun y hy => ?_) (fun u hu => ?_) (fun y hy => ?_) (fun u hu => ?_) (fun y hy => ?_)
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun _ _ => mem_univ _⟩, fun j => ?_⟩
    · ext e
      rw [Finsupp.finsetSum_apply]
      by_cases he : e < r
      · simp only [stateMono, content_apply, dif_pos he]
        rw [← h2 ⟨e, he⟩]
        exact sum_toNat fun j => (h3 (j, ⟨e, he⟩)).1
      · simp only [stateMono, content_apply, dif_neg he, sum_const_zero]
    · have hs : (stateMono y j).support ⊆ range r := fun e he => by
        by_contra hcon
        exact Finsupp.mem_support_iff.1 he (content_apply_of_le _ (by simpa using hcon))
      rw [Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl),
        ← Fin.sum_univ_eq_sum_range (fun e => stateMono y j e)]
      simp only [stateMono, content_apply_fin]
      rw [sum_toNat fun e => (h3 (j, e)).1, h1 j, Int.toNat_natCast]
  · obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    have hsum := (mem_piAntidiag.1 hu1).1
    have hcol : ∀ e, ∑ j, u j e = content c e := fun e => by
      rw [← Finsupp.finsetSum_apply, hsum]
    have hcol' : ∀ e : Fin r, ∑ j, (u j e : ℤ) = c e := fun e => by
      rw [← Nat.cast_sum, hcol, content_apply_fin, Int.toNat_of_nonneg (hc e)]
    refine mem_filter.2 ⟨?_, fun j => ?_, hcol', fun p => ⟨Int.natCast_nonneg _, ?_⟩⟩
    · simp only [H, Fintype.mem_piFinset, Finset.mem_Icc, Option.elim]
      exact fun p => ⟨Int.natCast_nonneg _, hcol' p.2 ▸
        single_le_sum (f := fun j => (u j p.2 : ℤ)) (fun i _ => Int.natCast_nonneg _) (mem_univ _)⟩
    · have hs : (u j).support ⊆ range r := fun e he => by
        by_contra hcon
        have h0 := hcol e
        rw [content_apply_of_le _ (by simpa using hcon)] at h0
        exact Finsupp.mem_support_iff.1 he ((sum_eq_zero_iff.1 h0) j (mem_univ _))
      have h5 := hu2 j
      rw [Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl),
        ← Fin.sum_univ_eq_sum_range (fun e => u j e)] at h5
      rw [← Nat.cast_sum, h5]
    · exact hcol' p.2 ▸
        single_le_sum (f := fun j => (u j p.2 : ℤ)) (fun i _ => Int.natCast_nonneg _) (mem_univ _)
  · obtain ⟨-, -, -, h3⟩ := mem_filter.1 hy
    funext p
    simp only [stateMono, content_apply_fin]
    exact Int.toNat_of_nonneg (h3 p).1
  · obtain ⟨hu1, -⟩ := mem_filter.1 hu
    funext j
    ext e
    rw [stateMono, content_apply]
    split_ifs with he
    · simp
    · have h0 : ∑ j, u j e = 0 := by
        rw [← Finsupp.finsetSum_apply, (mem_piAntidiag.1 hu1).1,
          content_apply_of_le _ (not_lt.1 he)]
      exact ((sum_eq_zero_iff.1 h0) j (mem_univ _)).symm
  · obtain ⟨-, -, -, h3⟩ := mem_filter.1 hy
    rw [wordInt, if_pos]
    · rfl
    · rintro (p | p) <;> exact (h3 p).1

end Homfly.SymColour

end
