/-
Galois transitivity on the fusion parameters of one label set.
-/
import Canon.KazhdanWenzl.FusionParameters
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.BoxRule.YoungDiagram

/-!
# Galois transitivity on fusion parameters

The four families of label sets of the fusion categories are cut out by a bound on the first one
or two columns and one on the first one or two rows. A label set that contains all diagrams with
three boxes determines the two bounds and their kinds, and then any two parameter pairs differ
by an automorphism of `ℂ` and a common sign.

* `TubaWenzl.labelSet`: the four families as one.
* `TubaWenzl.exists_bounds_of_isFusionParameter`: the two relations of a parameter pair are
  those of the bounds of its label set.
* `TubaWenzl.exists_ringEquiv_of_isFusionParameter`: transitivity on parameter pairs.
* `TubaWenzl.exists_ringEquiv_eigenvalues`: transitivity on the eigenvalues of the braiding.
-/

namespace TubaWenzl

open YoungDiagram

/-- The diagrams with at most `N` boxes in the first column, or the first two when `o` holds,
and at most `M` boxes in the first row, or the first two when `o'` holds. -/
def labelSet (o o' : Bool) (N M : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 + (if o then μ.colLen 1 else 0) ≤ N ∧
    μ.rowLen 0 + (if o' then μ.rowLen 1 else 0) ≤ M}

/-- With two columns and two rows bounded the family is the orthogonal one. -/
theorem labelSet_true_true (N M : ℕ) : labelSet true true N M = orthogonalLabels N M := rfl

/-- With two columns and one row bounded the family is the ortho-symplectic one. -/
theorem labelSet_true_false (N M : ℕ) :
    labelSet true false N M = orthoSymplecticLabels N M := by
  ext μ
  simp [labelSet, orthoSymplecticLabels]

/-- With one column and one row bounded the family is the symplectic one. -/
theorem labelSet_false_false (N M : ℕ) : labelSet false false N M = symplecticLabels N M := by
  ext μ
  simp [labelSet, symplecticLabels]

/-- With one column and two rows bounded the family is the transposed ortho-symplectic one. -/
theorem labelSet_false_true (N M : ℕ) :
    labelSet false true N M = transpose '' orthoSymplecticLabels M N := by
  ext μ
  constructor
  · intro hμ
    refine ⟨μ.transpose, ?_, μ.transpose_transpose⟩
    simp only [labelSet, Set.mem_ofPred_eq] at hμ
    simp only [orthoSymplecticLabels, Set.mem_ofPred_eq, colLen_transpose, rowLen_transpose]
    exact ⟨by simpa using hμ.2, by simpa using hμ.1⟩
  · rintro ⟨ν, hν, rfl⟩
    simp only [orthoSymplecticLabels, Set.mem_ofPred_eq] at hν
    simp only [labelSet, Set.mem_ofPred_eq, colLen_transpose, rowLen_transpose]
    exact ⟨by simpa using hν.2, by simpa using hν.1⟩

/-- Transposing exchanges the bounds on columns and rows. -/
theorem transpose_mem_labelSet_iff (o o' : Bool) (N M : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ labelSet o o' N M ↔ μ ∈ labelSet o' o M N := by
  show _ ∧ _ ↔ _ ∧ _
  simp only [colLen_transpose, rowLen_transpose]
  exact and_comm

/-- A column lies in a label set with enough room in the first two rows exactly when it is short
enough. -/
theorem col_mem_labelSet_iff {o o' : Bool} {N M k : ℕ} (h1 : 1 ≤ M) (h2 : o' = true → 2 ≤ M) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∈ labelSet o o' N M ↔ k ≤ N := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  have r := rowLen_one_ofRowLens_singleton k (sortedGE_singleton _)
  have c := colLen_zero_ofRowLens_singleton_le k (sortedGE_singleton _)
  have d := colLen_one_ofRowLens_singleton_le k (sortedGE_singleton _)
  rw [transpose_mem_labelSet_iff]
  show _ ∧ _ ↔ _
  cases o <;> cases o' <;> simp [e, r] at h2 ⊢ <;> omega

/-- The diagram `[2, 1^m]` with `m + 1` boxes in the first column. -/
theorem hook_mem_labelSet_iff {o o' : Bool} {N M m : ℕ} (hM : 3 ≤ M) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈ labelSet o o' N M ↔
      m + 1 + (if o then 1 else 0) ≤ N := by
  have e := rowLen_zero_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have r := rowLen_one_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have c := colLen_zero_ofRowLens_pair_le (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have d := colLen_one_ofRowLens_pair_one_le (m + 1) (sortedGE_pair (Nat.le_add_left 1 m))
  rw [transpose_mem_labelSet_iff]
  show _ ∧ _ ↔ _
  cases o <;> cases o' <;> simp [e, r] <;> omega

/-- The completed label set has no hooks, that is diagrams without the box `(1, 1)`, beyond those
within the bounds. -/
theorem mem_completedLabels_iff_of_notMem {N M : ℕ} {μ : YoungDiagram} (h : (1, 1) ∉ μ) :
    μ ∈ completedLabels N M ↔ μ ∈ labelSet true true N M :=
  or_iff_left fun e => h (mem_iff_lt_colLen.2 (by rw [e.2.1]; exact one_lt_two))

/-- Label sets with the same hooks and with enough room in the rows have the same bound on the
columns. -/
theorem eq_of_labelSet_eq {o o' p p' : Bool} {N M N' M' : ℕ} (hM : 2 ≤ M) (h1 : 1 ≤ M')
    (h2 : p' = true → 2 ≤ M')
    (h : ∀ μ : YoungDiagram, (1, 1) ∉ μ → (μ ∈ labelSet o o' N M ↔ μ ∈ labelSet p p' N' M')) :
    N = N' := by
  have hk : ∀ k, k ≤ N ↔ k ≤ N' := fun k => by
    rw [← col_mem_labelSet_iff (o := o) (o' := o') (M := M) (by omega) (fun _ => hM), h,
      col_mem_labelSet_iff h1 h2]
    simp [mem_transpose, mem_ofRowLens_singleton]
  exact le_antisymm ((hk N).1 le_rfl) ((hk N').2 le_rfl)

/-- Label sets with the same hooks and with at least three rows of room have the same kind of
column bound. -/
theorem kind_eq_of_labelSet_eq {o o' p p' : Bool} {N M : ℕ} (hN : 1 ≤ N) (hM : 3 ≤ M)
    (h : ∀ μ : YoungDiagram, (1, 1) ∉ μ → (μ ∈ labelSet o o' N M ↔ μ ∈ labelSet p p' N M)) :
    o = p := by
  have hk : ∀ m, m + 1 + (if o then 1 else 0) ≤ N ↔ m + 1 + (if p then 1 else 0) ≤ N := fun m => by
    rw [← hook_mem_labelSet_iff (o' := o') hM, h, hook_mem_labelSet_iff hM]
    simp [mem_transpose, mem_ofRowLens_pair]
  have := hk (N - 1)
  cases o <;> cases p <;> simp at this ⊢ <;> omega

/-- A label set with all diagrams of three boxes has both bounds at least `3`. -/
theorem three_le_of_forall_card_three {o o' : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) : 3 ≤ N ∧ 3 ≤ M := by
  have hcol : ∀ {o o' : Bool} {N M : ℕ},
      (∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) → 3 ≤ N := fun {o o' N M} h => by
    have hc : (ofRowLens [3] (sortedGE_singleton 3)).transpose.card = 3 := by
      rw [card_transpose, ofRowLens_singleton, card_hrow]
    have := ((transpose_mem_labelSet_iff o o' N M _).1 (h _ hc)).2
    rw [rowLen_zero_ofRowLens_singleton] at this
    omega
  exact ⟨hcol h3, hcol (o := o') (o' := o) (M := N) fun μ hμ =>
    (transpose_mem_labelSet_iff o o' N M μ).1 (h3 _ (by rw [card_transpose, hμ]))⟩

/-- The relation between `q` and `r` of a bound of either kind. -/
def Bound : Bool → ℕ → ℕ → ℂ → ℂ → Prop
  | true => OrthogonalBound
  | false => SymplecticBound

/-- A relation of either kind is kept when `q` and `r` are negated. -/
theorem Bound.neg {o : Bool} {l N : ℕ} {q r : ℂ} (h : Bound o l N q r) :
    Bound o l N (-q) (-r) := by
  cases o
  · exact ⟨h.1, by rw [h.2, (odd_two_mul_add_one N).neg_pow]⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rcases Nat.even_or_odd N with hN | hN
    · have hodd : Odd (N - 1) := Nat.Even.sub_odd (by omega) hN odd_one
      rcases h3 with h3 | ⟨h4, -⟩
      · exact Or.inl (by rw [hodd.neg_pow, h3])
      · exact absurd hN (Nat.not_even_iff_odd.2 h4)
    · have heven : Even (N - 1) := Nat.Odd.sub_odd hN odd_one
      rcases h3 with h3 | ⟨-, h3⟩
      · exact Or.inr ⟨hN, by rw [heven.neg_pow, h3]⟩
      · exact Or.inl (by rw [heven.neg_pow, h3, neg_neg])

/-- A parameter pair as two relations of given kinds. -/
theorem isFusionParameter_iff {S : Set YoungDiagram} {q r : ℂ} :
    IsFusionParameter S q r ↔ ∃ (l N M : ℕ) (o o' : Bool), IsPrimitiveRoot (q ^ 2) l ∧
      (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧ S = labelSet o o' N M ∧
        Bound o l N q r ∧ Bound o' l M q (-r⁻¹) := by
  constructor
  · rintro ⟨l, N, M, hl, hd, ⟨hS, h⟩ | ⟨hS, h⟩ | ⟨hS, h⟩ | ⟨hS, h⟩⟩
    · exact ⟨l, N, M, true, true, hl, hd, hS, h⟩
    · exact ⟨l, N, M, true, false, hl, hd, hS.trans (labelSet_true_false _ _).symm, h⟩
    · exact ⟨l, N, M, false, true, hl, hd, hS.trans (labelSet_false_true _ _).symm, h⟩
    · exact ⟨l, N, M, false, false, hl, hd, hS.trans (labelSet_false_false _ _).symm, h⟩
  · rintro ⟨l, N, M, o, o', hl, hd, hS, h⟩
    refine ⟨l, N, M, hl, hd, ?_⟩
    cases o <;> cases o'
    · exact Or.inr (Or.inr (Or.inr ⟨hS.trans (labelSet_false_false _ _), h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hS.trans (labelSet_false_true _ _), h⟩))
    · exact Or.inr (Or.inl ⟨hS.trans (labelSet_true_false _ _), h⟩)
    · exact Or.inl ⟨hS, h⟩

/-- Parameter pairs are kept when `q` and `r` are negated. -/
theorem isFusionParameter_neg_neg {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) : IsFusionParameter S (-q) (-r) := by
  obtain ⟨l, N, M, o, o', hl, hd, hS, h₁, h₂⟩ := isFusionParameter_iff.1 h
  refine isFusionParameter_iff.2 ⟨l, N, M, o, o', by rwa [neg_sq], ?_, hS, h₁.neg, ?_⟩
  · rwa [show -r - (-r)⁻¹ = -(r - r⁻¹) by ring, show -q - (-q)⁻¹ = -(q - q⁻¹) by ring,
      neg_div_neg_eq]
  · rw [inv_neg]
    exact h₂.neg

/-- A symplectic relation of a parameter pair has a positive rank. -/
theorem pos_of_symplecticBound {l N : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0)
    (h : SymplecticBound l N q r ∨ SymplecticBound l N q (-r⁻¹)) : 0 < N := by
  refine Nat.pos_of_ne_zero fun h0 => hd ?_
  subst h0
  have hl1 : 1 < l := h.elim (fun h => by have := h.1; omega) fun h => by have := h.1; omega
  have hq : q - q⁻¹ ≠ 0 := fun e => hl.ne_one hl1 (by
    rw [sub_eq_zero] at e
    have h0 : q ≠ 0 := fun h0 => by
      have h1 := hl.pow_eq_one
      rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    rw [sq]
    nth_rw 2 [e]
    exact mul_inv_cancel₀ h0)
  have e : r - r⁻¹ = -(q - q⁻¹) := by
    rcases h with ⟨-, e⟩ | ⟨-, e⟩
    · rw [mul_zero, zero_add, pow_one] at e
      rw [e, inv_neg]
      ring
    · rw [mul_zero, zero_add, pow_one, neg_inj, inv_eq_iff_eq_inv] at e
      rw [e, inv_inv]
      ring
  rw [e, neg_div, div_self hq, neg_add_cancel]

/-- The two relations of a parameter pair are those of the bounds of its label set, with both
bounds at least `3`. -/
theorem exists_bounds_of_isFusionParameter {o o' : Bool} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {q r : ℂ} (h : IsFusionParameter (labelSet o o' N M) q r) :
    ∃ l, IsPrimitiveRoot (q ^ 2) l ∧ Bound o l N q r ∧ Bound o' l M q (-r⁻¹) := by
  obtain ⟨l, N', M', p, p', hl, hd, hS, hb, hb'⟩ := isFusionParameter_iff.1 h
  replace hS : ∀ μ : YoungDiagram, (1, 1) ∉ μ →
      (μ ∈ labelSet o o' N M ↔ μ ∈ labelSet p p' N' M') := fun _ _ => by rw [hS]
  have hT : ∀ μ : YoungDiagram, (1, 1) ∉ μ →
      (μ ∈ labelSet o' o M N ↔ μ ∈ labelSet p' p M' N') := fun μ hμ => by
    rw [← transpose_mem_labelSet_iff o o', ← transpose_mem_labelSet_iff p p',
      hS _ (by rwa [mem_transpose])]
  have hN' : 1 ≤ N' ∧ (p = true → 2 ≤ N') := by
    cases p
    · exact ⟨pos_of_symplecticBound hl hd (Or.inl hb), fun e => by simp at e⟩
    · exact ⟨hb.1.le, fun _ => hb.1⟩
  have hM' : 1 ≤ M' ∧ (p' = true → 2 ≤ M') := by
    cases p'
    · exact ⟨pos_of_symplecticBound hl hd (Or.inr hb'), fun e => by simp at e⟩
    · exact ⟨hb'.1.le, fun _ => hb'.1⟩
  obtain rfl := eq_of_labelSet_eq (by omega) hM'.1 hM'.2 hS
  obtain rfl := eq_of_labelSet_eq (by omega) hN'.1 hN'.2 hT
  obtain rfl := kind_eq_of_labelSet_eq (by omega) hM hS
  obtain rfl := kind_eq_of_labelSet_eq (by omega) hN hT
  exact ⟨l, hl, hb, hb'⟩

/-- The exponent in the relation of a bound. -/
def exponent : Bool → ℕ → ℕ
  | true => fun N => N - 1
  | false => fun N => 2 * N + 1

/-- In the relation of a bound `r` is, up to sign, the power of `q` of its exponent, which is
positive and below `l`, and the sign is fixed unless the bound is orthogonal and odd. -/
theorem Bound.eq_pow {o : Bool} {l N : ℕ} {q r : ℂ} (h : Bound o l N q r) :
    0 < exponent o N ∧ exponent o N < l ∧ (r = q ^ exponent o N ∨ r = -q ^ exponent o N) ∧
      ∀ r', Bound o l N q r' → r' = r ∨ (r' = -r ∧ Even (exponent o N)) := by
  cases o
  · exact ⟨Nat.succ_pos _, h.1, Or.inr h.2, fun r' h' => Or.inl (h'.2.trans h.2.symm)⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Nat.sub_pos_of_lt h1, lt_of_lt_of_le (Nat.sub_lt (by omega) one_pos) h2,
      h3.imp id And.right, fun r' h' => ?_⟩
    have heven : Odd N → Even (N - 1) := fun hN => Nat.Odd.sub_odd hN odd_one
    rcases h3 with rfl | ⟨hN, rfl⟩ <;> rcases h'.2.2 with rfl | ⟨hN', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, heven hN'⟩
    · exact Or.inr ⟨(neg_neg _).symm, heven hN⟩
    · exact Or.inl rfl

/-- Parameter pairs are carried to parameter pairs by automorphisms of `ℂ`. -/
theorem isFusionParameter_ringEquiv {S : Set YoungDiagram} {q r : ℂ}
    (h : IsFusionParameter S q r) (σ : ℂ ≃+* ℂ) : IsFusionParameter S (σ q) (σ r) := by
  obtain ⟨l, N, M, hl, hd, h⟩ := h
  have hO : ∀ {N : ℕ} {x : ℂ}, OrthogonalBound l N q x → OrthogonalBound l N (σ q) (σ x) := by
    rintro N x ⟨h1, h2, rfl | ⟨h3, rfl⟩⟩
    · exact ⟨h1, h2, Or.inl (map_pow σ q _)⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, by rw [map_neg, map_pow]⟩⟩
  have hSp : ∀ {N : ℕ} {x : ℂ}, SymplecticBound l N q x → SymplecticBound l N (σ q) (σ x) := by
    rintro N x ⟨h1, rfl⟩
    exact ⟨h1, by rw [map_neg, map_pow]⟩
  have e : -(σ r)⁻¹ = σ (-r⁻¹) := by rw [map_neg, map_inv₀]
  refine ⟨l, N, M, by rw [← map_pow]; exact hl.map_of_injective σ.injective, ?_, ?_⟩
  · rw [← map_inv₀, ← map_inv₀, ← map_sub, ← map_sub, ← map_div₀, ← map_one σ, ← map_add,
      map_ne_zero_iff σ σ.injective]
    exact hd
  · rw [e]
    rcases h with ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩
    · exact Or.inl ⟨hS, hO h1, hO h2⟩
    · exact Or.inr (Or.inl ⟨hS, hO h1, hSp h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hS, hSp h1, hO h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hS, hSp h1, hSp h2⟩))

/-- The order of `q ^ 2` in a parameter pair is the sum of the two exponents. -/
theorem order_eq_exponent_add {o o' : Bool} {l N M : ℕ} {q r : ℂ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (h : Bound o l N q r) (h' : Bound o' l M q (-r⁻¹)) :
    l = exponent o N + exponent o' M := by
  obtain ⟨he, hel, hr, -⟩ := h.eq_pow
  obtain ⟨hf, hfl, hr', -⟩ := h'.eq_pow
  have hq : q ≠ 0 := fun hq => by
    have h1 := hl.pow_eq_one
    rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hr0 : r ≠ 0 := by
    rcases hr with rfl | rfl <;> simp [hq]
  have h1 : (q ^ 2) ^ (exponent o N + exponent o' M) = 1 := by
    have e : (q ^ exponent o N) ^ 2 = r ^ 2 := by rcases hr with h | h <;> simp only [h, neg_sq]
    have e' : (q ^ exponent o' M) ^ 2 = (r⁻¹) ^ 2 := by
      rw [← neg_sq r⁻¹]
      rcases hr' with h | h <;> simp only [h, neg_sq]
    rw [← pow_mul, mul_comm, pow_mul, pow_add, mul_pow, e, e', ← mul_pow, mul_inv_cancel₀ hr0,
      one_pow]
  obtain ⟨j, hj⟩ := hl.dvd_of_pow_eq_one _ h1
  rcases j with _ | _ | j
  · omega
  · omega
  · exfalso
    nlinarith

/-- **Transitivity.** Two parameter pairs of a label set with all diagrams of three boxes differ
by an automorphism of `ℂ` and a common sign. -/
theorem exists_ringEquiv_of_isFusionParameter {o o' : Bool} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {q r q' r' : ℂ} (h : IsFusionParameter (labelSet o o' N M) q r)
    (h' : IsFusionParameter (labelSet o o' N M) q' r') :
    ∃ σ : ℂ ≃+* ℂ, ∃ δ : ℂ, (δ = 1 ∨ δ = -1) ∧ σ q = δ * q' ∧ σ r = δ * r' := by
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain ⟨l', hl', hc, hc'⟩ := exists_bounds_of_isFusionParameter hN hM h'
  obtain rfl : l' = l := by
    rw [order_eq_exponent_add hl hb hb', order_eq_exponent_add hl' hc hc']
  have hl0 : 0 < l' := lt_trans hb.eq_pow.1 hb.eq_pow.2.1
  have : NeZero l' := ⟨hl0.ne'⟩
  obtain ⟨u, -, hu⟩ := hl.eq_pow_of_pow_eq_one hl'.pow_eq_one
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq_pow hl hl0
    ((hl.pow_iff_coprime hl0 u).1 (hu ▸ hl'))
  rw [hu, map_pow] at hσ
  obtain ⟨δ, hδ, hq, hp⟩ : ∃ δ : ℂ, (δ = 1 ∨ δ = -1) ∧ σ q = δ * q' ∧
      IsFusionParameter (labelSet o o' N M) (δ * q') (δ * r') := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hσ with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, one_mul], by rwa [one_mul, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, neg_one_mul],
        by rw [neg_one_mul, neg_one_mul]; exact isFusionParameter_neg_neg h'⟩
  by_cases hr : σ r = δ * r'
  · exact ⟨σ, δ, hδ, hq, hr⟩
  have hp₁ := isFusionParameter_ringEquiv h σ
  rw [hq] at hp₁
  obtain ⟨m, hm, hd, hd'⟩ := exists_bounds_of_isFusionParameter hN hM hp₁
  obtain ⟨m', hm', he, he'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  obtain rfl : m' = m := hm'.unique hm
  obtain ⟨hne, heven⟩ : δ * r' = -σ r ∧ Even (exponent o N) :=
    (hd.eq_pow.2.2.2 _ he).resolve_left fun e => hr e.symm
  have heven' : Even (exponent o' M) := by
    rcases hd'.eq_pow.2.2.2 _ he' with e | ⟨-, e⟩
    · exact absurd (inv_injective (neg_injective e)).symm hr
    · exact e
  have hm2 : Even m' := order_eq_exponent_add hm hd hd' ▸ heven.add heven'
  set p := δ * q' with hpdef
  have hm0 : 0 < m' := lt_trans hd.eq_pow.1 hd.eq_pow.2.1
  have hpm : p ^ m' = -1 := by
    obtain ⟨j, hj⟩ := hm2
    have h1 : (p ^ m') ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hm.pow_eq_one]
    rcases sq_eq_one_iff.1 h1 with h2 | h2
    · exfalso
      rw [hj, ← two_mul, pow_mul] at h2
      exact hm.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2
    · exact h2
  have hprim : IsPrimitiveRoot p (2 * m') := by
    refine IsPrimitiveRoot.mk_of_lt p (by omega) ?_ fun j hj0 hj h1 => ?_
    · rw [mul_comm, pow_mul, hpm, neg_one_sq]
    · have h2 : (p ^ 2) ^ j = 1 := by rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
      obtain ⟨i, hi⟩ := hm.dvd_of_pow_eq_one _ h2
      obtain rfl : i = 1 := by
        rcases i with _ | _ | i
        · simp at hi; omega
        · rfl
        · rw [hi] at hj; nlinarith
      rw [mul_one] at hi
      rw [hi, hpm] at h1
      norm_num at h1
  have hco : (m' + 1).Coprime (2 * m') := by
    refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 hm2.add_one) ?_
    simp
  obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_pow hprim (by omega) hco
  rw [pow_succ, hpm, neg_one_mul] at hτ
  refine ⟨σ.trans τ, -δ, hδ.symm.imp (fun e => by rw [e, neg_neg]) (fun e => by rw [e]), ?_, ?_⟩
  · rw [RingEquiv.trans_apply, hq, hτ, hpdef, neg_mul]
  · have e : τ (σ r) = σ r := by
      rcases hd.eq_pow.2.2.1 with e | e <;> rw [e] <;>
        simp only [map_neg, map_pow, hτ, heven.neg_pow]
    rw [RingEquiv.trans_apply, e, neg_mul, hne, neg_neg]

/-- Any two triples of eigenvalues of fusion parameters of a label set with all diagrams of
three boxes differ by an automorphism of `ℂ` and a fourth root of unity. -/
theorem exists_ringEquiv_eigenvalues {o o' : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) {q r γ q' r' γ' : ℂ}
    (hγ : γ = 1 ∨ γ = Complex.I) (hγ' : γ' = 1 ∨ γ' = Complex.I)
    (h : IsFusionParameter (labelSet o o' N M) q r ∨
      IsFusionParameter (labelSet o o' N M) (-q) (-r))
    (h' : IsFusionParameter (labelSet o o' N M) q' r' ∨
      IsFusionParameter (labelSet o o' N M) (-q') (-r')) :
    ∃ (σ : ℂ ≃+* ℂ) (ξ : ℂˣ), ξ ^ 4 = 1 ∧ γ' * q' = ξ * σ.symm (γ * q) ∧
      -γ' * q'⁻¹ = ξ * σ.symm (-γ * q⁻¹) ∧ γ' * r'⁻¹ = ξ * σ.symm (γ * r⁻¹) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  have both : ∀ {q r : ℂ}, IsFusionParameter (labelSet o o' N M) q r ∨
      IsFusionParameter (labelSet o o' N M) (-q) (-r) →
      IsFusionParameter (labelSet o o' N M) q r := fun {q r} h =>
    h.elim id fun h => by simpa only [neg_neg] using isFusionParameter_neg_neg h
  obtain ⟨τ, δ, hδ, hq, hr⟩ := exists_ringEquiv_of_isFusionParameter hN hM (both h) (both h')
  have four : ∀ {x : ℂ}, x = 1 ∨ x = Complex.I → x ^ 4 = 1 := fun {x} hx => by
    rcases hx with rfl | rfl
    · exact one_pow 4
    · exact Complex.I_pow_four
  have hγ0 : τ γ ≠ 0 := by
    rw [map_ne_zero_iff τ τ.injective]
    rcases hγ with rfl | rfl
    exacts [one_ne_zero, Complex.I_ne_zero]
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  have hγ'0 : γ' ≠ 0 := by
    rcases hγ' with rfl | rfl
    exacts [one_ne_zero, Complex.I_ne_zero]
  have hδi : δ⁻¹ = δ := by rcases hδ with rfl | rfl <;> norm_num
  refine ⟨τ.symm, Units.mk0 (γ' * δ / τ γ) (div_ne_zero (mul_ne_zero hγ'0 hδ0) hγ0), ?_, ?_, ?_,
    ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow, mul_pow, ← map_pow,
      four hγ, four hγ', map_one, div_one, one_mul]
    rcases hδ with rfl | rfl <;> norm_num
  all_goals
    simp only [RingEquiv.symm_symm, Units.val_mk0, map_mul, map_neg, map_inv₀, hq, hr, mul_inv,
      hδi]
    field_simp
    rcases hδ with rfl | rfl <;> ring

end TubaWenzl
