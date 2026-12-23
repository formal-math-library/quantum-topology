import Canon.CategoryTheory.Enriched.ChainComplexDG
import Canon.InfinityCat.DifferentialGradedNerve

/-!
# The components of a simplex of the nerve of chain complexes

A simplex of the differential graded nerve of chain complexes is a family of cochains, one for
each chain of vertices.  Reading its differentials as the values on chains with a single vertex,
the defining equations of the simplex become one equation between morphisms of the underlying
category for every weakly increasing sequence: the signed sum of the composites at its entries is
the signed sum of the values on the sequences with an interior entry deleted.

Sequences are functions on the natural numbers of which only the first entries are read, so that
no index arithmetic enters the types.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Preadditive A] {n : ℕ}

/-- The sequence is weakly increasing up to its `k`-th entry. -/
def IsMonotoneUpTo (c : ℕ → Fin (n + 1)) (k : ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ k → c i ≤ c j

/-- The enumeration of the natural numbers other than `t`. -/
def skip (t i : ℕ) : ℕ := if i < t then i else i + 1

/-- The shift of a sequence by `t`. -/
def shiftBy {α : Type*} (c : ℕ → α) (t : ℕ) : ℕ → α := fun i => c (t + i)

/-- The sign `(-1)^j`. -/
def sign (j : ℕ) : ℤ := (-1) ^ j

/-- The sign of `0` is `1`. -/
@[simp] theorem sign_zero : sign 0 = 1 := rfl

/-- The signs alternate. -/
theorem sign_succ (j : ℕ) : sign (j + 1) = -sign j := by simp [sign, pow_succ]

/-- The signs turn addition into multiplication. -/
theorem sign_add (i j : ℕ) : sign (i + j) = sign i * sign j := pow_add _ _ _

/-- A sign squares to `1`. -/
@[simp] theorem sign_mul_self (j : ℕ) : sign j * sign j = 1 := by
  rw [← sign_add, sign, Even.neg_one_pow ⟨j, rfl⟩]

/-- The sign as a power in the units of the integers. -/
theorem coe_negOnePow_natCast (j : ℕ) : (((j : ℤ).negOnePow : ℤˣ) : ℤ) = sign j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, ih, sign_succ]

/-- The sequence stays increasing after deleting an entry. -/
theorem IsMonotoneUpTo.comp_skip {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsMonotoneUpTo c (k + 1))
    (t : ℕ) : IsMonotoneUpTo (c ∘ skip t) k := fun i j hij hj =>
  h _ _ (by unfold skip; split_ifs <;> omega) (by unfold skip; split_ifs <;> omega)

/-- An initial part of an increasing sequence is increasing. -/
theorem IsMonotoneUpTo.mono {c : ℕ → Fin (n + 1)} {k t : ℕ} (h : IsMonotoneUpTo c k)
    (ht : t ≤ k) : IsMonotoneUpTo c t := fun i j hij hj => h i j hij (hj.trans ht)

/-- A final part of an increasing sequence is increasing. -/
theorem IsMonotoneUpTo.shiftBy {c : ℕ → Fin (n + 1)} {k l : ℕ} (h : IsMonotoneUpTo c k) {t : ℕ}
    (ht : t + l ≤ k) : IsMonotoneUpTo (shiftBy c t) l := fun i j hij hj =>
  h _ _ (by omega) (by omega)

/-- The image of an increasing sequence under a monotone map is increasing. -/
theorem IsMonotoneUpTo.map {c : ℕ → Fin (n + 1)} {k l : ℕ} (h : IsMonotoneUpTo c k)
    (θ : Fin (n + 1) →o Fin (l + 1)) : IsMonotoneUpTo (θ ∘ c) k := fun i j hij hj =>
  θ.monotone (h i j hij hj)

/-- The interior of an increasing sequence lies between its ends. -/
theorem IsMonotoneUpTo.isChain {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsMonotoneUpTo c (k + 1)) :
    IsChain (c 0) (c (k + 1)) (fun t : Fin k => c (t + 1)) :=
  ⟨h _ _ (Nat.zero_le _) le_rfl, fun s t hst => h _ _ (Nat.add_le_add_right hst 1) (by omega),
    fun t => h _ _ (Nat.zero_le _) (by omega), fun t => h _ _ (by omega) le_rfl⟩

variable (σ : Simplex ℤ (ChainComplex A ℤ) n)

/-- The vertices of a simplex, as cochain complexes. -/
noncomputable abbrev vertexComplex (a : Fin (n + 1)) : CochainComplex A ℤ :=
  reindexUp A (σ.obj a)

/-- The value of a simplex on a chain, as a cochain. -/
noncomputable abbrev value (m : ℕ) (a b : Fin (n + 1)) (c : Fin m → Fin (n + 1))
    (h : IsChain a b c) : Cochain (vertexComplex σ a) (vertexComplex σ b) (-(m : ℤ)) :=
  σ.f m a b c h

open scoped Classical in
/-- The morphism attached by a simplex to an increasing sequence `c 0, …, c k`: the differential
for `k = 0`, and a component of the value of the simplex otherwise.  It is zero unless the source
vertex is `c 0` and the target vertex is `c k`. -/
noncomputable def entry : ∀ (_ : ℕ) (_ : ℕ → Fin (n + 1)) (a b : Fin (n + 1)) (p q : ℤ),
    (vertexComplex σ a).X p ⟶ (vertexComplex σ b).X q
  | 0, c, a, b, p, q =>
    if h : a = c 0 ∧ b = c 0 then
      (vertexComplex σ a).d p q ≫ eqToHom (by rw [h.1, h.2]) else 0
  | m + 1, c, a, b, p, q =>
    if h : (IsMonotoneUpTo c (m + 1) ∧ a = c 0 ∧ b = c (m + 1)) ∧ p + -(m : ℤ) = q then
      (value σ m a b (fun t => c (t + 1))
        (by rw [h.1.2.1, h.1.2.2]; exact h.1.1.isChain)).v p q h.2
    else 0

/-- A sequence of one vertex gives the differential. -/
theorem entry_zero (c : ℕ → Fin (n + 1)) (a : Fin (n + 1)) (ha : a = c 0) (p q : ℤ) :
    entry σ 0 c a a p q = (vertexComplex σ a).d p q := by
  rw [entry, dif_pos ⟨ha, ha⟩, eqToHom_refl, Category.comp_id]

/-- A longer sequence gives the value of the simplex. -/
theorem entry_succ {m : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c (m + 1))
    {a b : Fin (n + 1)} (ha : a = c 0) (hb : b = c (m + 1)) (c' : Fin m → Fin (n + 1))
    (hc' : ∀ t : Fin m, c' t = c (t + 1)) (h : IsChain a b c') (p q : ℤ)
    (hq : p + -(m : ℤ) = q) :
    entry σ (m + 1) c a b p q = (value σ m a b c' h).v p q hq := by
  obtain rfl : c' = fun t : Fin m => c (t + 1) := funext hc'
  rw [entry, dif_pos ⟨⟨hc, ha, hb⟩, hq⟩]

/-- An entry has the degree of its length. -/
theorem entry_eq_zero_of_degree {k : ℕ} {c : ℕ → Fin (n + 1)} {a b : Fin (n + 1)} {p q : ℤ}
    (h : q ≠ p + 1 - k) : entry σ k c a b p q = 0 := by
  cases k with
  | zero =>
    rw [entry]
    split_ifs
    · rw [(vertexComplex σ a).shape p q (by simp only [ComplexShape.up_Rel]; omega), zero_comp]
    · rfl
  | succ m =>
    rw [entry, dif_neg (fun h' => h (by omega))]

/-- An entry depends on the first entries of the sequence alone. -/
theorem entry_congr {k : ℕ} {c c' : ℕ → Fin (n + 1)} (h : ∀ i ≤ k, c i = c' i)
    (a b : Fin (n + 1)) (p q : ℤ) : entry σ k c a b p q = entry σ k c' a b p q := by
  cases k with
  | zero =>
    simp only [entry, h 0 le_rfl]
  | succ m =>
    have hm : IsMonotoneUpTo c (m + 1) ↔ IsMonotoneUpTo c' (m + 1) := by
      constructor <;> intro H i j hij hj <;> have := H i j hij hj
      · rwa [h i (hij.trans hj), h j hj] at this
      · rwa [← h i (hij.trans hj), ← h j hj] at this
    rw [entry, entry]
    split_ifs with h₁ h₂ h₂
    · congr 2
      funext t
      exact h _ (by omega)
    · exact absurd ⟨⟨hm.1 h₁.1.1, h 0 (Nat.zero_le _) ▸ h₁.1.2.1, h _ le_rfl ▸ h₁.1.2.2⟩, h₁.2⟩ h₂
    · exact absurd ⟨⟨hm.2 h₂.1.1, (h 0 (Nat.zero_le _)).symm ▸ h₂.1.2.1,
        (h _ le_rfl).symm ▸ h₂.1.2.2⟩, h₂.2⟩ h₁
    · rfl

/-- A pair of equal vertices gives the identity. -/
theorem entry_one_self {c : ℕ → Fin (n + 1)} (a : Fin (n + 1)) (h₀ : c 0 = a) (h₁ : c 1 = a)
    (p : ℤ) : entry σ 1 c a a p p = 𝟙 _ := by
  have he : ∀ i ≤ 1, c i = a := by
    intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl <;> assumption
  have hc : IsMonotoneUpTo c 1 := fun i j hij hj =>
    ((he i (hij.trans hj)).trans (he j hj).symm).le
  rw [entry_succ σ hc h₀.symm h₁.symm Fin.elim0 (fun t => t.elim0)
    ⟨le_rfl, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩ p p (by simp)]
  refine (congrArg (fun z : Cochain _ _ (-((0 : ℕ) : ℤ)) => z.v p p (by simp))
    (σ.f_self a Fin.elim0 _)).trans ?_
  exact Cochain.ofHom_v _ p

/-- A sequence of at least three entries with a repetition gives zero. -/
theorem entry_eq_zero_of_eq {k : ℕ} {c : ℕ → Fin (n + 1)} (hk : 2 ≤ k) {i : ℕ} (hi : i < k)
    (heq : c i = c (i + 1)) (a b : Fin (n + 1)) (p q : ℤ) : entry σ k c a b p q = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [entry]
  split_ifs with h
  · rw [value, σ.f_eq_zero]
    · rfl
    intro hs
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (hs.left_lt ⟨0, by omega⟩).ne (h.1.2.1.trans heq)
    · rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · exact (hs.strictMono (show (⟨i - 1, by omega⟩ : Fin (m + 1)) < ⟨i, hlt⟩ from
          Fin.mk_lt_mk.2 (by omega))).ne (by simp only [Nat.sub_add_cancel hi0, heq])
      · obtain rfl : i = m + 1 := by omega
        exact (hs.lt_right ⟨m, by omega⟩).ne (heq.trans h.1.2.2.symm)
  · rfl

/-- Restricting a simplex restricts its entries. -/
theorem entry_map {l : ℕ} (θ : Fin (l + 1) →o Fin (n + 1)) {k : ℕ} {c : ℕ → Fin (l + 1)}
    (hc : IsMonotoneUpTo c k) {a b : Fin (l + 1)} (ha : a = c 0) (hb : b = c k) (p q : ℤ) :
    entry (σ.map θ) k c a b p q = entry σ k (θ ∘ c) (θ a) (θ b) p q := by
  cases k with
  | zero =>
    subst hb
    subst ha
    rw [entry_zero _ c (c 0) rfl, entry_zero σ (θ ∘ c) (θ (c 0)) rfl]
    rfl
  | succ m =>
    by_cases hq : p + -(m : ℤ) = q
    · have h : IsChain a b (fun t : Fin m => c (t + 1)) := by
        rw [ha, hb]; exact hc.isChain
      rw [entry_succ (σ.map θ) hc ha hb _ (fun _ => rfl) h p q hq,
        entry_succ σ (hc.map θ) (congrArg θ ha) (congrArg θ hb) _ (fun _ => rfl)
          (h.map θ) p q hq]
      rfl
    · rw [entry_eq_zero_of_degree _ (by omega), entry_eq_zero_of_degree _ (by omega)]
      rfl

/-- The composite of the values on the two parts into which the `t`-th entry cuts a sequence. -/
noncomputable def cutEntry (k t : ℕ) (c : ℕ → Fin (n + 1)) (p r : ℤ) :
    (vertexComplex σ (c 0)).X p ⟶ (vertexComplex σ (c k)).X r :=
  entry σ t c (c 0) (c t) p (p + 1 - (t : ℤ)) ≫
    entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ)) r

/-- The differential of a value of a simplex, as the composites at the two ends of its
sequence. -/
theorem δ_value_v {m : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c (m + 1))
    (hchain : IsChain (c 0) (c (m + 1)) (fun t : Fin m => c (t + 1))) (d p r : ℤ)
    (hd : -(m : ℤ) + 1 = d) (hr : p + d = r) :
    (δ (-(m : ℤ)) d (value σ m _ _ _ hchain)).v p r hr =
      cutEntry σ (m + 1) (m + 1) c p r + sign (m + 1) • cutEntry σ (m + 1) 0 c p r := by
  have hsign : (d.negOnePow : ℤ) = sign (m + 1) := by
    rw [← coe_negOnePow_natCast, ← Int.negOnePow_neg ((m + 1 : ℕ) : ℤ),
      show d = -((m + 1 : ℕ) : ℤ) + 2 by omega, Int.negOnePow_add,
      Int.negOnePow_even 2 ⟨1, rfl⟩, mul_one]
  rw [δ_v _ _ hd _ p r hr (p + 1 - ((m + 1 : ℕ) : ℤ)) (p + 1) (by omega) rfl, Units.smul_def,
    hsign]
  simp only [cutEntry]
  congr 1
  · rw [entry_succ σ hc rfl rfl _ (fun _ => rfl) hchain _ _ (by omega), Nat.sub_self,
      entry_zero σ _ (c (m + 1)) rfl]
  · rw [Nat.sub_zero, Nat.cast_zero, sub_zero, entry_zero σ c (c 0) rfl,
      entry_congr σ (c := shiftBy c 0) (c' := c) (fun i _ => congrArg c (Nat.zero_add i)),
      entry_succ σ hc rfl rfl _ (fun _ => rfl) hchain (p + 1) r (by omega)]

/-- A longer sequence gives the value of the simplex at every length of the form `m + 1`. -/
theorem entry_succ' {k m : ℕ} (hk : k = m + 1) {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k)
    {a b : Fin (n + 1)} (ha : a = c 0) (hb : b = c k) (c' : Fin m → Fin (n + 1))
    (hc' : ∀ t : Fin m, c' t = c (t + 1)) (h : IsChain a b c') (p q : ℤ)
    (hq : p + -(m : ℤ) = q) :
    entry σ k c a b p q = (value σ m a b c' h).v p q hq := by
  subst hk
  exact entry_succ σ hc ha hb c' hc' h p q hq

/-- The equation of a simplex: the signed sum of the composites at the entries of an increasing
sequence is the signed sum of the values on the sequences without one of the interior entries. -/
theorem sum_cutEntry {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k) (p r : ℤ) :
    ∑ t ∈ Finset.range (k + 1), sign (k - t) • cutEntry σ k t c p r =
      ∑ t ∈ Finset.range (k - 1),
        sign (k - 1 - t) • entry σ (k - 1) (c ∘ skip (t + 1)) (c 0) (c k) p r := by
  by_cases hr : p + 2 - (k : ℤ) = r
  swap
  · rw [Finset.sum_eq_zero fun t ht => ?_, Finset.sum_eq_zero fun t ht => ?_]
    · rw [entry_eq_zero_of_degree σ (by simp only [Finset.mem_range] at ht; omega), smul_zero]
    · rw [Finset.mem_range] at ht
      rw [cutEntry, entry_eq_zero_of_degree σ (k := k - t) (by omega), comp_zero, smul_zero]
  obtain _ | _ | l := k
  · simp only [Nat.zero_sub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      sign_zero, one_smul, zero_add]
    simp only [cutEntry]
    rw [entry_zero σ c (c 0) rfl, entry_zero σ (shiftBy c 0) (c 0) rfl,
      HomologicalComplex.d_comp_d]
  · have hchain : IsChain (c 0) (c (0 + 1)) (fun t : Fin 0 => c (t + 1)) := hc.isChain
    have h0 : δ (-((0 : ℕ) : ℤ)) 1 (value σ 0 _ _ _ hchain) = 0 := σ.d_f_zero' _ _ _ hchain
    have h1 := δ_value_v σ hc hchain 1 p r (by simp) (by omega)
    rw [h0, Cochain.zero_v] at h1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, sign_zero, one_smul,
      Finset.range_zero, Finset.sum_empty, h1]
    simp [sign, add_comm]
  · have hchain : IsChain (c 0) (c (l + 1 + 1)) (fun t : Fin (l + 1) => c (t + 1)) := hc.isChain
    have e : δ (-((l + 1 : ℕ) : ℤ)) (-(l : ℤ)) (value σ (l + 1) _ _ _ hchain) =
          ∑ t : Fin (l + 1), ((l + 1 - t : ℕ) : ℤ).negOnePow •
            (value σ l _ _ _ (hchain.delete t) -
              (value σ (t : ℕ) _ _ _ (hchain.lower t)).comp
                (value σ (l - t) _ _ _ (hchain.upper t)) (by omega)) :=
      σ.d_f_succ' l _ _ _ hchain
    let G : Cochain (vertexComplex σ (c 0)) (vertexComplex σ (c (l + 1 + 1))) (-(l : ℤ)) →+
        ((vertexComplex σ (c 0)).X p ⟶ (vertexComplex σ (c (l + 1 + 1))).X r) :=
      AddMonoidHom.mk' (fun z => z.v p r (by omega)) (fun _ _ => rfl)
    have hG : ∀ t : Fin (l + 1), G (((l + 1 - t : ℕ) : ℤ).negOnePow •
        (value σ l _ _ _ (hchain.delete t) -
          (value σ (t : ℕ) _ _ _ (hchain.lower t)).comp
            (value σ (l - t) _ _ _ (hchain.upper t)) (by omega))) =
        sign (l + 1 - t) • entry σ (l + 1) (c ∘ skip (t + 1)) (c 0) (c (l + 1 + 1)) p r -
          sign (l + 1 + 1 - (t + 1)) • cutEntry σ (l + 1 + 1) (t + 1) c p r := by
      intro t
      have ht := t.isLt
      rw [Units.smul_def, map_zsmul, map_sub, coe_negOnePow_natCast, smul_sub]
      rw [show l + 1 + 1 - ((t : ℕ) + 1) = l + 1 - t by omega]
      congr 2
      · refine (entry_succ σ (hc.comp_skip (t + 1))
          (by simp [skip]) (by simp [skip]; rw [if_neg (by omega)]) _ (fun s => ?_)
          (hchain.delete t) p r (by omega)).symm
        simp only [Function.comp_apply, skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs with h₁ h₂ h₂ <;> first | omega | simp
      · change ((value σ (t : ℕ) _ _ _ (hchain.lower t)).comp
            (value σ (l - t) _ _ _ (hchain.upper t))
              (show -((t : ℕ) : ℤ) + -((l - (t : ℕ) : ℕ) : ℤ) = -(l : ℤ) by omega)).v p r
            (by omega) = _
        rw [cutEntry, Cochain.comp_v _ _ _ p (p + 1 - ((t + 1 : ℕ) : ℤ)) r (by omega) (by omega)]
        congr 1
        · exact (entry_succ σ (hc.mono (by omega)) rfl rfl _ (fun _ => rfl)
            (hchain.lower t) _ _ (by omega)).symm
        · refine (entry_succ' σ (m := l - t) (by omega) (hc.shiftBy (by omega)) (by rfl)
            (by simp [shiftBy]; congr 1; omega) _ (fun s => ?_) (hchain.upper t) _ _ (by omega)).symm
          simp [shiftBy, upperPart]
          congr 1
    replace e := congrArg G e
    rw [show G (δ (-((l + 1 : ℕ) : ℤ)) (-(l : ℤ)) (value σ (l + 1) _ _ _ hchain)) = _ from
      δ_value_v σ hc hchain (-(l : ℤ)) p r (by omega) (by omega)] at e
    rw [map_sum, Finset.sum_congr rfl (fun t _ => hG t),
      Fin.sum_univ_eq_sum_range (fun t => sign (l + 1 - t) •
          entry σ (l + 1) (c ∘ skip (t + 1)) (c 0) (c (l + 1 + 1)) p r -
        sign (l + 1 + 1 - (t + 1)) • cutEntry σ (l + 1 + 1) (t + 1) c p r) (l + 1),
      Finset.sum_sub_distrib, eq_sub_iff_add_eq] at e
    rw [Finset.sum_range_succ _ (l + 1 + 1), Finset.sum_range_succ', Nat.sub_self, sign_zero,
      one_smul, Nat.sub_zero, show l + 1 + 1 - 1 = l + 1 from rfl, ← e]
    abel

/-- The equation of a simplex, with other names for the ends of the sequence. -/
theorem sum_cutEntry_of_eq {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k)
    {a b : Fin (n + 1)} (ha : a = c 0) (hb : b = c k) (p r : ℤ) :
    ∑ t ∈ Finset.range (k + 1), sign (k - t) •
        (entry σ t c a (c t) p (p + 1 - (t : ℤ)) ≫
          entry σ (k - t) (shiftBy c t) (c t) b (p + 1 - (t : ℤ)) r) =
      ∑ t ∈ Finset.range (k - 1),
        sign (k - 1 - t) • entry σ (k - 1) (c ∘ skip (t + 1)) a b p r := by
  subst ha hb
  exact sum_cutEntry σ hc p r

end InfinityCat.DerivedRectification
