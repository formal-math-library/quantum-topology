/-
Colourings of a path: the algebra of an antiparallel band of crossings in Lee's complex.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Basic
import Mathlib.Data.Nat.Count

/-!
# Colourings of a path

An antiparallel band of `n` crossings, smoothed along its direction, is a path of `n + 1` circles
with the crossings as edges.  In colour coordinates the saddles along the band act through the
indicator functions of equal colours at the ends of the edges.

* `KhovanovB.AlternatingPath.weight w n i`: the factor of the states with the first `i` edges
  changed, `2⁻ⁱ (σ wₙ)ⁱ` times the indicator of colourings that alternate beyond the edge `i`.
* `KhovanovB.AlternatingPath.sum_merge`: the merges take the factors of the index `i` to the
  multiple by `σ w₀ + (-1)ⁱ σ wₙ` of those of the index `i + 1`.
* `KhovanovB.AlternatingPath.sum_split`: the splits of constant labels telescope.
* `KhovanovB.AlternatingPath.hasDegree_weight`: the degree of the factor is at most `n - 1 - i`
  for odd `n`.
-/

namespace KhovanovB

namespace AlternatingPath

open ColourCycle LeeCube Finset

/-- The value `±1` of a colour. -/
noncomputable def σ (b : Bool) : ℂ :=
  (sg b : ℂ)

/-- A value of a colour squares to one. -/
theorem σ_mul_self (b : Bool) : σ b * σ b = 1 := by
  cases b <;> simp [σ, sg]

/-- Opposite colours have opposite values. -/
theorem σ_not (b : Bool) : σ (!b) = -σ b := by
  cases b <;> simp [σ, sg]

/-- The square of the factor of a saddle is the sum of the values of the two colours. -/
theorem flip_mul_flip {α : Type*} (a b : α) (κ : α → Bool) :
    ColourCycle.flip a b κ * ColourCycle.flip a b κ = σ (κ a) + σ (κ b) := by
  unfold ColourCycle.flip σ
  by_cases h : κ a = κ b
  · rw [if_pos h, root_mul_root, ← h]
    ring
  · rw [if_neg h]
    revert h
    cases κ a <;> cases κ b <;> simp [sg]

/-! ### Degrees -/

section Degree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A function of the colours of points has degree at most `d` when multiplication by it lowers
the degree of chains by at most `2 d`. -/
def HasDegree (d : ℤ) (f : (α → Bool) → ℂ) : Prop :=
  ∀ (e : Equiv.Perm α) (N : ℤ) (v : (α → Bool) → ℂ), v ∈ Fil e N →
    (fun κ => f κ * v κ) ∈ Fil e (N - 2 * d)

/-- A constant has degree zero. -/
theorem hasDegree_const (c : ℂ) : HasDegree 0 (fun _ : α → Bool => c) := by
  intro e N v hv
  rw [mul_zero, sub_zero]
  exact (Fil e N).smul_mem c hv

/-- A colour has degree one. -/
theorem hasDegree_σ (x : α) : HasDegree 1 (fun κ : α → Bool => σ (κ x)) := by
  intro e N v hv
  simpa [mon, σ] using mon_mul_mem_fil hv [x]

/-- A bound on the degree can be raised. -/
theorem HasDegree.mono {d d' : ℤ} {f : (α → Bool) → ℂ} (hf : HasDegree d f) (h : d ≤ d') :
    HasDegree d' f := fun e N v hv => fil_antitone e (by omega) (hf e N v hv)

/-- The degree of a sum. -/
theorem HasDegree.add {d : ℤ} {f g : (α → Bool) → ℂ} (hf : HasDegree d f) (hg : HasDegree d g) :
    HasDegree d (fun κ => f κ + g κ) := by
  intro e N v hv
  convert (Fil e _).add_mem (hf e N v hv) (hg e N v hv) using 1
  funext κ
  simp [add_mul]

/-- The degree of a multiple. -/
theorem HasDegree.const_mul {d : ℤ} {f : (α → Bool) → ℂ} (hf : HasDegree d f) (c : ℂ) :
    HasDegree d (fun κ => c * f κ) := by
  intro e N v hv
  convert (Fil e _).smul_mem c (hf e N v hv) using 1
  funext κ
  simp [mul_assoc]

/-- The degree of a product. -/
theorem HasDegree.mul {d d' : ℤ} {f g : (α → Bool) → ℂ} (hf : HasDegree d f)
    (hg : HasDegree d' g) : HasDegree (d + d') (fun κ => f κ * g κ) := by
  intro e N v hv
  have h := hf e _ _ (hg e N v hv)
  rw [show N - 2 * d' - 2 * d = N - 2 * (d + d') by ring] at h
  simpa [mul_assoc] using h

end Degree

/-! ### The factors of a band -/

variable (w : ℕ → Bool) (n : ℕ)

/-- The indicator of the colourings that change at every edge from the edge `i` to the last. -/
noncomputable def alternation (i : ℕ) : ℂ :=
  if ∀ l ∈ Ico i n, w l ≠ w (l + 1) then 1 else 0

/-- The factor of the states of a band in which the first `i` edges are changed. -/
noncomputable def weight (i : ℕ) : ℂ :=
  (2⁻¹ * σ (w n)) ^ i * alternation w n (i + 1)

/-- An edge of equal colours beyond the start kills the alternation. -/
theorem alternation_eq_zero {i l : ℕ} (hi : i ≤ l) (hl : l < n) (h : w l = w (l + 1)) :
    alternation w n i = 0 :=
  if_neg fun H => H l (mem_Ico.2 ⟨hi, hl⟩) h

/-- The alternation from an edge is the change at that edge and the alternation after it. -/
theorem alternation_eq_mul {i : ℕ} (hi : i < n) :
    alternation w n i = (if w i ≠ w (i + 1) then 1 else 0) * alternation w n (i + 1) := by
  unfold alternation
  by_cases h : w i ≠ w (i + 1)
  · rw [if_pos h, one_mul]
    congr 1
    refine propext ⟨fun H l hl => H l (Finset.Ico_subset_Ico_left (by omega) hl), fun H l hl => ?_⟩
    rcases eq_or_ne l i with rfl | hne
    · exact h
    · exact H l (mem_Ico.2 ⟨by have := (mem_Ico.1 hl).1; omega, (mem_Ico.1 hl).2⟩)
  · rw [if_neg h, zero_mul, if_neg fun H => h (H i (mem_Ico.2 ⟨le_rfl, hi⟩))]

/-- Where the colours alternate they are told by the last one. -/
theorem σ_mul_alternation {i : ℕ} (hi : i ≤ n) :
    σ (w i) * alternation w n i = (-1) ^ (n - i) * σ (w n) * alternation w n i := by
  induction h : n - i generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    simp
  | succ m ih =>
    rw [alternation_eq_mul w n (by omega)]
    by_cases hne : w i ≠ w (i + 1)
    · rw [if_pos hne, one_mul]
      have e : w i = !w (i + 1) := Bool.eq_not.2 hne
      have := ih (i := i + 1) (by omega) (by omega)
      rw [e, σ_not, neg_mul, this, pow_succ]
      ring
    · simp [if_neg hne]

/-- Equal colours along the first edges. -/
theorem eq_zero_of_forall_lt {i : ℕ} (h : ∀ l < i, w l = w (l + 1)) : w i = w 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← h i (by omega), ih fun l hl => h l (by omega)]

/-- **A merge of a prefix into the next one.** -/
theorem sum_merge {i : ℕ} {T : Finset ℕ} (hT : T ⊆ range n) (hcard : T.card = i + 1)
    (hi : i + 1 < n) (hodd : Odd n) (heq : ∀ l ∈ T, w l = w (l + 1)) :
    ∑ j ∈ T, (-1 : ℂ) ^ (T.filter (· < j)).card *
        (if T.erase j = range i then weight w n i else 0) =
      (σ (w 0) + (-1) ^ i * σ (w n)) * (if T = range (i + 1) then weight w n (i + 1) else 0) := by
  by_cases hp : T = range (i + 1)
  · subst hp
    rw [if_pos rfl, sum_eq_single i]
    rotate_left
    · intro j hj hne
      rw [if_neg, mul_zero]
      intro e
      have : i ∈ (range (i + 1)).erase j := by simp [Ne.symm hne]
      rw [e] at this
      simp at this
    · simp
    have e1 : (range (i + 1)).erase i = range i := by
      ext l; simp only [mem_erase, mem_range]; omega
    have e2 : (range (i + 1)).filter (· < i) = range i := by
      ext l; simp only [mem_filter, mem_range]; omega
    rw [if_pos e1, e2, card_range]
    have hlo : w (i + 1) = w 0 := eq_zero_of_forall_lt w fun l hl => heq l (mem_range.2 hl)
    unfold weight
    rw [alternation_eq_mul w n hi, hlo]
    set A := alternation w n (i + 1 + 1)
    have hA : σ (w (i + 1 + 1)) * A = (-1) ^ (n - (i + 1 + 1)) * σ (w n) * A :=
      σ_mul_alternation w n hi
    obtain ⟨m, hm⟩ := hodd
    have hpar : (-1 : ℂ) ^ (n - (i + 1 + 1)) = -(-1) ^ i * 1 := by
      rcases Nat.even_or_odd i with he | ho
      · rw [he.neg_one_pow, Odd.neg_one_pow]
        · ring
        · obtain ⟨k, rfl⟩ := he; exact ⟨m - k - 1, by omega⟩
      · rw [ho.neg_one_pow, Even.neg_one_pow]
        · ring
        · obtain ⟨k, rfl⟩ := ho; exact ⟨m - k - 1, by omega⟩
    rw [hpar, mul_one] at hA
    -- the indicator of a change, as a polynomial in the two values
    have hind : (if w 0 ≠ w (i + 1 + 1) then (1 : ℂ) else 0) * A =
        (1 + (-1) ^ i * σ (w 0) * σ (w n)) / 2 * A := by
      have h0 : (if w 0 ≠ w (i + 1 + 1) then (1 : ℂ) else 0) =
          (1 - σ (w 0) * σ (w (i + 1 + 1))) / 2 := by
        cases w 0 <;> cases w (i + 1 + 1) <;> norm_num [σ, sg]
      rw [h0]
      linear_combination (-(σ (w 0)) / 2) * hA
    have h1 := σ_mul_self (w n)
    have h2 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    rw [show (2⁻¹ * σ (w n)) ^ (i + 1) = (2⁻¹ * σ (w n)) ^ i * (2⁻¹ * σ (w n)) from pow_succ _ _]
    linear_combination ((-1) ^ i * (2⁻¹ * σ (w n)) ^ i) * hind +
      ((2⁻¹ * σ (w n)) ^ i * A / 2 * σ (w n) * σ (w 0)) * h2 -
      ((2⁻¹ * σ (w n)) ^ i * (-1) ^ i * A / 2) * h1
  · rw [if_neg hp, mul_zero]
    refine sum_eq_zero fun j hj => ?_
    by_cases he : T.erase j = range i
    · have hji : i < j := by
        rcases lt_trichotomy i j with h | rfl | h
        · exact h
        · refine absurd ?_ hp
          rw [← insert_erase hj, he, range_add_one]
        · have : j ∈ T.erase j := he.symm ▸ mem_range.2 h
          simp at this
      rw [if_pos he]
      unfold weight
      rw [alternation_eq_zero w n hji (mem_range.1 (hT hj)) (heq j hj)]
      simp
    · simp [if_neg he]

/-- **Splits telescope.** -/
theorem sum_split (p : ℕ → Prop) [DecidablePred p] (heq : ∀ l, l < n → p l → w l = w (l + 1)) :
    ∑ j ∈ range n, (if p j then 0 else
        (-1 : ℂ) ^ Nat.count (fun k => ¬p k) j * (σ (w (j + 1)) + σ (w j))) =
      σ (w 0) - (-1) ^ Nat.count (fun k => ¬p k) n * σ (w n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih fun l hl => heq l (by omega), Nat.count_succ]
    by_cases hp : p m
    · rw [if_pos hp, if_neg (not_not.2 hp), heq m (by omega) hp]
      simp
    · rw [if_neg hp, if_pos hp, pow_succ]
      ring

section Degree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degrees of the alternation and of its product with the last colour. -/
theorem hasDegree_alternation (pt : ℕ → α) (n L : ℕ) :
    ∀ i, i + L = n →
      HasDegree ((L + L % 2 : ℕ) : ℤ) (fun κ => alternation (fun l => κ (pt l)) n i) ∧
      HasDegree ((L + 1 - L % 2 : ℕ) : ℤ)
        (fun κ => σ (κ (pt n)) * alternation (fun l => κ (pt l)) n i) := by
  induction L with
  | zero =>
    intro i hi
    obtain rfl : i = n := by omega
    have e : ∀ κ : α → Bool, alternation (fun l => κ (pt l)) i i = 1 := fun κ =>
      if_pos fun l hl => by simp at hl
    simp only [e, mul_one]
    exact ⟨hasDegree_const 1, hasDegree_σ _⟩
  | succ L ih =>
    intro i hi
    obtain ⟨hA, hσA⟩ := ih (i + 1) (by omega)
    set A : (α → Bool) → ℂ := fun κ => alternation (fun l => κ (pt l)) n (i + 1) with hAdef
    have step : ∀ κ : α → Bool, alternation (fun l => κ (pt l)) n i =
        2⁻¹ * A κ + (-2⁻¹ * (-1) ^ L) * (σ (κ (pt i)) * (σ (κ (pt n)) * A κ)) := by
      intro κ
      have h := σ_mul_alternation (fun l => κ (pt l)) n (i := i + 1) (by omega)
      rw [show n - (i + 1) = L by omega] at h
      rw [alternation_eq_mul (fun l => κ (pt l)) n (i := i) (by omega)]
      have h0 : (if κ (pt i) ≠ κ (pt (i + 1)) then (1 : ℂ) else 0) =
          (1 - σ (κ (pt i)) * σ (κ (pt (i + 1)))) / 2 := by
        cases κ (pt i) <;> cases κ (pt (i + 1)) <;> norm_num [σ, sg]
      rw [h0]
      linear_combination (-(σ (κ (pt i))) / 2) * h
    constructor
    · have h1 : ((L + L % 2 : ℕ) : ℤ) ≤ ((L + 1 + (L + 1) % 2 : ℕ) : ℤ) := by omega
      have h2 : (1 : ℤ) + ((L + 1 - L % 2 : ℕ) : ℤ) ≤ ((L + 1 + (L + 1) % 2 : ℕ) : ℤ) := by omega
      convert ((hA.mono h1).const_mul 2⁻¹).add
        ((((hasDegree_σ (pt i)).mul hσA).mono h2).const_mul (-2⁻¹ * (-1) ^ L)) using 1
      exact funext step
    · have h1 : ((L + 1 - L % 2 : ℕ) : ℤ) ≤ ((L + 1 + 1 - (L + 1) % 2 : ℕ) : ℤ) := by omega
      have h2 : (1 : ℤ) + ((L + L % 2 : ℕ) : ℤ) ≤ ((L + 1 + 1 - (L + 1) % 2 : ℕ) : ℤ) := by omega
      convert ((hσA.mono h1).const_mul 2⁻¹).add
        ((((hasDegree_σ (pt i)).mul hA).mono h2).const_mul (-2⁻¹ * (-1) ^ L)) using 1
      funext κ
      rw [step κ]
      have := σ_mul_self (κ (pt n))
      linear_combination (-2⁻¹ * (-1) ^ L * (σ (κ (pt i)) * A κ)) * this

/-- **The degree of the factor of a state.** -/
theorem hasDegree_weight (pt : ℕ → α) {n i : ℕ} (hi : i < n) (hodd : Odd n) :
    HasDegree ((n : ℤ) - 1 - i) (fun κ => weight (fun l => κ (pt l)) n i) := by
  obtain ⟨hA, hσA⟩ := hasDegree_alternation pt n (n - (i + 1)) (i + 1) (by omega)
  obtain ⟨m, hm⟩ := hodd
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · convert (hA.mono (d' := (n : ℤ) - 1 - i) (by omega)).const_mul ((2⁻¹ : ℂ) ^ i) using 1
    funext κ
    show (2⁻¹ * σ (κ (pt n))) ^ i * _ = _
    rw [mul_pow, hk, ← two_mul k, pow_mul (σ _), sq, σ_mul_self, one_pow, mul_one]
  · convert (hσA.mono (d' := (n : ℤ) - 1 - i) (by omega)).const_mul ((2⁻¹ : ℂ) ^ i) using 1
    funext κ
    show (2⁻¹ * σ (κ (pt n))) ^ i * _ = _
    rw [mul_pow, hk, pow_succ (σ _), pow_mul, sq, σ_mul_self, one_pow, one_mul, mul_assoc]

end Degree

end AlternatingPath

end KhovanovB
