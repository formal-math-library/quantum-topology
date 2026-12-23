import Canon.Lemmas.JonesDichotomy.GenericPath
import Canon.Lemmas.JonesRep.LastBraid
import Canon.Lemmas.TemperleyLieb.LinkState

/-!
# Walks on a line and the matrices of the generic path model

The generic path model lives on the functions of the walks of `n` steps from `1` to `ℓ`. Raising a
valley of a walk to a peak connects all walks, so a subspace that the matrices preserve contains
all walks as soon as it contains one.

## Main results

* `single_mem`: an invariant subspace with one walk contains all walks.
* `tl_mulVec_single_of_eq_one`: a generator multiplies a walk that is at `1` before and after its
  place by the loop value.
* `exists_eq_of_path`: a walk of `n` steps ends at `n + 1 - 2k` for some `k`.
* `card_monicDiagram`: there are as many walks as diagrams without an arc between two bottom points.
-/

noncomputable section

namespace Published2.Links.JonesPath

open JonesRep hiding tl weight
open JonesRep.Generic Matrix

variable {K : Type*} [Field K] {δ : K} {r n ℓ : ℕ}

/-- The entry of a generator at two walks that agree away from its place, where the second walk has
the same vertex before and after this place. -/
theorem tl_apply_of_eq (i : Fin (n - 1)) {p q : Path r n ℓ}
    (h : ∀ j, j < n + 1 → j ≠ i + 1 → p.vertex j = q.vertex j)
    (hq : q.vertex i = q.vertex (i + 2)) :
    tl δ r n ℓ i p q = weight δ (p.vertex (i + 1)) / weight δ (q.vertex i) := by
  unfold tl
  refine if_pos ⟨fun j hj => Fin.ext ?_, hq⟩
  have := h j j.2 hj
  rwa [p.vertex_eq j.2, q.vertex_eq j.2] at this

/-- An entry of a generator that does not vanish belongs to two walks that agree away from its
place, with the same vertex before and after this place. -/
theorem agree_of_tl_ne_zero (i : Fin (n - 1)) {p q : Path r n ℓ} (h : tl δ r n ℓ i p q ≠ 0) :
    (∀ j, j < n + 1 → j ≠ i + 1 → p.vertex j = q.vertex j) ∧ q.vertex i = q.vertex (i + 2) := by
  unfold tl at h
  by_contra hcon
  refine h (if_neg fun h' => hcon ⟨fun j hj hij => ?_, h'.2⟩)
  rw [p.vertex_eq hj, q.vertex_eq hj, h'.1 ⟨j, hj⟩ hij]

/-- The height of a walk changes by at most one at each step. -/
theorem vertex_add_le (p : Path r n ℓ) {a b : ℕ} (h : a + b ≤ n) :
    p.vertex (a + b) ≤ p.vertex a + b ∧ p.vertex a ≤ p.vertex (a + b) + b := by
  induction b with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ b ih =>
    have h₁ := ih (by omega)
    have h₂ := p.vertex_step (by omega : a + b < n)
    rw [← add_assoc]
    omega

/-- A walk of `n` steps ends at a vertex of the form `n + 1 - 2k` with `2k ≤ n`, where `k` is the
number of its steps down. -/
theorem exists_eq_of_path (p : Path r n ℓ) : ∃ k, 2 * k ≤ n ∧ n + 1 - 2 * k = ℓ := by
  have h0 : p.vertex 0 = 1 := by
    rw [p.vertex_eq (Nat.succ_pos n)]
    exact p.2.1
  have h (j : ℕ) (hj : j ≤ n) : ∃ k, p.vertex j + 2 * k = j + 1 := by
    induction j with
    | zero => exact ⟨0, h0⟩
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      rcases p.vertex_step (by omega : j < n) with h | h
      · exact ⟨k, by omega⟩
      · exact ⟨k + 1, by omega⟩
  obtain ⟨k, hk⟩ := h n le_rfl
  have h₁ := p.vertex_ne_zero (by omega : n < n + 1)
  rw [p.vertex_last] at hk h₁
  exact ⟨k, by omega, by omega⟩

/-- A walk has no valley when it goes down at every step after its first step down. -/
def NoValley (p : Path r n ℓ) : Prop :=
  ∀ i, i + 2 ≤ n → p.vertex (i + 1) + 1 = p.vertex i → p.vertex (i + 2) + 1 = p.vertex (i + 1)

/-- A walk without valleys goes up and then down. -/
theorem NoValley.vertex_eq {p : Path r n ℓ} (h : NoValley p) {j : ℕ} (hj : j ≤ n) :
    p.vertex j = min (1 + j) (ℓ + (n - j)) := by
  have h0 : p.vertex 0 = 1 := by
    rw [p.vertex_eq (Nat.succ_pos n)]
    exact p.2.1
  have down : ∀ a b, a + b + 1 ≤ n → p.vertex (a + 1) + 1 = p.vertex a →
      p.vertex (a + b + 1) + 1 = p.vertex (a + b) := by
    intro a b
    induction b with
    | zero => exact fun _ h => h
    | succ b ih => exact fun hb ha => h (a + b) (by omega) (ih (by omega) ha)
  have sum : ∀ a b, a + b ≤ n → p.vertex (a + 1) + 1 = p.vertex a →
      p.vertex (a + b) + b = p.vertex a := by
    intro a b
    induction b with
    | zero => exact fun _ _ => rfl
    | succ b ih =>
      intro hb ha
      have h₁ := ih (by omega) ha
      have h₂ := down a b (by omega) ha
      change p.vertex (a + b + 1) + (b + 1) = _
      omega
  have h₁ := vertex_add_le p (a := 0) (b := j) (by omega)
  have h₂ := vertex_add_le p (a := j) (b := n - j) (by omega)
  rw [zero_add, h0] at h₁
  rw [Nat.add_sub_cancel' hj, p.vertex_last] at h₂
  have h₃ : p.vertex j = 1 + j ∨ ∃ i < j, p.vertex (i + 1) + 1 = p.vertex i := by
    clear h₁ h₂
    induction j with
    | zero => exact Or.inl h0
    | succ j ih =>
      rcases ih (by omega) with h₃ | ⟨i, hi, h₃⟩
      · rcases p.vertex_step (by omega : j < n) with h₄ | h₄
        · exact Or.inl (by omega)
        · exact Or.inr ⟨j, by omega, h₄⟩
      · exact Or.inr ⟨i, by omega, h₃⟩
  rcases h₃ with h₃ | ⟨i, hi, h₃⟩
  · omega
  · have h₄ := sum i (j - i) (by omega) h₃
    have h₅ := sum i (n - i) (by omega) h₃
    rw [Nat.add_sub_cancel' (by omega)] at h₄
    rw [Nat.add_sub_cancel' (by omega), p.vertex_last] at h₅
    omega

/-- There is at most one walk without valleys. -/
theorem NoValley.eq {p q : Path r n ℓ} (hp : NoValley p) (hq : NoValley q) : p = q :=
  Path.ext_vertex fun j hj => by rw [hp.vertex_eq (by omega), hq.vertex_eq (by omega)]

/-- A valley of a walk of fewer than `r` steps can be raised to a peak. -/
theorem exists_raise (hr : n < r) (q : Path r n ℓ) {i : ℕ} (hi : i + 2 ≤ n)
    (h₁ : q.vertex (i + 1) + 1 = q.vertex i) (h₂ : q.vertex (i + 2) = q.vertex i) :
    ∃ p : Path r n ℓ, p.vertex (i + 1) = q.vertex i + 1 ∧
      ∀ j, j ≠ i + 1 → p.vertex j = q.vertex j := by
  have h0 : q.vertex 0 = 1 := by
    rw [q.vertex_eq (Nat.succ_pos n)]
    exact q.2.1
  have h₃ := (vertex_add_le q (a := 0) (b := i) (by omega)).1
  rw [zero_add, h0] at h₃
  let p : Fin (n + 1) → Fin r := Function.update q.1 ⟨i + 1, by omega⟩ ⟨q.vertex i + 1, by omega⟩
  have hp (j : ℕ) (hj : j < n + 1) :
      (p ⟨j, hj⟩ : ℕ) = if j = i + 1 then q.vertex i + 1 else q.vertex j := by
    by_cases h : j = i + 1
    · subst h
      rw [if_pos rfl]
      simp only [p, Function.update_self]
    · rw [if_neg h, q.vertex_eq hj]
      exact congrArg Fin.val (Function.update_of_ne (fun e => h (congrArg Fin.val e)) ..)
  have hp' : IsPath r n ℓ p := by
    refine ⟨(hp 0 (by omega)).trans ((if_neg (by omega)).trans h0),
      (hp n (by omega)).trans ((if_neg (by omega)).trans q.vertex_last), fun j => ?_, fun j => ?_⟩
    · rw [hp j j.2]
      split_ifs
      · omega
      · exact q.vertex_ne_zero j.2
    · have e₁ := hp j (by omega)
      have e₂ := hp (j + 1) (by omega)
      have h₄ := q.vertex_step j.2
      change (p ⟨j, _⟩ : ℕ) + 1 = p ⟨j + 1, _⟩ ∨ (p ⟨j + 1, _⟩ : ℕ) + 1 = p ⟨j, _⟩
      rw [e₁, e₂]
      by_cases h₅ : (j : ℕ) = i + 1
      · have h₆ : q.vertex ((j : ℕ) + 1) = q.vertex (i + 2) := by rw [h₅]
        rw [if_pos h₅, if_neg (by omega)]
        omega
      · rw [if_neg h₅]
        by_cases h₆ : (j : ℕ) = i
        · rw [if_pos (by omega), h₆]
          omega
        · rwa [if_neg (by omega)]
  let P : Path r n ℓ := ⟨p, hp'⟩
  have hP (j : ℕ) (hj : j < n + 1) :
      P.vertex j = if j = i + 1 then q.vertex i + 1 else q.vertex j :=
    (P.vertex_eq hj).trans (hp j hj)
  refine ⟨P, (hP _ (by omega)).trans (if_pos rfl), fun j hj => ?_⟩
  by_cases hjn : j < n + 1
  · exact (hP j hjn).trans (if_neg hj)
  · unfold Path.vertex
    rw [dif_neg hjn, dif_neg hjn]

/-- Let `q` be a walk with a valley and `p` the walk in which it is raised to a peak. The generator
at this place sends both of them to the same combination of `q` and `p`. -/
theorem tl_mulVec_single {p q : Path r n ℓ} {i : ℕ} (hi : i + 2 ≤ n)
    (h₁ : q.vertex (i + 1) + 1 = q.vertex i) (h₂ : q.vertex (i + 2) = q.vertex i)
    (h₃ : p.vertex (i + 1) = q.vertex i + 1) (h₄ : ∀ j, j ≠ i + 1 → p.vertex j = q.vertex j)
    {u : Path r n ℓ} (hu : ∀ j, j ≠ i + 1 → u.vertex j = q.vertex j) :
    tl δ r n ℓ ⟨i, by omega⟩ *ᵥ Pi.single u 1 =
      (weight δ (q.vertex (i + 1)) / weight δ (q.vertex i)) • Pi.single q 1 +
        (weight δ (p.vertex (i + 1)) / weight δ (q.vertex i)) • Pi.single p 1 := by
  have hpq : p ≠ q := fun e => by
    subst e
    omega
  have hu₁ := hu i (by omega)
  have hu₂ : u.vertex i = u.vertex (i + 2) := by rw [hu₁, hu (i + 2) (by omega), h₂]
  rw [mulVec_single_one]
  ext v
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.col_apply]
  by_cases hv : ∀ j, j < n + 1 → j ≠ i + 1 → v.vertex j = q.vertex j
  · rw [tl_apply_of_eq ⟨i, by omega⟩ (fun j hj hij => (hv j hj hij).trans (hu j hij).symm) hu₂]
    have h₅ := v.vertex_step (by omega : i < n)
    rw [hv i (by omega) (by omega)] at h₅
    rcases h₅ with h₅ | h₅
    · have e : v = p := Path.ext_vertex fun j hj => by
        by_cases hij : j = i + 1
        · rw [hij]; omega
        · rw [hv j hj hij, h₄ j hij]
      subst e
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq, mul_zero, zero_add, mul_one]
      exact congrArg _ (congrArg _ hu₁)
    · have e : v = q := Path.ext_vertex fun j hj => by
        by_cases hij : j = i + 1
        · rw [hij]; omega
        · rw [hv j hj hij]
      subst e
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, mul_zero, add_zero, mul_one]
      exact congrArg _ (congrArg _ hu₁)
  · have hvp : v ≠ p := fun e => hv fun j _ hij => e ▸ h₄ j hij
    have hvq : v ≠ q := fun e => hv fun j _ _ => e ▸ rfl
    rw [Pi.single_eq_of_ne hvp, Pi.single_eq_of_ne hvq, mul_zero, mul_zero, add_zero]
    by_contra h
    exact hv fun j hj hij => ((agree_of_tl_ne_zero _ h).1 j hj hij).trans (hu j hij)

/-- **A subspace that the generators preserve contains all walks as soon as it contains one**, for
walks of fewer than `r` steps and weights that do not vanish. -/
theorem single_mem (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0)
    {W : Submodule K (Path r n ℓ → K)} (hW : ∀ i, ∀ v ∈ W, tl δ r n ℓ i *ᵥ v ∈ W)
    {p : Path r n ℓ} (hp : Pi.single p 1 ∈ W) (q : Path r n ℓ) : Pi.single q 1 ∈ W := by
  have top (q : Path r n ℓ) : ∃ M : Path r n ℓ, NoValley M ∧
      ((Pi.single q 1 : Path r n ℓ → K) ∈ W ↔ Pi.single M 1 ∈ W) := by
    classical
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun M : Path r n ℓ =>
        ((Pi.single q 1 : Path r n ℓ → K) ∈ W ↔ Pi.single M 1 ∈ W))
      (fun M => ∑ j ∈ Finset.range (n + 1), M.vertex j)
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, Iff.rfl⟩⟩
    rw [Finset.mem_filter] at hM
    refine ⟨M, fun i hi h₁ => ?_, hM.2⟩
    by_contra h₂
    have h₃ : M.vertex (i + 2) = M.vertex i := by
      have h₃ : M.vertex (i + 1) + 1 = M.vertex (i + 2) ∨ M.vertex (i + 2) + 1 = M.vertex (i + 1) :=
        M.vertex_step (by omega)
      omega
    obtain ⟨P, hP, hP'⟩ := exists_raise hr M hi h₁ h₃
    have e₁ := tl_mulVec_single (δ := δ) hi h₁ h₃ hP hP' (u := M) fun _ _ => rfl
    have e₂ := tl_mulVec_single (δ := δ) hi h₁ h₃ hP hP' (u := P) hP'
    have hz : weight δ (M.vertex i) ≠ 0 :=
      hw _ (Nat.pos_of_ne_zero (M.vertex_ne_zero (by omega))) (M.vertex_lt (by omega))
    have hMP : (Pi.single M 1 : Path r n ℓ → K) ∈ W ↔ Pi.single P 1 ∈ W := by
      constructor
      · intro h
        have h₄ := hW ⟨i, by omega⟩ _ h
        rw [e₁, W.add_mem_iff_right (W.smul_mem _ h)] at h₄
        exact (W.smul_mem_iff (div_ne_zero (hw _ (Nat.pos_of_ne_zero (P.vertex_ne_zero (by omega)))
          (P.vertex_lt (by omega))) hz)).1 h₄
      · intro h
        have h₄ := hW ⟨i, by omega⟩ _ h
        rw [e₂, W.add_mem_iff_left (W.smul_mem _ h)] at h₄
        exact (W.smul_mem_iff (div_ne_zero (hw _ (Nat.pos_of_ne_zero (M.vertex_ne_zero (by omega)))
          (M.vertex_lt (by omega))) hz)).1 h₄
    refine (hmax P (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM.2.trans hMP⟩)).not_gt ?_
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i + 1, Finset.mem_range.2 (by omega), by omega⟩
    by_cases hj : j = i + 1
    · rw [hj]
      omega
    · rw [hP' j hj]
  obtain ⟨M, hM, h₁⟩ := top p
  obtain ⟨M', hM', h₂⟩ := top q
  rw [h₂, ← hM.eq hM', ← h₁]
  exact hp

/-- A generator multiplies a walk that is at `1` before and after its place by the loop value. -/
theorem tl_mulVec_single_of_eq_one {p : Path r n ℓ} {i : ℕ} (hi : i + 2 ≤ n) (h₁ : p.vertex i = 1)
    (h₂ : p.vertex (i + 2) = 1) :
    tl δ r n ℓ ⟨i, by omega⟩ *ᵥ Pi.single p 1 = δ • Pi.single p 1 := by
  have two (v : Path r n ℓ) (hv : v.vertex i = 1) : v.vertex (i + 1) = 2 := by
    have h₃ := v.vertex_step (by omega : i < n)
    have h₄ := v.vertex_ne_zero (by omega : i + 1 < n + 1)
    omega
  rw [mulVec_single_one]
  ext v
  rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  by_cases hv : v = p
  · subst hv
    rw [tl_apply_of_eq _ (fun _ _ _ => rfl) (h₁.trans h₂.symm), Pi.single_eq_same, mul_one]
    simp only [h₁, two v h₁, weight_one, weight_two, div_one]
  · rw [Pi.single_eq_of_ne hv, mul_zero]
    by_contra h
    have h₃ : ∀ j, j < n + 1 → j ≠ i + 1 → v.vertex j = p.vertex j := (agree_of_tl_ne_zero _ h).1
    refine hv (Path.ext_vertex fun j hj => ?_)
    by_cases hij : j = i + 1
    · rw [hij, two p h₁, two v ((h₃ i (by omega) (by omega)).trans h₁)]
    · exact h₃ j hj hij

/-- There is a walk from `1` to `n + 1 - 2k` that is at `1` after `0, 2, …, 2k` steps. -/
theorem exists_zigzag {k : ℕ} (hr : n < r) (hk : 2 * k ≤ n) (hℓ : n + 1 - 2 * k < r) :
    ∃ p : Path r n (n + 1 - 2 * k), ∀ s, s ≤ k → p.vertex (2 * s) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = if j ≤ 2 * k then 1 + j % 2 else j + 1 - 2 * k :=
    ⟨_, fun _ => rfl⟩
  have hlt (j : ℕ) (hj : j < n + 1) : a j < r := by
    rw [ha]
    split_ifs <;> omega
  have hstep (j : ℕ) : a j + 1 = a (j + 1) ∨ a (j + 1) + 1 = a j := by
    rw [ha, ha]
    split_ifs <;> omega
  have hn : a n = n + 1 - 2 * k := by
    rw [ha]
    split_ifs <;> omega
  have hpos (j : ℕ) : a j ≠ 0 := by
    rw [ha]
    split_ifs <;> omega
  let p : Path r n (n + 1 - 2 * k) :=
    ⟨fun j => ⟨a j, hlt j j.2⟩, (ha 0).trans (if_pos (by omega)), hn, fun j => hpos j,
      fun j => hstep j⟩
  refine ⟨p, fun s hs => ?_⟩
  rw [p.vertex_eq (by omega : 2 * s < n + 1)]
  change a (2 * s) = 1
  rw [ha, if_pos (by omega)]
  omega

/-- There are as many walks as diagrams without an arc between two bottom points. -/
theorem card_monicDiagram {m : ℕ} (hr : n < r) (hm : m + 1 < r) :
    Fintype.card (TemperleyLiebB.MonicDiagram m n) = Fintype.card (Path r n (m + 1)) := by
  induction n generalizing m with
  | zero =>
    rw [card_path_zero]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [TemperleyLiebB.MonicDiagram.card_self, if_pos ⟨rfl, hm⟩]
    · rw [TemperleyLiebB.MonicDiagram.card_of_lt h, if_neg (by omega)]
  | succ n ih =>
    have h (t : ℕ) (ht : t < r) : Fintype.card (TemperleyLiebB.MonicDiagram t n) =
        Fintype.card (Path r n (t + 1)) := by
      by_cases h : t + 1 < r
      · exact ih (by omega) h
      · rw [TemperleyLiebB.MonicDiagram.card_of_lt (by omega), card_path_of_le n (by omega)]
    rw [card_path_succ r n (m + 1) (by omega) hm]
    rcases m with - | m
    · rw [TemperleyLiebB.MonicDiagram.card_zero_succ, h 1 hm, card_path_end_zero, zero_add]
    · rw [TemperleyLiebB.MonicDiagram.card_succ_succ, h m (by omega), h (m + 2) hm]
      rfl

end Published2.Links.JonesPath
