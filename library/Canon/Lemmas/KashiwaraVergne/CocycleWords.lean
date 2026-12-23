import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.Homogeneous

/-!
# Cocycles of Lie series and of cyclic words in two variables

For a series `f` in two noncommuting variables put
`δ f = f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)`, a series in three variables. This file
determines the homogeneous `f` of degree `m` with `δ f = 0`, among the Lie series and, up to
cyclic rotation of words, among all series (Alekseev–Torossian, Theorem 2.1).

* `KV.cocycle_words`: the combinatorial core. The coefficient of a word `v` in `δ f` is a signed
  sum of coefficients of `f` on the words obtained from `v` by forgetting or merging letters; a
  function on the words of length `m ≥ 3` in two letters for which all these sums vanish is
  constant on the words containing both letters and zero on the two others, so it gives the
  coefficients of a multiple of `(x + y) ^ m - x ^ m - y ^ m`.
* `KV.eq_zero_of_delta_eq_zero`: a homogeneous Lie series `f` of degree `m ≥ 3` with `δ f = 0`
  vanishes, because `(x + y) ^ m - x ^ m - y ^ m` does not vanish at `y = x`.
* `KV.exists_tr_eq_of_delta_eq_zero`: if `f` is homogeneous of degree `m` and the class of
  `δ f` in `tr` vanishes, the class of `f` is a multiple of the class of
  `x ^ m + y ^ m - (x + y) ^ m`; here the sums of the coefficients of `f` over the cyclic
  rotations of a word play the part of the coefficients.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### Words -/

/-- The values of the two maps of letters on the letter attached to a pair of letters. -/
private theorem cocycle_letter : ∀ a b : Fin 2, (a = 1 → b = 1) →
    (![0, 0, 1] : Fin 3 → Fin 2) (if a = 1 then 2 else if b = 1 then 1 else 0) = a ∧
      (![0, 1, 1] : Fin 3 → Fin 2) (if a = 1 then 2 else if b = 1 then 1 else 0) = b := by
  decide

/-- On a word without the letter `0`, forgetting `0` is the map of letters `![0, 0, 1]`. -/
private theorem filterMap_eq_map_of_zero_notMem {v : List (Fin 3)} (h : (0 : Fin 3) ∉ v) :
    v.filterMap ![none, some 0, some 1] = v.map (![0, 0, 1] : Fin 3 → Fin 2) := by
  have key : ∀ x : Fin 3, x ≠ 0 →
      (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) x = (some ∘ ![0, 0, 1]) x := by
    decide
  rw [← List.filterMap_eq_map]
  exact List.filterMap_congr fun x hx => key x fun h0 => h (h0 ▸ hx)

/-- On a word without the letter `2`, forgetting `2` is the map of letters `![0, 1, 1]`. -/
private theorem filterMap_eq_map_of_two_notMem {v : List (Fin 3)} (h : (2 : Fin 3) ∉ v) :
    v.filterMap ![some 0, some 1, none] = v.map (![0, 1, 1] : Fin 3 → Fin 2) := by
  have key : ∀ x : Fin 3, x ≠ 2 →
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) x = (some ∘ ![0, 1, 1]) x := by
    decide
  rw [← List.filterMap_eq_map]
  exact List.filterMap_congr fun x hx => key x fun h0 => h (h0 ▸ hx)

/-- The cocycle equations on the words of length `m`, for a function `c` on the words in two
letters: the coefficients of `f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)` vanish on the words
of length `m` in three letters, when `c` gives the coefficients of `f`. -/
private def IsCocycleOn (m : ℕ) (c : List (Fin 2) → K) : Prop :=
  ∀ v : List (Fin 3), v.length = m →
    (if (0 : Fin 3) ∈ v then 0 else c (v.filterMap ![none, some 0, some 1])) -
      c (v.map ![0, 0, 1]) + c (v.map ![0, 1, 1]) -
      (if (2 : Fin 3) ∈ v then 0 else c (v.filterMap ![some 0, some 1, none])) = 0

/-- A cocycle vanishes on the word `x ^ m`, for `m ≥ 1`. -/
private theorem IsCocycleOn.replicate_zero {m : ℕ} (hm : 1 ≤ m) {c : List (Fin 2) → K}
    (h : IsCocycleOn m c) : c (List.replicate m 0) = 0 := by
  have hv := h (List.replicate m 0) List.length_replicate
  have h0 : (0 : Fin 3) ∈ List.replicate m (0 : Fin 3) :=
    List.mem_replicate.mpr ⟨by omega, rfl⟩
  have h2 : (2 : Fin 3) ∉ List.replicate m (0 : Fin 3) := fun h2 =>
    absurd (List.eq_of_mem_replicate h2) (by decide)
  rw [if_pos h0, if_neg h2, filterMap_eq_map_of_two_notMem h2] at hv
  simp only [List.map_replicate, Matrix.cons_val_zero] at hv
  linear_combination -hv

/-- A cocycle vanishes on the word `y ^ m`, for `m ≥ 1`. -/
private theorem IsCocycleOn.replicate_one {m : ℕ} (hm : 1 ≤ m) {c : List (Fin 2) → K}
    (h : IsCocycleOn m c) : c (List.replicate m 1) = 0 := by
  have hv := h (List.replicate m 2) List.length_replicate
  have h2 : (2 : Fin 3) ∈ List.replicate m (2 : Fin 3) :=
    List.mem_replicate.mpr ⟨by omega, rfl⟩
  have h0 : (0 : Fin 3) ∉ List.replicate m (2 : Fin 3) := fun h0 =>
    absurd (List.eq_of_mem_replicate h0) (by decide)
  rw [if_pos h2, if_neg h0, filterMap_eq_map_of_zero_notMem h0] at hv
  simp only [List.map_replicate] at hv
  have e1 : (![0, 0, 1] : Fin 3 → Fin 2) 2 = 1 := rfl
  have e2 : (![0, 1, 1] : Fin 3 → Fin 2) 2 = 1 := rfl
  rw [e1, e2] at hv
  linear_combination hv

/-- A cocycle takes the same value on two words of which the second is obtained from the first
by changing letters `x` to `y`, when the first word has a letter `y` and the second a letter
`x`. -/
private theorem IsCocycleOn.mono {m : ℕ} {c : List (Fin 2) → K} (h : IsCocycleOn m c)
    (u u' : Fin m → Fin 2) (hle : ∀ i, u i = 1 → u' i = 1) (hu : ∃ i, u i = 1)
    (hu' : ∃ i, u' i = 0) : c (List.ofFn u) = c (List.ofFn u') := by
  obtain ⟨q, hq⟩ := hu
  obtain ⟨p, hp⟩ := hu'
  have hv := h (List.ofFn fun i => if u i = 1 then 2 else if u' i = 1 then 1 else 0)
    List.length_ofFn
  have h0 : (0 : Fin 3) ∈ List.ofFn fun i => if u i = 1 then (2 : Fin 3) else
      if u' i = 1 then 1 else 0 := by
    rw [List.mem_ofFn]
    refine ⟨p, ?_⟩
    have hup : u p ≠ 1 := fun h1 => by simp [hle p h1] at hp
    simp [hup, hp]
  have h2 : (2 : Fin 3) ∈ List.ofFn fun i => if u i = 1 then (2 : Fin 3) else
      if u' i = 1 then 1 else 0 := by
    rw [List.mem_ofFn]
    exact ⟨q, by simp [hq]⟩
  rw [if_pos h0, if_pos h2, List.map_ofFn, List.map_ofFn] at hv
  have e1 : (![0, 0, 1] : Fin 3 → Fin 2) ∘
      (fun i => if u i = 1 then 2 else if u' i = 1 then 1 else 0) = u :=
    funext fun i => (cocycle_letter (u i) (u' i) (hle i)).1
  have e2 : (![0, 1, 1] : Fin 3 → Fin 2) ∘
      (fun i => if u i = 1 then 2 else if u' i = 1 then 1 else 0) = u' :=
    funext fun i => (cocycle_letter (u i) (u' i) (hle i)).2
  rw [e1, e2] at hv
  linear_combination -hv

omit [Field K] in
/-- A word in two letters without the letter `0` is a power of the letter `1`. -/
private theorem eq_replicate_one_of_zero_notMem {u : List (Fin 2)} (h : (0 : Fin 2) ∉ u) :
    u = List.replicate u.length 1 := by
  have two : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
  exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => two b fun hb0 => h (hb0 ▸ hb)⟩

omit [Field K] in
/-- A word in two letters without the letter `1` is a power of the letter `0`. -/
private theorem eq_replicate_zero_of_one_notMem {u : List (Fin 2)} (h : (1 : Fin 2) ∉ u) :
    u = List.replicate u.length 0 := by
  have two : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
  exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => two b fun hb1 => h (hb1 ▸ hb)⟩

/-- A cocycle on the words of length `m ≥ 1` vanishes on the words with one letter only. -/
private theorem IsCocycleOn.eq_zero_of_not_both {m : ℕ} (hm : 1 ≤ m) {c : List (Fin 2) → K}
    (h : IsCocycleOn m c) {u : List (Fin 2)} (hu : u.length = m)
    (h01 : ¬((0 : Fin 2) ∈ u ∧ (1 : Fin 2) ∈ u)) : c u = 0 := by
  rw [not_and_or] at h01
  rcases h01 with h0 | h1
  · rw [eq_replicate_one_of_zero_notMem h0, hu]
    exact h.replicate_one hm
  · rw [eq_replicate_zero_of_one_notMem h1, hu]
    exact h.replicate_zero hm

/-- The combinatorial core of Theorem 2.1: a function on the words of length `m ≥ 3` in two
letters that satisfies the cocycle equations is constant on the words containing both letters
and vanishes on the two other words. -/
theorem cocycle_words {m : ℕ} (hm : 3 ≤ m) (c : List (Fin 2) → K)
    (h : ∀ v : List (Fin 3), v.length = m →
      (if (0 : Fin 3) ∈ v then 0 else c (v.filterMap ![none, some 0, some 1])) -
        c (v.map ![0, 0, 1]) + c (v.map ![0, 1, 1]) -
        (if (2 : Fin 3) ∈ v then 0 else c (v.filterMap ![some 0, some 1, none])) = 0) :
    ∃ c₀ : K, ∀ u : List (Fin 2), u.length = m →
      c u = if (0 : Fin 2) ∈ u ∧ (1 : Fin 2) ∈ u then c₀ else 0 := by
  have h' : IsCocycleOn m c := h
  -- the words with a single letter `1` all have the same value
  let q₀ : Fin m := ⟨0, by omega⟩
  let e : Fin m → Fin m → Fin 2 := fun q i => if i = q then 1 else 0
  have he : ∀ q, c (List.ofFn (e q)) = c (List.ofFn (e q₀)) := by
    intro q
    by_cases hq : q = q₀
    · rw [hq]
    obtain ⟨p, hpq, hp0⟩ : ∃ p : Fin m, p ≠ q ∧ p ≠ q₀ := by
      by_cases h1 : q = ⟨1, by omega⟩
      · exact ⟨⟨2, by omega⟩, by simp [h1, Fin.ext_iff], by simp [q₀, Fin.ext_iff]⟩
      · exact ⟨⟨1, by omega⟩, fun h => h1 h.symm, by simp [q₀, Fin.ext_iff]⟩
    have hw : ∀ r, (r = q ∨ r = q₀) →
        c (List.ofFn (e r)) =
          c (List.ofFn fun i => if i = q ∨ i = q₀ then (1 : Fin 2) else 0) := by
      intro r hr
      refine h'.mono _ _ (fun i hi => ?_) ⟨r, by simp [e]⟩ ⟨p, by simp [hpq, hp0]⟩
      have hir : i = r := by
        by_contra hne
        simp [e, hne] at hi
      rcases hr with hr | hr <;> simp [hir, hr]
    rw [hw q (Or.inl rfl), hw q₀ (Or.inr rfl)]
  refine ⟨c (List.ofFn (e q₀)), fun u hu => ?_⟩
  by_cases h01 : (0 : Fin 2) ∈ u ∧ (1 : Fin 2) ∈ u
  · rw [if_pos h01]
    subst hu
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp h01.1
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp h01.2
    rw [← he q]
    have := h'.mono (e q) u.get (fun i hi => ?_) ⟨q, by simp [e]⟩ ⟨p, hp⟩
    · rw [List.ofFn_get] at this
      exact this.symm
    · have hiq : i = q := by
        by_contra hne
        simp [e, hne] at hi
      rw [hiq, hq]
  · rw [if_neg h01]
    exact h'.eq_zero_of_not_both (by omega) hu h01

/-! ### Coefficients of the coboundary -/

/-- The coefficients of `f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)`. -/
private theorem coeff_delta (f : Ass K (Fin 2)) (v : List (Fin 3)) :
    coeff v (subst ![gen 1, gen 2] f - subst ![gen 0 + gen 1, gen 2] f +
      subst ![gen 0, gen 1 + gen 2] f - subst ![gen 0, gen 1] f : Ass K (Fin 3)) =
      (if (0 : Fin 3) ∈ v then 0 else coeff (v.filterMap ![none, some 0, some 1]) f) -
        coeff (v.map ![0, 0, 1]) f + coeff (v.map ![0, 1, 1]) f -
        (if (2 : Fin 3) ∈ v then 0 else coeff (v.filterMap ![some 0, some 1, none]) f) := by
  have a1 : (∀ i ∈ v, ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) i).isSome) ↔
      (0 : Fin 3) ∉ v := by
    have key : ∀ i : Fin 3,
        ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) i).isSome ↔ i ≠ 0 := by decide
    simp only [key]
    exact ⟨fun h h0 => h 0 h0 rfl, fun h i hi hi0 => h (hi0 ▸ hi)⟩
  have a4 : (∀ i ∈ v, ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) i).isSome) ↔
      (2 : Fin 3) ∉ v := by
    have key : ∀ i : Fin 3,
        ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) i).isSome ↔ i ≠ 2 := by decide
    simp only [key]
    exact ⟨fun h h0 => h 2 h0 rfl, fun h i hi hi0 => h (hi0 ▸ hi)⟩
  have a2 : ∀ i ∈ v, ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) i).isSome := by
    have key : ∀ i : Fin 3,
        ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) i).isSome := by decide
    exact fun i _ => key i
  have a3 : ∀ i ∈ v, ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) i).isSome := by
    have key : ∀ i : Fin 3,
        ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) i).isSome := by decide
    exact fun i _ => key i
  have b2 : v.filterMap (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      v.map ![0, 0, 1] := by
    have key : (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) = some ∘ ![0, 0, 1] := by
      decide
    rw [key, List.filterMap_eq_map]
  have b3 : v.filterMap (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) =
      v.map ![0, 1, 1] := by
    have key : (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) = some ∘ ![0, 1, 1] := by
      decide
    rw [key, List.filterMap_eq_map]
  rw [← strandSum_none_zero_one, ← strandSum_zero_zero_one, ← strandSum_zero_one_one,
    ← strandSum_zero_one_none, map_sub, map_add, map_sub, coeff_subst_strandSum,
    coeff_subst_strandSum, coeff_subst_strandSum, coeff_subst_strandSum, if_pos a2, if_pos a3,
    b2, b3]
  simp only [a1, a4, ite_not]

/-! ### Coefficients of powers -/

/-- Substitution commutes with powers. -/
private theorem subst_pow {X Y : Type*} (b : X → Ass K Y) (g : Ass K X) (k : ℕ) :
    subst b (g ^ k) = subst b g ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, subst_one]
  | succ k ih => rw [pow_succ, pow_succ, subst_mul, ih]

/-- The coefficients of `x ^ m`: one on the word `x ^ m`, zero on every other word. -/
private theorem coeff_gen_pow {X : Type*} [DecidableEq X] (x : X) (m : ℕ) (w : List X) :
    coeff w ((gen x : Ass K X) ^ m) = if w = List.replicate m x then 1 else 0 := by
  rw [← Ass.coeff_prod_map_gen, List.map_replicate, List.prod_replicate]

/-- The coefficients of `(x + y) ^ m`: one on every word of length `m`. -/
private theorem coeff_gen_add_gen_pow (m : ℕ) (w : List (Fin 2)) :
    coeff w ((gen 0 + gen 1 : Ass K (Fin 2)) ^ m) = if w.length = m then 1 else 0 := by
  have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  induction m generalizing w with
  | zero =>
    rw [pow_zero, coeff_one]
    cases w <;> simp
  | succ m ih =>
    rw [pow_succ', add_mul, map_add, coeff_gen_mul, coeff_gen_mul]
    cases w with
    | nil => simp
    | cons a w =>
      rw [List.head?_cons, List.tail_cons, ih, List.length_cons]
      rcases two a with rfl | rfl <;> simp

/-- The coefficients of `x ^ m + y ^ m - (x + y) ^ m` for `m ≥ 1`: minus one on the words of
length `m` that contain both letters, zero elsewhere. -/
private theorem coeff_gen_pow_add_gen_pow_sub {m : ℕ} (hm : 1 ≤ m) (w : List (Fin 2)) :
    coeff w (gen 0 ^ m + gen 1 ^ m - (gen 0 + gen 1) ^ m : Ass K (Fin 2)) =
      if w.length = m ∧ (0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w then -1 else 0 := by
  rw [map_sub, map_add, coeff_gen_pow, coeff_gen_pow, coeff_gen_add_gen_pow]
  by_cases hw : w.length = m
  · subst hw
    have r0 : w = List.replicate w.length 0 ↔ (1 : Fin 2) ∉ w :=
      ⟨fun h h1 => absurd (List.eq_of_mem_replicate (h ▸ h1)) (by decide),
        eq_replicate_zero_of_one_notMem⟩
    have r1 : w = List.replicate w.length 1 ↔ (0 : Fin 2) ∉ w :=
      ⟨fun h h0 => absurd (List.eq_of_mem_replicate (h ▸ h0)) (by decide),
        eq_replicate_one_of_zero_notMem⟩
    have hne : (0 : Fin 2) ∈ w ∨ (1 : Fin 2) ∈ w := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < w.length)
      have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases two a with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr ha
    simp only [r0, r1, true_and, if_true]
    by_cases h0 : (0 : Fin 2) ∈ w <;> by_cases h1 : (1 : Fin 2) ∈ w <;> simp [h0, h1] at hne ⊢
  · have n0 : w ≠ List.replicate m 0 := fun h => hw (by rw [h, List.length_replicate])
    have n1 : w ≠ List.replicate m 1 := fun h => hw (by rw [h, List.length_replicate])
    simp [hw, n0, n1]

/-! ### The cohomology of `lie` and of `tr` in two variables -/

section

variable [CharZero K]

/-- Theorem 2.1 for `lie`, degrees `≥ 3`: a homogeneous Lie series `f` of degree `m ≥ 3` in two
variables with `f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y) = 0` vanishes. -/
theorem eq_zero_of_delta_eq_zero {m : ℕ} (hm : 3 ≤ m) {f : Ass K (Fin 2)}
    (hf : f ∈ lie K (Fin 2)) (hh : f ∈ homPart K (Fin 2) m)
    (h : subst ![gen 1, gen 2] f - subst ![gen 0 + gen 1, gen 2] f +
      subst ![gen 0, gen 1 + gen 2] f - subst ![gen 0, gen 1] f = (0 : Ass K (Fin 3))) :
    f = 0 := by
  obtain ⟨c₀, hc⟩ := cocycle_words hm (fun u => coeff u f) fun v _ => by
    rw [← coeff_delta, h, map_zero]
  -- `f` is a multiple of `x ^ m + y ^ m - (x + y) ^ m`
  have hfe : f = (-c₀) • (gen 0 ^ m + gen 1 ^ m - (gen 0 + gen 1) ^ m) := by
    refine Ass.ext fun w => ?_
    rw [map_smul, coeff_gen_pow_add_gen_pow_sub (by omega), smul_eq_mul]
    by_cases hw : w.length = m
    · rw [hc w hw]
      by_cases h01 : (0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w
      · rw [if_pos h01, if_pos ⟨hw, h01⟩]
        ring
      · rw [if_neg h01, if_neg fun h => h01 h.2, mul_zero]
    · rw [Ass.mem_homPart_iff_coeff.mp hh w hw, if_neg fun h => hw h.1, mul_zero]
  -- setting `y = x` gives a Lie series in one variable, which vanishes in degree `m`
  have hc0 : c₀ = 0 := by
    have h1 : subst (fun _ : Fin 2 => (gen () : Ass K Unit)) f ∈ lie K Unit :=
      Ass.subst_mem_lie (fun _ => gen_mem_lie ()) hf
    have h2 := coeff_replicate_of_mem_lie h1 () (k := m) (by omega)
    have hg : ∀ i : Fin 2, subst (fun _ : Fin 2 => (gen () : Ass K Unit)) (gen i) = gen () :=
      fun i => subst_gen_of_coeff_nil (by simp [coeff_gen])
    rw [hfe, map_smul, map_sub, map_add, subst_pow, subst_pow, subst_pow, map_add, hg, hg,
      ← two_smul K (gen () : Ass K Unit), smul_pow, map_smul, map_sub, map_add, map_smul,
      coeff_replicate_gen_pow, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one] at h2
    have h3 : (1 : K) + 1 - 2 ^ m ≠ 0 := by
      have h4 : ((2 ^ m : ℕ) : K) ≠ ((2 : ℕ) : K) := by
        rw [Ne, Nat.cast_inj]
        intro h5
        have h6 : m = 1 := Nat.pow_right_injective le_rfl (by simpa using h5)
        omega
      intro h5
      apply h4
      push_cast
      linear_combination -h5
    rcases mul_eq_zero.mp h2 with h5 | h5
    · exact neg_eq_zero.mp h5
    · exact absurd h5 h3
  rw [hfe, hc0, neg_zero, zero_smul]

/-- Theorem 2.1 for `tr`: a homogeneous element `tr f` of degree `m` of `tr_2` with
`δ (tr f) = 0` is a multiple of `δ (tr x ^ m) = tr (x ^ m + y ^ m - (x + y) ^ m)`. -/
theorem exists_tr_eq_of_delta_eq_zero {m : ℕ} {f : Ass K (Fin 2)}
    (hh : f ∈ homPart K (Fin 2) m)
    (h : tr.mk (subst ![gen 1, gen 2] f - subst ![gen 0 + gen 1, gen 2] f +
      subst ![gen 0, gen 1 + gen 2] f - subst ![gen 0, gen 1] f : Ass K (Fin 3)) = 0) :
    ∃ c : K, tr.mk f = tr.mk (c • (gen 0 ^ m + gen 1 ^ m - (gen 0 + gen 1) ^ m)) := by
  -- in degree zero the class of `f` vanishes
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, ?_⟩
    rw [zero_smul, map_zero, tr.mk_eq_zero_iff_sum_coeff_rotate]
    intro w hw
    refine Finset.sum_eq_zero fun i _ => Ass.mem_homPart_iff_coeff.mp hh _ ?_
    rw [List.length_rotate]
    exact fun h0 => hw (List.length_eq_zero_iff.mp h0)
  -- the sums of the coefficients of `f` over the cyclic rotations of a word form a cocycle
  set C : List (Fin 2) → K := fun u => ∑ i ∈ Finset.range u.length, coeff (u.rotate i) f
    with hC
  have hCmap : ∀ (v : List (Fin 3)) (g : Fin 3 → Fin 2),
      C (v.map g) = ∑ i ∈ Finset.range v.length, coeff ((v.rotate i).map g) f := by
    intro v g
    simp only [hC, List.length_map, List.map_rotate]
  have hcoc : IsCocycleOn m C := by
    intro v hv
    have hv0 : v ≠ [] := by
      rintro rfl
      simp at hv
      omega
    have key := tr.mk_eq_zero_iff_sum_coeff_rotate.mp h v hv0
    simp only [coeff_delta, List.mem_rotate] at key
    by_cases h0 : (0 : Fin 3) ∈ v <;> by_cases h2 : (2 : Fin 3) ∈ v
    · simp only [if_pos h0, if_pos h2, hCmap] at key ⊢
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero]
        using key
    · have e : ∀ i, (v.rotate i).filterMap ![some 0, some 1, none] =
          (v.rotate i).map (![0, 1, 1] : Fin 3 → Fin 2) := fun i =>
        filterMap_eq_map_of_two_notMem (by rwa [List.mem_rotate])
      simp only [if_pos h0, if_neg h2, filterMap_eq_map_of_two_notMem h2, hCmap, e] at key ⊢
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero]
        using key
    · have e : ∀ i, (v.rotate i).filterMap ![none, some 0, some 1] =
          (v.rotate i).map (![0, 0, 1] : Fin 3 → Fin 2) := fun i =>
        filterMap_eq_map_of_zero_notMem (by rwa [List.mem_rotate])
      simp only [if_neg h0, if_pos h2, filterMap_eq_map_of_zero_notMem h0, hCmap, e] at key ⊢
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero]
        using key
    · have e : ∀ i, (v.rotate i).filterMap ![some 0, some 1, none] =
          (v.rotate i).map (![0, 1, 1] : Fin 3 → Fin 2) := fun i =>
        filterMap_eq_map_of_two_notMem (by rwa [List.mem_rotate])
      have e' : ∀ i, (v.rotate i).filterMap ![none, some 0, some 1] =
          (v.rotate i).map (![0, 0, 1] : Fin 3 → Fin 2) := fun i =>
        filterMap_eq_map_of_zero_notMem (by rwa [List.mem_rotate])
      simp only [if_neg h0, if_neg h2, filterMap_eq_map_of_zero_notMem h0,
        filterMap_eq_map_of_two_notMem h2, hCmap, e, e'] at key ⊢
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero]
        using key
  -- it is constant on the words with both letters and vanishes on the others
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : K, ∀ u : List (Fin 2), u.length = m →
      C u = if (0 : Fin 2) ∈ u ∧ (1 : Fin 2) ∈ u then C₀ else 0 := by
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · refine ⟨C [0, 1], fun u hu => ?_⟩
      by_cases h01 : (0 : Fin 2) ∈ u ∧ (1 : Fin 2) ∈ u
      · rw [if_pos h01]
        have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        have hm12 : m = 1 ∨ m = 2 := by omega
        rcases hm12 with rfl | rfl
        · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
          rcases two a with rfl | rfl <;> simp at h01
        · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hu
          rcases two a with rfl | rfl <;> rcases two b with rfl | rfl
          · simp at h01
          · rfl
          · simp only [hC, List.length_cons, List.length_nil, Finset.sum_range_succ,
              Finset.sum_range_zero, zero_add]
            have r1 : ([1, 0] : List (Fin 2)).rotate 1 = [0, 1] := rfl
            have r2 : ([0, 1] : List (Fin 2)).rotate 1 = [1, 0] := rfl
            rw [List.rotate_zero, List.rotate_zero, r1, r2, add_comm]
          · simp at h01
      · rw [if_neg h01]
        exact hcoc.eq_zero_of_not_both hm hu h01
    · exact cocycle_words hm3 C hcoc
  -- the class of `f` is `-C₀ / m` times the class of `x ^ m + y ^ m - (x + y) ^ m`
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨-C₀ / m, ?_⟩
  rw [← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  simp only [map_sub, map_smul, coeff_gen_pow_add_gen_pow_sub hm, List.length_rotate,
    List.mem_rotate, smul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hwm : w.length = m
  · have hCw := hC₀ w hwm
    simp only [hC] at hCw
    rw [hCw, hwm]
    by_cases h01 : (0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w
    · rw [if_pos h01, if_pos ⟨rfl, h01⟩]
      field_simp
      ring
    · rw [if_neg h01, if_neg fun h => h01 h.2, mul_zero, mul_zero, sub_zero]
  · rw [if_neg fun h => hwm h.1, mul_zero, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun i _ => Ass.mem_homPart_iff_coeff.mp hh _ ?_
    rwa [List.length_rotate]

end

end KV
