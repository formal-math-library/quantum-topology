import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.Braid.HurwitzPair
import Canon.Lemmas.GarsideBaxter.Artin.HurwitzMove
import Canon.Lemmas.GarsideBaxter.Artin.Inversion
import Mathlib.Tactic.Module

/-!
# Reflection length and Hurwitz transitivity for words without repetition

For a word `l` without repeated letters in any Coxeter system every factorisation of its product
into reflections has at least `l.length` factors, and those with exactly that number form one
Hurwitz orbit (Baumeister–Dyer–Stump–Wegener).

The proof follows the lengths of the prefixes of a factorisation. A peak is lowered by a Hurwitz
move inside its dihedral orbit: otherwise the orbit `g ^ k a` of the first root would consist of
positive roots that the first reflection makes negative, hence would be periodic, which the form
forbids. A factorisation without peaks deletes one letter of `l` at each step.

* `GarsideBaxter.exists_hurwitzReach_lower_peak`: lowering a peak.
* `GarsideBaxter.reflectionLength_wordProd`: the reflection length.
* `GarsideBaxter.hurwitzReach_map_simple`: transitivity.
-/

namespace GarsideBaxter

open CoxeterSystem Braid

section Peak

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- For two different positive roots some translate of the first under the powers of the product
of their reflections is negative. -/
theorem exists_zpow_not_nonneg {α β : B → ℝ} (hα : IsRoot M α) (hα' : 0 ≤ α) (hβ : IsRoot M β)
    (hβ' : 0 ≤ β) (hne : α ≠ β) :
    ∃ k : ℤ, ¬0 ≤ M.titsRepresentation ((reflectionOf M α * reflectionOf M β) ^ k) α := by
  by_contra hall
  push Not at hall
  set a := reflectionOf M α with ha
  set g := a * reflectionOf M β with hg
  set o : ℤ → B → ℝ := fun k => M.titsRepresentation (g ^ k) α with ho
  have ha1 : M.titsRepresentation a α = -α := by
    rw [ha, titsRepresentation_reflectionOf hα, rootReflection_self hα]
  have hinv : ∀ k, M.titsRepresentation a (o k) ≤ 0 := fun k => by
    have hga : a * g ^ k = g ^ (-k) * a := by
      have h1 : a * g * a⁻¹ = g⁻¹ := by
        rw [hg, mul_inv_rev, (isReflection_reflectionOf hα).inv,
          (isReflection_reflectionOf hβ).inv, ← mul_assoc, reflectionOf_mul_self hα, one_mul]
      rw [zpow_neg, ← inv_zpow, ← h1, conj_zpow, inv_mul_cancel_right]
    rw [ho, ← Module.End.mul_apply, ← map_mul, hga, map_mul, Module.End.mul_apply, ha1, map_neg,
      neg_nonpos]
    exact hall _
  obtain ⟨i, -, j, -, hij, heq⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo
    (f := o) (t := {γ : B → ℝ | IsRoot M γ ∧ 0 ≤ γ ∧ M.titsRepresentation a γ ≤ 0})
    Set.infinite_univ (fun k _ => ⟨hα.apply _, hall k, hinv k⟩) (finite_inversions a)
  obtain ⟨m, hm, hper⟩ : ∃ m : ℕ, 0 < m ∧ o m = α := by
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    refine ⟨(j - i).toNat, by omega, ?_⟩
    have h2 := congrArg (M.titsRepresentation (g ^ (-i))) heq
    simp only [ho, ← Module.End.mul_apply, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      map_one, Module.End.one_apply] at h2
    rw [ho, Int.toNat_of_nonneg (by omega), sub_eq_neg_add]
    exact h2.symm
  set c := cartanForm M α β with hc
  have hgα : M.titsRepresentation g α = (c ^ 2 - 1) • α - c • β := by
    rw [hg, map_mul, Module.End.mul_apply, titsRepresentation_reflectionOf hβ,
      titsRepresentation_reflectionOf hα, rootReflection_apply, rootReflection_apply,
      cartanForm_comm M β α, map_sub, map_smul, hα.cartanForm_self, ← hc]
    simp only [smul_eq_mul]
    module
  have hgβ : M.titsRepresentation g β = c • α - β := by
    rw [hg, map_mul, Module.End.mul_apply, titsRepresentation_reflectionOf hβ,
      rootReflection_self hβ, titsRepresentation_reflectionOf hα, map_neg, rootReflection_apply,
      ← hc]
    abel
  have hrec : ∀ k : ℤ, o (k + 1 + 1) = (c ^ 2 - 2) • o (k + 1) - o k := fun k => by
    have h2 : M.titsRepresentation g (M.titsRepresentation g α) =
        (c ^ 2 - 2) • M.titsRepresentation g α - α := by
      conv_lhs => rw [hgα, map_sub, map_smul, map_smul, hgα, hgβ]
      rw [hgα]
      module
    simp only [ho, zpow_add_one, map_mul, Module.End.mul_apply]
    rw [h2, map_sub, map_smul]
  set S : B → ℝ := ∑ k ∈ Finset.range m, o k with hS
  have hshift : ∀ f : ℕ → B → ℝ, f m = f 0 →
      ∑ k ∈ Finset.range m, f (k + 1) = ∑ k ∈ Finset.range m, f k := fun f hf => by
    have h1 := Finset.sum_range_succ' f m
    rw [Finset.sum_range_succ, hf] at h1
    exact (add_right_cancel h1).symm
  have hper' : ∀ k : ℕ, o ((m + k : ℕ) : ℤ) = o k := fun k => by
    have : M.titsRepresentation (g ^ (k : ℤ)) (o m) = o k := by rw [hper]
    simp only [ho, ← Module.End.mul_apply, ← map_mul, ← zpow_add] at this ⊢
    rw [← this, Nat.cast_add, add_comm (m : ℤ)]
  have h1 : ∑ k ∈ Finset.range m, o ((k + 1 : ℕ) : ℤ) = S :=
    hshift (fun k => o k) (by simpa using hper' 0)
  have h2 : ∑ k ∈ Finset.range m, o ((k + 1 + 1 : ℕ) : ℤ) = S :=
    (hshift (fun k => o (k + 1 : ℕ)) (by simpa using hper' 1)).trans h1
  have hS0 : S ≠ 0 := fun h0 => hα.ne_zero <| le_antisymm
    (by
      calc α = o ((0 : ℕ) : ℤ) := by simp [ho]
        _ ≤ S := Finset.single_le_sum (f := fun k : ℕ => o k) (fun k _ => hall k)
          (Finset.mem_range.2 hm)
        _ = 0 := h0) hα'
  have hc4 : c ^ 2 = 4 := by
    have h3 : (c ^ 2 - 2) • S - S = S := by
      conv_lhs => arg 1; rw [← h1]
      conv_rhs => rw [← h2]
      rw [hS, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by push_cast; exact (hrec k).symm
    have h4 : (c ^ 2 - 4) • S = 0 := by
      linear_combination (norm := module) h3
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hS0)
  set δ : B → ℝ := (2 : ℝ) • α - c • β with hδ
  have hgδ : M.titsRepresentation g δ = δ := by
    rw [hδ, map_sub, map_smul, map_smul, hgα, hgβ]
    match_scalars <;> linarith
  have hlin : ∀ k : ℕ, o k = α + (k : ℝ) • δ := by
    intro k
    induction k with
    | zero => simp [ho]
    | succ k ih =>
      have h5 : o ((k + 1 : ℕ) : ℤ) = M.titsRepresentation g (o k) := by
        simp only [ho, ← Module.End.mul_apply, ← map_mul, Nat.cast_add_one]
        rw [← zpow_one_add, add_comm]
      rw [h5, ih, map_add, map_smul, hgδ, hgα, Nat.cast_add_one, hδ]
      match_scalars <;> linarith
  have hδ0 : δ = 0 := by
    have h6 := hlin m
    rw [hper] at h6
    exact (smul_eq_zero.1 (left_eq_add.1 h6)).resolve_left (by positivity)
  rcases hβ.eq_or_eq_neg_of_smul hα (c := c / 2) (by
    linear_combination (norm := module) (1 / 2 : ℝ) • hδ0) with h | h
  · exact hne h
  · exact hα.not_nonpos hα' (by rw [h]; exact neg_nonpos.2 hβ')

/-- Conjugating a pair by a power of its product stays in its orbit. -/
theorem hurwitzReach_zpow {G : Type*} [Group G] (a b : G) (k : ℤ) :
    HurwitzReach [a, b] [(a * b) ^ k * a * ((a * b) ^ k)⁻¹, (a * b) ^ k * b * ((a * b) ^ k)⁻¹] := by
  have h : ∀ a b : G, HurwitzReach [a, b]
      [a * b * a * (a * b)⁻¹, a * b * b * (a * b)⁻¹] := fun a b => by
    simpa [mul_assoc] using (HurwitzReach.move [] [] a b).trans
      (HurwitzReach.move [] [] (a * b * a⁻¹) a)
  induction k using Int.induction_on generalizing a b with
  | zero => simpa using HurwitzReach.refl [a, b]
  | succ n ih =>
    refine (h a b).trans ?_
    have hp : a * b * a * (a * b)⁻¹ * (a * b * b * (a * b)⁻¹) = a * b := by group
    have := ih (a * b * a * (a * b)⁻¹) (a * b * b * (a * b)⁻¹)
    rw [hp] at this
    simpa only [zpow_add_one, mul_inv_rev, mul_assoc] using this
  | pred n ih =>
    have h' := h ((a * b)⁻¹ * a * (a * b)) ((a * b)⁻¹ * b * (a * b))
    have hp : (a * b)⁻¹ * a * (a * b) * ((a * b)⁻¹ * b * (a * b)) = a * b := by group
    rw [hp] at h'
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h'
    refine (h'.symm).trans ?_
    have := ih ((a * b)⁻¹ * a * (a * b)) ((a * b)⁻¹ * b * (a * b))
    rw [hp] at this
    simpa only [zpow_sub_one, mul_inv_rev, inv_inv, mul_assoc] using this

/-- **Peaks can be lowered.** If both reflections of a pair go down from the middle of a path,
a pair in the same Hurwitz orbit has a shorter middle. -/
theorem exists_hurwitzReach_lower_peak {α β : B → ℝ} (hα : IsRoot M α) (hα' : 0 ≤ α)
    (hβ : IsRoot M β) (hβ' : 0 ≤ β) (hne : α ≠ β) {x : M.Group}
    (hx : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * reflectionOf M α))
    (hz : M.toCoxeterSystem.length (x * reflectionOf M α * reflectionOf M β) <
      M.toCoxeterSystem.length (x * reflectionOf M α)) :
    ∃ a' b', HurwitzReach [reflectionOf M α, reflectionOf M β] [a', b'] ∧
      M.toCoxeterSystem.length (x * a') < M.toCoxeterSystem.length (x * reflectionOf M α) := by
  set a := reflectionOf M α with ha
  set b := reflectionOf M β with hb
  set g := a * b with hg
  by_contra hcon
  push Not at hcon
  have hfst : ∀ k : ℤ, HurwitzReach [a, b] [g ^ k * a * (g ^ k)⁻¹, g ^ k * b * (g ^ k)⁻¹] :=
    hurwitzReach_zpow a b
  have hα1 : ∀ k : ℤ, reflectionOf M (M.titsRepresentation (g ^ k) α) = g ^ k * a * (g ^ k)⁻¹ :=
    fun k => reflectionOf_titsRepresentation hα _
  have hbg : g ^ (-1 : ℤ) * a = b := by
    rw [hg, zpow_neg_one, mul_inv_rev, (isReflection_reflectionOf hβ).inv, mul_assoc,
      inv_mul_cancel, mul_one]
  -- Neither end of the peak makes a root of the orbit negative.
  have hkey : ∀ (k : ℤ) (γ : B → ℝ), IsRoot M γ → 0 ≤ γ →
      reflectionOf M γ = g ^ k * a * (g ^ k)⁻¹ →
      ¬M.titsRepresentation x γ ≤ 0 ∧ ¬M.titsRepresentation (x * g) γ ≤ 0 := by
    intro k γ hγ hγ' hr
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (length_mul_reflectionOf_lt_iff hγ hγ' x).2 h
      rw [hr] at this
      have := hcon _ _ (hfst k)
      omega
    · have := (length_mul_reflectionOf_lt_iff hγ hγ' (x * g)).2 h
      rw [hr] at this
      rw [show x * g = x * a * b from (mul_assoc _ _ _).symm] at this
      obtain ⟨q', hq⟩ : ∃ q', HurwitzReach [a, b] [g * (g ^ k * a * (g ^ k)⁻¹), q'] := by
        refine ⟨g ^ k * a * (g ^ k)⁻¹, (hfst k).trans ?_⟩
        have hprod : g * (g ^ k * a * (g ^ k)⁻¹) = g ^ k * a * (g ^ k)⁻¹ *
            (g ^ k * b * (g ^ k)⁻¹) * (g ^ k * a * (g ^ k)⁻¹) := by
          rw [show g ^ k * a * (g ^ k)⁻¹ * (g ^ k * b * (g ^ k)⁻¹) = g ^ k * g * (g ^ k)⁻¹ by
            simp only [hg, mul_assoc, inv_mul_cancel_left],
            (Commute.zpow_self g k).eq, mul_inv_cancel_right]
        have := HurwitzReach.move [] [] (g ^ k * a * (g ^ k)⁻¹) (g ^ k * b * (g ^ k)⁻¹)
        have hinv : (g ^ k * a * (g ^ k)⁻¹)⁻¹ = g ^ k * a * (g ^ k)⁻¹ := by
          rw [← hr, (isReflection_reflectionOf hγ).inv]
        simpa [hprod, hinv] using this
      have h2 := hcon _ _ hq
      rw [← mul_assoc, show x * g = x * a * b from (mul_assoc _ _ _).symm] at h2
      omega
  obtain ⟨k, hk⟩ := exists_zpow_not_nonneg hα hα' hβ hβ' hne
  -- Hence consecutive roots of the orbit have the same sign.
  have hstep : ∀ j : ℤ, 0 ≤ M.titsRepresentation (g ^ j) α ↔
      0 ≤ M.titsRepresentation (g ^ (j + 1)) α := by
    intro j
    have hg1 : M.titsRepresentation (x * g) (M.titsRepresentation (g ^ j) α) =
        M.titsRepresentation x (M.titsRepresentation (g ^ (j + 1)) α) := by
      simp only [← Module.End.mul_apply, ← map_mul, mul_assoc]
      rw [← zpow_one_add, add_comm]
    constructor <;> intro h
    · by_contra h'
      have hneg := (((hα.apply (g ^ (j + 1))).nonneg_or_nonpos).resolve_left h')
      have h1 := (hkey j _ (hα.apply _) h (hα1 j)).2
      have h2 := (hkey (j + 1) _ (hα.apply _).neg (neg_nonneg.2 hneg)
        ((reflectionOf_neg (hα.apply _)).trans (hα1 _))).1
      rw [hg1] at h1
      rw [map_neg, neg_nonpos] at h2
      exact ((hα.apply (g ^ (j + 1))).apply x).nonneg_or_nonpos.elim h2 h1
    · by_contra h'
      have hneg := (((hα.apply (g ^ j)).nonneg_or_nonpos).resolve_left h')
      have h1 := (hkey j _ (hα.apply _).neg (neg_nonneg.2 hneg)
        ((reflectionOf_neg (hα.apply _)).trans (hα1 _))).2
      have h2 := (hkey (j + 1) _ (hα.apply _) h (hα1 _)).1
      rw [map_neg, hg1, neg_nonpos] at h1
      exact ((hα.apply (g ^ (j + 1))).apply x).nonneg_or_nonpos.elim h1 h2
  refine hk ?_
  clear hk
  induction k using Int.induction_on with
  | zero => simpa using hα'
  | succ n ih => exact (hstep _).1 ih
  | pred n ih => exact (hstep _).2 (by simpa using ih)

end Peak

section Transitivity

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- The sum of the lengths along the path that starts at `x` and follows the list. -/
noncomputable def pathLengthSum (x : M.Group) : List M.Group → ℕ
  | [] => 0
  | t :: L => M.toCoxeterSystem.length (x * t) + pathLengthSum (x * t) L

omit [Fintype B] [DecidableEq B] in
/-- The length sum of a concatenated path. -/
theorem pathLengthSum_append (x : M.Group) (p q : List M.Group) :
    pathLengthSum x (p ++ q) = pathLengthSum x p + pathLengthSum (x * p.prod) q := by
  induction p generalizing x with
  | nil => simp [pathLengthSum]
  | cons t p ih => simp [pathLengthSum, ih, mul_assoc, add_assoc]

omit [Fintype B] [DecidableEq B] in
/-- On a path of reflections without a peak the last step goes up. -/
theorem length_prod_lt_of_no_peak {L : List M.Group} {t : M.Group}
    (hL : ∀ r ∈ L ++ [t], M.toCoxeterSystem.IsReflection r)
    (hpk : ∀ p a b q, L ++ [t] = p ++ a :: b :: q →
      M.toCoxeterSystem.length p.prod < M.toCoxeterSystem.length (p.prod * a) →
      ¬M.toCoxeterSystem.length (p.prod * a * b) < M.toCoxeterSystem.length (p.prod * a)) :
    M.toCoxeterSystem.length L.prod < M.toCoxeterSystem.length (L ++ [t]).prod := by
  induction L using List.reverseRecOn generalizing t with
  | nil =>
    have ht := (hL t (by simp)).length_mul_left_ne 1
    simp only [one_mul, length_one] at ht
    simp [Nat.pos_of_ne_zero ht]
  | append_singleton L u ih =>
    have hup := ih (t := u) (fun r hr => hL r (List.mem_append_left _ hr))
      fun p a b q h => hpk p a b (q ++ [t]) (by simp [h])
    simp only [List.prod_append, List.prod_singleton] at hup ⊢
    have hdown := hpk L u t [] (by simp) hup
    have hne := (hL t (by simp)).length_mul_left_ne (L.prod * u)
    omega

/-- A reflection factorisation of a word without repetition has at least as many factors as the
word has letters, and with as many it is reached by Hurwitz moves from the word. -/
theorem length_le_and_hurwitzReach {L : List M.Group}
    (hL : ∀ t ∈ L, M.toCoxeterSystem.IsReflection t) {l : List B} (hl : l.Nodup)
    (h : L.prod = M.toCoxeterSystem.wordProd l) :
    l.length ≤ L.length ∧ (l.length = L.length → HurwitzReach L (l.map M.simple)) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L l with
  | _ n ihn =>
    induction hS : pathLengthSum 1 L using Nat.strong_induction_on generalizing L with
    | _ S ihS =>
      by_cases hpk : ∃ p a b q, L = p ++ a :: b :: q ∧
          M.toCoxeterSystem.length p.prod < M.toCoxeterSystem.length (p.prod * a) ∧
          M.toCoxeterSystem.length (p.prod * a * b) < M.toCoxeterSystem.length (p.prod * a)
      · obtain ⟨p, a, b, q, rfl, hup, hdown⟩ := hpk
        obtain ⟨α, hα, hα', rfl⟩ := isReflection_iff.1 (hL a (by simp))
        obtain ⟨β, hβ, hβ', rfl⟩ := isReflection_iff.1 (hL b (by simp))
        by_cases hne : α = β
        · subst hne
          have := (ihn (p ++ q).length (by rw [← hn]; simp)
            (fun t ht => hL t (by simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto)) hl
            (by rw [← h]; simp [← mul_assoc, reflectionOf_mul_self hα]) rfl).1
          simp only [List.length_append, List.length_cons] at this hn ⊢
          exact ⟨by omega, fun hh => absurd hh (by omega)⟩
        · obtain ⟨a', b', he, hlt⟩ := exists_hurwitzReach_lower_peak hα hα' hβ hβ' hne hup hdown
          have he' := HurwitzReach.append_left_right he p q
          simp only [List.append_assoc, List.cons_append, List.nil_append] at he'
          have hab : reflectionOf M α * reflectionOf M β = a' * b' := by simpa using he.prod_eq.symm
          have hmeas : pathLengthSum 1 (p ++ a' :: b' :: q) < S := by
            rw [← hS, pathLengthSum_append, pathLengthSum_append]
            simp only [pathLengthSum, one_mul, mul_assoc _ a', mul_assoc _ (reflectionOf M α), hab]
            omega
          obtain ⟨h1, h2⟩ := ihS _ hmeas
            ((HurwitzReach.forall_mem_iff (h := he') (p := M.toCoxeterSystem.IsReflection)
              fun g x => M.toCoxeterSystem.isReflection_conj_iff g x).1 hL)
            (he'.prod_eq.trans h) (he'.length_eq.trans hn) rfl
          exact ⟨h1, fun hh => he'.trans (h2 hh)⟩
      · push Not at hpk
        rcases List.eq_nil_or_concat' L with rfl | ⟨L₀, t, rfl⟩
        · have h0 := (isReduced_of_nodup_toCoxeterSystem (M := M) hl).eq
          simp only [List.prod_nil] at h
          rw [← h, length_one] at h0
          obtain rfl := List.eq_nil_of_length_eq_zero h0.symm
          exact ⟨Nat.zero_le _, fun _ => HurwitzReach.refl _⟩
        have hlast := length_prod_lt_of_no_peak hL fun p a b q e h1 =>
          not_lt.2 (hpk p a b q e h1)
        obtain ⟨α, hα, hα', rfl⟩ := isReflection_iff.1 (hL t (by simp))
        simp only [List.prod_append, List.prod_singleton] at h hlast
        have hprod : L₀.prod = M.toCoxeterSystem.wordProd l * reflectionOf M α := by
          rw [← h, mul_assoc, reflectionOf_mul_self hα, mul_one]
        have hneg : M.titsRepresentation (M.toCoxeterSystem.wordProd l) α ≤ 0 := by
          rw [← length_mul_reflectionOf_lt_iff hα hα', ← hprod, ← h]
          exact hlast
        obtain ⟨l₁, i, l₂, rfl, hi, hdel⟩ := exists_split_of_apply_nonpos hα hα' hneg
        obtain ⟨h1, h2⟩ := ihn L₀.length (by rw [← hn]; simp)
          (fun r hr => hL r (List.mem_append_left _ hr))
          (hl.sublist ((List.sublist_cons_self i l₂).append_left l₁)) (hprod.trans hdel) rfl
        simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 hn ⊢
        refine ⟨by omega, fun hh => ?_⟩
        refine ((h2 (by omega)).append_right [reflectionOf M α]).trans ?_
        have hmove := HurwitzReach.cons_append_conj (M.simple i) (l₂.map M.simple)
        have hw : (l₂.map M.simple).prod = M.toCoxeterSystem.wordProd l₂ := by
          simp [wordProd]
        have hr : (l₂.map M.simple).prod⁻¹ * M.simple i * (l₂.map M.simple).prod =
            reflectionOf M α := by
          rw [hw, ← reflectionOf_single, ← hi, reflectionOf_titsRepresentation hα]
          simp [mul_assoc]
        rw [hr] at hmove
        simpa using (hmove.symm.append_left (l₁.map M.simple))

end Transitivity

variable {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {l : List B}

omit [Finite B] in
/-- The isomorphism of a Coxeter system maps generators to generators. -/
theorem mulEquiv_simple (i : B) : cs.mulEquiv (cs.simple i) = M.simple i :=
  cs.mulEquiv.apply_symm_apply _

omit [Finite B] in
/-- The isomorphism of a Coxeter system maps the value of a word to the value of the word. -/
theorem mulEquiv_wordProd (ω : List B) :
    cs.mulEquiv (cs.wordProd ω) = M.toCoxeterSystem.wordProd ω := by
  simp [wordProd, map_list_prod, List.map_map, Function.comp_def, mulEquiv_simple]

/-- A factorisation into reflections of a word without repetition has at least as many factors
as the word has letters, and with as many it is reached by Hurwitz moves from the word. -/
theorem length_le_and_hurwitzReach_map_simple (hl : l.Nodup) {L : List W}
    (hL : ∀ t ∈ L, cs.IsReflection t) (h : L.prod = cs.wordProd l) :
    l.length ≤ L.length ∧ (l.length = L.length → HurwitzReach L (l.map cs.simple)) := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨h1, h2⟩ := length_le_and_hurwitzReach (M := M) (L := L.map cs.mulEquiv)
    (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
      obtain ⟨u, i, rfl⟩ := hL r hr
      exact ⟨cs.mulEquiv u, i, by simp [mulEquiv_simple]⟩) hl
    (by rw [← map_list_prod, h, mulEquiv_wordProd])
  rw [List.length_map] at h1 h2
  refine ⟨h1, fun hh => ?_⟩
  have := (h2 hh).map cs.mulEquiv.symm.toMonoidHom
  simpa [List.map_map, Function.comp_def,
    show ∀ i, cs.mulEquiv.symm (M.simple i) = cs.simple i from fun _ => rfl] using this

/-- **Reflection length.** A word without repetition has as reflection length its number of
letters. -/
theorem reflectionLength_wordProd (hl : l.Nodup) :
    reflectionLength cs (cs.wordProd l) = l.length := by
  refine le_antisymm ?_ ?_
  · refine (reflectionLength_prod_le cs (l := l.map cs.simple) fun t ht => ?_).trans_eq
      (List.length_map _)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    exact cs.isReflection_simple i
  · obtain ⟨L, hlen, hL, hprod⟩ := exists_minimal_reflection_word cs (cs.wordProd l)
    exact hlen ▸ (length_le_and_hurwitzReach_map_simple cs hl hL hprod).1

/-- **Hurwitz transitivity.** A factorisation of a word without repetition into as many
reflections as it has letters is reached by Hurwitz moves from the word. -/
theorem hurwitzReach_map_simple (hl : l.Nodup) {L : List W}
    (hL : ∀ t ∈ L, cs.IsReflection t) (h : L.prod = cs.wordProd l) (hlen : L.length = l.length) :
    HurwitzReach L (l.map cs.simple) :=
  (length_le_and_hurwitzReach_map_simple cs hl hL h).2 hlen.symm

/-- The factors of such a factorisation lie in the subgroup generated by the letters. -/
theorem mem_closure_of_prod_eq_wordProd (hl : l.Nodup) {L : List W}
    (hL : ∀ t ∈ L, cs.IsReflection t) (h : L.prod = cs.wordProd l) (hlen : L.length = l.length)
    {t : W} (ht : t ∈ L) : t ∈ Subgroup.closure (cs.simple '' {i | i ∈ l}) := by
  have h1 : Subgroup.closure {x | x ∈ L} = Subgroup.closure (cs.simple '' {i | i ∈ l}) := by
    rw [HurwitzReach.closure_eq (hurwitzReach_map_simple cs hl hL h hlen)]
    exact congrArg _ (Set.ext fun x => by simp)
  exact h1 ▸ Subgroup.subset_closure (k := {x | x ∈ L}) ht

end GarsideBaxter
