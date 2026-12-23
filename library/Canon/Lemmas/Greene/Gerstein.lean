/-
Gerstein's theorem: a linear lattice determines its string of norms up to reversal.
-/
import Canon.Lemmas.Greene.LinearLatticeIrreducible
import Canon.Lemmas.Greene.StringLattice
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Gerstein's theorem

Isometric linear lattices come from strings equal up to reversal (Greene, Proposition 3.6 after
Gerstein).  The proof differs from the published one: the prefix vectors `U a` turn the
irreducible vectors into the differences `U b - U a`, an isometry therefore permutes the `U a` up
to translation and sign, and the norm of `U b - U a` is two plus the distance of the partial sums
of the excesses, which determines those partial sums up to reflection.

## Main results

* `Greene.LinearLatticeData.eq_or_eq_reverse_of_isometry`: the theorem.
* `Greene.LinearLatticeData.num_eq_and_den_of_isometry`: the same for numerators and denominators.
-/

namespace Greene

open Finset

namespace LinearLatticeData

variable {l m : List ℤ}

/-- The sum of the excesses of the first `a` vertices. -/
def excessSum (l : List ℤ) (a : Fin (l.length + 1)) : ℤ :=
  ∑ i ∈ Ico 1 ((a : ℕ) + 1), ((ofString l).excess i : ℤ)

/-- The sum of the first `a` vertices. -/
def prefixVec (l : List ℤ) (a : Fin (l.length + 1)) : (ofString l).lattice :=
  ⟨indicator 1 ((a : ℕ) + 1), fun p hp => by
    have := a.isLt
    simp only [ofString] at hp
    simp only [indicator]
    rw [if_neg]
    omega⟩

/-- The jumps of a vector at the cut points. -/
def jump (x : (ofString l).lattice) (a : Fin (l.length + 1)) : ℤ :=
  (x : ℕ → ℤ) a - (x : ℕ → ℤ) ((a : ℕ) + 1)

/-- The jumps of a difference of two prefix vectors. -/
theorem jump_prefixVec_sub (a b c : Fin (l.length + 1)) :
    jump (prefixVec l b - prefixVec l a) c = (if c = b then 1 else 0) - if c = a then 1 else 0 := by
  simp only [jump, Submodule.coe_sub, Pi.sub_apply, prefixVec, indicator, Fin.ext_iff]
  split_ifs <;> omega

/-- Jumps are additive. -/
theorem jump_sub (x y : (ofString l).lattice) (a : Fin (l.length + 1)) :
    jump (x - y) a = jump x a - jump y a := by
  simp only [jump, Submodule.coe_sub, Pi.sub_apply]
  ring

/-- The prefix vectors are distinct. -/
theorem prefixVec_injective (l : List ℤ) : Function.Injective (prefixVec l) := fun a b h => by
  by_contra hne
  have := jump_prefixVec_sub a b b
  rw [h, sub_self, if_pos rfl, if_neg (Ne.symm hne)] at this
  simp [jump] at this

/-- The first prefix vector is zero. -/
theorem prefixVec_zero (l : List ℤ) : prefixVec l 0 = 0 := by
  refine Subtype.ext (funext fun p => ?_)
  simp [prefixVec, indicator]
  omega

/-- The class of an interval is a difference of prefix vectors. -/
theorem vec_eq_prefixVec_sub {i j : ℕ} (h : (ofString l).IsInterval i j) :
    h.vec = prefixVec l ⟨j - 1, by have := h.2.1; simp only [ofString] at this; omega⟩ -
      prefixVec l ⟨i - 1, by have := h.2.1; have := h.1; simp only [ofString] at *; omega⟩ := by
  have := h.pos
  have := h.1
  refine Subtype.ext (funext fun p => ?_)
  simp only [IsInterval.vec, prefixVec, Submodule.coe_sub, Pi.sub_apply, indicator]
  split_ifs <;> omega

/-- A difference of two prefix vectors is the class of an interval. -/
theorem prefixVec_sub_eq_vec {a b : Fin (l.length + 1)} (hab : a < b) :
    prefixVec l b - prefixVec l a = (isInterval_ofString l (Nat.succ_pos a)
      (Nat.succ_lt_succ hab) (by have := b.isLt; omega : (b : ℕ) + 1 ≤ l.length + 1)).vec := by
  rw [vec_eq_prefixVec_sub]
  rfl

/-- A difference of two distinct prefix vectors is irreducible. -/
theorem not_isReducible_prefixVec_sub {a b : Fin (l.length + 1)} (hab : a ≠ b) :
    ¬ IsReducible (ofString l).form (prefixVec l b - prefixVec l a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [prefixVec_sub_eq_vec h]
    exact IsInterval.not_isReducible _
  · rw [← neg_sub, isReducible_neg_iff, prefixVec_sub_eq_vec h]
    exact IsInterval.not_isReducible _

/-- The norm of a difference of distinct prefix vectors. -/
theorem form_prefixVec_sub {a b : Fin (l.length + 1)} (hab : a ≠ b) :
    (ofString l).form (prefixVec l b - prefixVec l a) (prefixVec l b - prefixVec l a) =
      |excessSum l b - excessSum l a| + 2 := by
  wlog h : a < b generalizing a b with key
  · rw [← neg_sub (prefixVec l a), LinearMap.map_neg₂, map_neg, neg_neg, abs_sub_comm]
    exact key hab.symm (hab.symm.lt_of_le (not_lt.1 h))
  rw [prefixVec_sub_eq_vec h, IsInterval.form_self]
  have hsum : excessSum l b - excessSum l a =
      ∑ i ∈ Ico ((a : ℕ) + 1) ((b : ℕ) + 1), ((ofString l).excess i : ℤ) := by
    have hab' : (a : ℕ) ≤ b := h.le
    rw [excessSum, excessSum, sub_eq_iff_eq_add',
      sum_Ico_consecutive _ (by omega) (by omega)]
  rw [hsum, abs_of_nonneg (sum_nonneg fun i _ => Int.natCast_nonneg _)]

/-- The partial sums of the excesses increase. -/
theorem monotone_excessSum (l : List ℤ) : Monotone (excessSum l) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.add_le_add_right h 1))
    fun _ _ _ => Int.natCast_nonneg _

/-- Two edges of the complete graph on cut points whose classes differ by a third edge have a
common tail or a common head. -/
theorem eq_or_eq_of_sub_eq {a b c d g h : Fin (m.length + 1)} (hab : a ≠ b) (hcd : c ≠ d)
    (he : (prefixVec m b - prefixVec m a) - (prefixVec m d - prefixVec m c) =
      prefixVec m h - prefixVec m g) : a = c ∨ b = d := by
  by_contra hne
  push Not at hne
  have e : ∀ p, ((if p = b then (1 : ℤ) else 0) - if p = a then 1 else 0) -
      ((if p = d then 1 else 0) - if p = c then 1 else 0) =
      (if p = h then 1 else 0) - if p = g then 1 else 0 := fun p => by
    rw [← jump_prefixVec_sub, ← jump_prefixVec_sub, ← jump_prefixVec_sub, ← jump_sub, he]
  have eb := e b
  have ec := e c
  simp only [if_true, if_neg hab.symm, if_neg hne.2, if_neg hne.1.symm, if_neg hcd] at eb ec
  split_ifs at eb ec <;> omega

/-- If any two edges share a tail or a head, all share a tail or all share a head. -/
theorem forall_fst_eq_or_forall_snd_eq {ι α : Type*} {T H : ι → α}
    (hsh : ∀ a b, T a = T b ∨ H a = H b) :
    (∀ a b, T a = T b) ∨ (∀ a b, H a = H b) := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ := hne
  have hH : H a = H b := (hsh a b).resolve_left hab
  have hT : T c = T d := (hsh c d).resolve_right hcd
  have key : ∀ e, H e = H a := fun e => by
    rcases hsh e a with h1 | h1
    · rcases hsh e b with h2 | h2
      · exact absurd (h1.symm.trans h2) hab
      · exact h2.trans hH.symm
    · exact h1
  exact hcd ((key c).trans (key d).symm)

/-- An isometry of string lattices permutes the prefix vectors up to translation and a common
sign. -/
theorem exists_perm_of_isometry (hlen : l.length = m.length)
    (f : (ofString l).lattice ≃ₗ[ℤ] (ofString m).lattice)
    (hf : ∀ x y, (ofString m).form (f x) (f y) = (ofString l).form x y) :
    ∃ (π : Fin (l.length + 1) → Fin (m.length + 1)) (s : ℤ), (s = 1 ∨ s = -1) ∧
      Function.Bijective π ∧
      ∀ a b, f (prefixVec l b - prefixVec l a) =
        s • (prefixVec m (π b) - prefixVec m (π a)) := by
  have hedge : ∀ a b : Fin (l.length + 1), a ≠ b → ∃ c d : Fin (m.length + 1), c ≠ d ∧
      f (prefixVec l b - prefixVec l a) = prefixVec m d - prefixVec m c := fun a b hab => by
    have hirr : ¬ IsReducible (ofString m).form (f (prefixVec l b - prefixVec l a)) := by
      rw [isReducible_map_iff f hf]
      exact not_isReducible_prefixVec_sub hab
    rcases not_isReducible_iff_interval.1 hirr with h | ⟨i, j, h, he⟩
    · exact absurd (sub_eq_zero.1 (f.map_eq_zero_iff.1 h)).symm
        fun e => hab (prefixVec_injective l e)
    · have := h.pos
      have := h.1
      rcases he with he | he <;> rw [vec_eq_prefixVec_sub h] at he
      · exact ⟨_, _, fun e => by simp [Fin.ext_iff] at e; omega, he⟩
      · rw [neg_sub] at he
        exact ⟨_, _, fun e => by simp [Fin.ext_iff] at e; omega, he⟩
  choose T H hTH hfT using fun a : {a : Fin (l.length + 1) // a ≠ 0} => hedge 0 a (Ne.symm a.2)
  simp only [prefixVec_zero, sub_zero] at hfT
  have hsh : ∀ a b, T a = T b ∨ H a = H b := fun a b => by
    by_cases hab : (a : Fin (l.length + 1)) = b
    · exact Or.inl (by rw [Subtype.ext hab])
    · obtain ⟨c, d, -, he⟩ := hedge b a (Ne.symm hab)
      exact eq_or_eq_of_sub_eq (g := c) (h := d) (hTH a) (hTH b) (by rw [← hfT a, ← hfT b, ← map_sub, he])
  -- a common end `o` and the other ends
  obtain ⟨o, s, E, hs, hEo, hE⟩ : ∃ (o : Fin (m.length + 1)) (s : ℤ)
      (E : {a : Fin (l.length + 1) // a ≠ 0} → Fin (m.length + 1)), (s = 1 ∨ s = -1) ∧
      (∀ a, E a ≠ o) ∧
        ∀ a : {a : Fin (l.length + 1) // a ≠ 0},
          f (prefixVec l a) = s • (prefixVec m (E a) - prefixVec m o) := by
    rcases forall_fst_eq_or_forall_snd_eq hsh with h | h
    · by_cases hne : Nonempty {a : Fin (l.length + 1) // a ≠ 0}
      · obtain ⟨a₀⟩ := hne
        exact ⟨T a₀, 1, H, Or.inl rfl, fun a => by rw [h a₀ a]; exact (hTH a).symm,
          fun a => by rw [hfT, h a₀ a, one_smul]⟩
      · exact ⟨0, 1, H, Or.inl rfl, fun a => absurd ⟨a⟩ hne, fun a => absurd ⟨a⟩ hne⟩
    · by_cases hne : Nonempty {a : Fin (l.length + 1) // a ≠ 0}
      · obtain ⟨a₀⟩ := hne
        exact ⟨H a₀, -1, T, Or.inr rfl, fun a => by rw [h a₀ a]; exact hTH a,
          fun a => by rw [hfT, h a₀ a, neg_one_zsmul, neg_sub]⟩
      · exact ⟨0, 1, H, Or.inl rfl, fun a => absurd ⟨a⟩ hne, fun a => absurd ⟨a⟩ hne⟩
  let π : Fin (l.length + 1) → Fin (m.length + 1) := fun a =>
    if h : a = 0 then o else E ⟨a, h⟩
  have hπ : ∀ a, f (prefixVec l a) = s • (prefixVec m (π a) - prefixVec m o) := fun a => by
    by_cases h : a = 0
    · simp [π, h, prefixVec_zero]
    · simp only [π, dif_neg h]
      exact hE ⟨a, h⟩
  have hinj : Function.Injective π := fun a b hab => by
    apply prefixVec_injective l
    apply f.injective
    rw [hπ a, hπ b, hab]
  refine ⟨π, s, hs, (Fintype.bijective_iff_injective_and_card π).2 ⟨hinj, by simp [hlen]⟩,
    fun a b => ?_⟩
  rw [map_sub, hπ, hπ, ← smul_sub]
  congr 1
  abel

/-- The first partial sum is zero. -/
theorem excessSum_zero (l : List ℤ) : excessSum l 0 = 0 := by simp [excessSum]

/-- A string with entries at least two is determined by the partial sums of its excesses. -/
theorem eq_of_excessSum_eq (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (hm : ∀ a ∈ m, (2 : ℤ) ≤ a)
    (hlen : l.length = m.length)
    (h : ∀ a : Fin (l.length + 1), excessSum l a = excessSum m (a.cast (by rw [hlen]))) :
    l = m := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have e1 := h ⟨i + 1, by omega⟩
  have e0 := h ⟨i, by omega⟩
  simp only [excessSum, Fin.val_cast] at e0 e1
  rw [sum_Ico_succ_top (show 1 ≤ i + 1 by omega),
    sum_Ico_succ_top (show 1 ≤ i + 1 by omega), e0, excess_ofString hl h1,
    excess_ofString hm h2] at e1
  omega

/-- Reversing a string reflects the partial sums. -/
theorem excessSum_reverse (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) :
    ∀ a : Fin (l.reverse.length + 1), excessSum l.reverse a =
      excessSum l (Fin.last _) - excessSum l ((a.cast (by rw [List.length_reverse])).rev) := by
  intro a
  obtain ⟨a, ha⟩ := a
  induction a with
  | zero => simp [excessSum]
  | succ a ih =>
    have hl' : ∀ x ∈ l.reverse, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_reverse.1 hx)
    have hal : a < l.length := by simp at ha; omega
    have ih' := ih (by omega)
    simp only [excessSum, Fin.val_cast, Fin.val_rev, Fin.val_last] at ih' ⊢
    have htop := sum_Ico_succ_top (show 1 ≤ (l.length - 1 - a) + 1 by omega)
      fun i => ((ofString l).excess i : ℤ)
    rw [excess_ofString hl (show l.length - 1 - a < l.length by omega)] at htop
    rw [sum_Ico_succ_top (show 1 ≤ a + 1 by omega), ih', excess_ofString hl' (by simpa using hal),
      show l.length + 1 - (a + 1) + 1 = (l.length - 1 - a) + 1 + 1 by omega, htop,
      List.getElem_reverse,
      show l.length + 1 - (a + 1 + 1) + 1 = l.length - 1 - a + 1 by omega]
    ring

/-- **Gerstein's theorem.** Strings with entries at least two and isometric lattices are equal up
to reversal. -/
theorem eq_or_eq_reverse_of_isometry (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (hm : ∀ a ∈ m, (2 : ℤ) ≤ a)
    (f : (ofString l).lattice ≃ₗ[ℤ] (ofString m).lattice)
    (hf : ∀ x y, (ofString m).form (f x) (f y) = (ofString l).form x y) :
    m = l ∨ m = l.reverse := by
  have hlen : l.length = m.length := by
    simpa using Fintype.card_congr (((vertexBasis l).map f).indexEquiv (vertexBasis m))
  obtain ⟨π, s, hs, hπ, he⟩ := exists_perm_of_isometry hlen f hf
  have hdist : ∀ a b, a ≤ b →
      |excessSum m (π b) - excessSum m (π a)| = excessSum l b - excessSum l a := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have h1 := hf (prefixVec l b - prefixVec l a) (prefixVec l b - prefixVec l a)
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [he, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hss, one_mul,
      form_prefixVec_sub hlt.ne, form_prefixVec_sub fun e => hlt.ne (hπ.1 e),
      abs_of_nonneg (sub_nonneg.2 (monotone_excessSum l hlt.le))] at h1
    linarith
  have hbd : ∀ c, 0 ≤ excessSum m c ∧ excessSum m c ≤ excessSum m (Fin.last _) := fun c =>
    ⟨excessSum_zero m ▸ monotone_excessSum m (Fin.zero_le c),
      monotone_excessSum m (Fin.le_last c)⟩
  -- the two total excesses agree, and the images of the two ends are the two ends
  obtain ⟨a₀, ha₀⟩ := hπ.2 0
  obtain ⟨a₁, ha₁⟩ := hπ.2 (Fin.last _)
  have hle : ∀ a b, |excessSum m (π b) - excessSum m (π a)| ≤ excessSum l (Fin.last _) := by
    intro a b
    wlog hab : a ≤ b generalizing a b with key
    · rw [abs_sub_comm]
      exact key b a (le_of_not_ge hab)
    rw [hdist a b hab]
    have := monotone_excessSum l (Fin.le_last b)
    have := excessSum_zero l ▸ monotone_excessSum l (Fin.zero_le a)
    omega
  have htot : excessSum m (Fin.last _) = excessSum l (Fin.last _) := by
    refine le_antisymm ?_ ?_
    · have := hle a₀ a₁
      rwa [ha₀, ha₁, excessSum_zero, sub_zero,
        abs_of_nonneg (hbd (Fin.last _)).1] at this
    · have := hdist 0 (Fin.last _) (Fin.zero_le _)
      rw [excessSum_zero, sub_zero] at this
      rw [← this, abs_le]
      have := hbd (π 0)
      have := hbd (π (Fin.last _))
      omega
  have h0 := hdist 0 (Fin.last _) (Fin.zero_le _)
  rw [excessSum_zero, sub_zero] at h0
  let πe : Equiv.Perm (Fin (l.length + 1)) :=
    (Equiv.ofBijective π hπ).trans (finCongr (by rw [hlen]))
  have hπe : ∀ a, (πe a).cast (show l.length + 1 = m.length + 1 by rw [hlen]) = π a :=
    fun a => Fin.ext rfl
  let F : Fin (l.length + 1) → ℤ := fun a => excessSum m (a.cast (by rw [hlen]))
  have hF : Monotone F := fun a b h => monotone_excessSum m h
  have hend : excessSum m (π 0) = 0 ∨
      excessSum m (π 0) = excessSum m (Fin.last _) := by
    have := hbd (π 0)
    have := hbd (π (Fin.last _))
    rcases abs_choice (excessSum m (π (Fin.last _)) - excessSum m (π 0)) with e | e <;> omega
  rcases hend with h | h
  · left
    have hEF : F ∘ πe = excessSum l := funext fun a => by
      have := hdist 0 a (Fin.zero_le a)
      rw [h, excessSum_zero, sub_zero, sub_zero, abs_of_nonneg (hbd _).1] at this
      simp only [Function.comp_apply, F, hπe, this]
    have := Tuple.unique_monotone (f := F) (σ := πe) (τ := Equiv.refl _)
      (hEF ▸ monotone_excessSum l) hF
    rw [hEF] at this
    exact (eq_of_excessSum_eq hl hm hlen fun a => congrFun this a).symm
  · right
    let G : Fin (l.length + 1) → ℤ := fun a => excessSum m (Fin.last _) - F a.rev
    have hG : Monotone G := fun a b hab => sub_le_sub_left (hF (Fin.rev_le_rev.2 hab)) _
    let σe : Equiv.Perm (Fin (l.length + 1)) := πe.trans Fin.revPerm
    have hEG : G ∘ σe = excessSum l := funext fun a => by
      have := hdist 0 a (Fin.zero_le a)
      rw [h, excessSum_zero, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hbd _).2)]
        at this
      simp only [Function.comp_apply, G, F, σe, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev,
        hπe, this]
    have := Tuple.unique_monotone (f := G) (σ := σe) (τ := Equiv.refl _)
      (hEG ▸ monotone_excessSum l) hG
    rw [hEG] at this
    have hrev : l = m.reverse := by
      refine eq_of_excessSum_eq hl (fun x hx => hm x (List.mem_reverse.1 hx)) (by simp [hlen])
        fun a => ?_
      rw [congrFun this a, excessSum_reverse hm]
      simp only [G, F, Function.comp_apply, Equiv.refl_apply]
      congr 2
      ext
      simp [hlen]
    rw [hrev, List.reverse_reverse]

/-- Gerstein's theorem for continued fractions: isometric linear lattices have the same numerator
`p`, and denominators equal or inverse modulo `p`. -/
theorem num_eq_and_den_of_isometry (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (hm : ∀ a ∈ m, (2 : ℤ) ≤ a)
    (f : (ofString l).lattice ≃ₗ[ℤ] (ofString m).lattice)
    (hf : ∀ x y, (ofString m).form (f x) (f y) = (ofString l).form x y) :
    num m = num l ∧ (den m = den l ∨ num l ∣ den l * den m - 1) := by
  rcases eq_or_eq_reverse_of_isometry hl hm f hf with rfl | rfl
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨num_reverse l, Or.inr (num_dvd_den_mul_den_reverse l)⟩

end LinearLatticeData

end Greene
