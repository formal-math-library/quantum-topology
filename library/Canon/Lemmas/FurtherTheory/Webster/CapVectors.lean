import Canon.Lemmas.KhovanovStudies.WebsterCapPassing.Nonvanishing

/-!
# Vectors that satisfy the relations of a cap with one strand besides it

For `𝔰𝔩₂` and the red labels `2`, `1`, `1` let a module over the diagrams with two black strands
have a vector for each of the two places of a cap at the last two red strands. If they satisfy the
relations of the bimodule of a coevaluation, then together with two images between the ends of the
cap they span a submodule.

## Main definitions

* `FurtherTheory.WebsterCapBasis.IsCapPair`: the relations.

## Main results

* `FurtherTheory.WebsterCapBasis.IsCapPair.gen_mem`: the generating diagrams map the four vectors
  to what they span.
-/

universe v

namespace FurtherTheory.WebsterCapBasis

open KLR KhovanovStudies.WebsterCapPassing
open KLRAlgebra (lo hi)
open StendhalAlgebra (idem dot cross up down)

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)

/-- When the second or the third red strand stands one place further there is a step. -/
theorem step_of_places {s t : StendhalTriple ends below} {p q p' q' : ℕ} (hs : HasPlaces s p q)
    (ht : HasPlaces t p' q') : (p' = p + 1 → q' = q → s.Step (1 : Fin 3) t) ∧
      (p' = p → q' = q + 1 → s.Step (2 : Fin 3) t) := by
  have hseq : t.seq = s.seq := Subtype.ext (funext fun a => Subsingleton.elim _ _)
  refine ⟨fun h1 h2 => ⟨hseq, by omega, fun m hm => Fin.ext ?_⟩,
    fun h1 h2 => ⟨hseq, by omega, fun m hm => Fin.ext ?_⟩⟩ <;>
  · fin_cases m <;> simp at hm ⊢ <;> omega

/-- The black strands are neighbours when no red strand has exactly one of them on its left. -/
theorem adjacent_of_places {s : StendhalTriple ends below} {p q : ℕ} (hs : HasPlaces s p q)
    (hp : p ≠ 1) (hq : q ≠ 1) (a : Fin (Multiset.card below - 1)) : s.Adjacent a := fun m => by
  rw [(lo_hi_val card_below a).2]
  fin_cases m
  exacts [fun h => Nat.zero_ne_one (hs.1.symm.trans h), fun h => hp (hs.2.1.symm.trans h),
    fun h => hq (hs.2.2.symm.trans h)]

/-- Two vectors `e 0`, `e 1` of a module over the diagrams, for the places of a cap with the other
strand on its right and on its left, and the action `δ` of a dot above the cap: a dot on the other
strand is `δ` and one on the strand of the cap is zero, that strand does not leave the cap, and
the other strand, passing from the left of the cap to its right, changes the sign. -/
structure IsCapPair {A K : Type*} [Ring A] [Algebra k A] [AddCommGroup K] [Module A K]
    (ρ : StendhalAlgebra Q ends below →ₐ[k] A) (δ : A) (e : Fin 2 → K) : Prop where
  smul_comm : ∀ z (x : K), ρ z • δ • x = δ • ρ z • x
  violated : ∀ {s : StendhalTriple ends below}, (s.kappa 0 : ℕ) ≠ 0 → ρ (idem Q ends s) = 0
  idem_smul : ∀ {s : StendhalTriple ends below} {p : Fin 2}, HasPlaces s p (p + 1) →
    ρ (idem Q ends s) • e p = e p
  dot_smul : ∀ {s : StendhalTriple ends below} {p : Fin 2}, HasPlaces s p (p + 1) →
    ∀ b, ρ (dot Q ends b s) • e p = if (b : ℕ) = p then 0 else δ • e p
  up_smul : ∀ {s t : StendhalTriple ends below} {p : Fin 2}, HasPlaces s p (p + 1) →
    ∀ h : s.Step (1 : Fin 3) t, ρ (up Q ends h) • e p = 0
  down_smul : ∀ {s t : StendhalTriple ends below} {p : Fin 2}, HasPlaces t p (p + 1) →
    ∀ h : s.Step (2 : Fin 3) t, ρ (down Q ends h) • e p = 0
  pass_smul : ∀ {r s t : StendhalTriple ends below}, HasPlaces r 0 1 → HasPlaces t 1 2 →
    ∀ (h₂ : r.Step (2 : Fin 3) s) (h₁ : s.Step (1 : Fin 3) t) (a) (h : s.Adjacent a),
      ρ (down Q ends h₂) • ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 = -e 0

namespace IsCapPair

variable {Q} {A K : Type*} [Ring A] [Algebra k A] [AddCommGroup K] [Module A K]
  {ρ : StendhalAlgebra Q ends below →ₐ[k] A} {δ : A} {e : Fin 2 → K} (H : IsCapPair Q ρ δ e)
  {r s t : StendhalTriple ends below} (ht : HasPlaces t 1 2) (h₁ : s.Step (1 : Fin 3) t)
  {a : Fin (Multiset.card below - 1)} (h : s.Adjacent a)

include H ht

/-- The dots on the first vector between the ends. -/
theorem dot_down (b : Fin (Multiset.card below)) :
    ρ (dot Q ends b s) • ρ (down Q ends h₁) • e 1 =
      if (b : ℕ) = 1 then 0 else δ • ρ (down Q ends h₁) • e 1 := by
  rw [smul_smul, ← map_mul, ← StendhalAlgebra.down_mul_dot, map_mul, mul_smul,
    H.dot_smul (p := 1) ht]
  exact (apply_ite _ _ _ _).trans (if_congr Iff.rfl (smul_zero _) (H.smul_comm _ _))

/-- The dots on the second vector between the ends. -/
theorem dot_cross (b : Fin (Multiset.card below)) :
    ρ (dot Q ends b s) • ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 =
      if (b : ℕ) = 0 then ρ (down Q ends h₁) • e 1 else
        δ • ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 - ρ (down Q ends h₁) • e 1 := by
  have hseq : s.seq (lo a) = s.seq (hi a) := Subsingleton.elim _ _
  have hval := lo_hi_val card_below a
  have hid : ρ (idem Q ends s) • ρ (down Q ends h₁) • e 1 = ρ (down Q ends h₁) • e 1 := by
    rw [smul_smul, ← map_mul, StendhalAlgebra.idem_mul_down]
  have hlo := H.dot_down ht h₁ (lo a)
  have hhi := H.dot_down ht h₁ (hi a)
  rw [if_neg (by omega)] at hlo
  rw [if_pos hval.2] at hhi
  split_ifs with hb
  · obtain rfl : b = lo a := Fin.ext (hb.trans hval.1.symm)
    rw [smul_smul, ← map_mul, ← StendhalAlgebra.cross_mul_dot_hi_of_eq Q ends h hseq, map_add,
      add_smul, map_mul, mul_smul, hhi, smul_zero, zero_add, hid]
  · obtain rfl : b = hi a := Fin.ext (by have := b.isLt; have := card_below; omega)
    rw [smul_smul, ← map_mul, eq_sub_of_add_eq
      (StendhalAlgebra.cross_mul_dot_lo_of_eq Q ends h hseq).symm, map_sub, sub_smul, map_mul,
      mul_smul, hlo, hid, H.smul_comm]

/-- The crossing with the left end on the two vectors between the ends. -/
theorem up_down : ρ (up Q ends h₁) • ρ (down Q ends h₁) • e 1 = δ • e 1 ∧
    ρ (up Q ends h₁) • ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 = e 1 := by
  have hs : (h₁.strand : ℕ) = 0 := by
    have := h₁.2.1
    show (s.kappa 1 : ℕ) = 0
    omega
  constructor
  · rw [smul_smul, ← map_mul, StendhalAlgebra.up_mul_down,
      show ends 1 (s.seq h₁.strand) = 1 from rfl, pow_one, StendhalAlgebra.dot_mul_idem,
      H.dot_smul (p := 1) ht, hs]
    exact if_neg Nat.zero_ne_one
  · obtain ⟨t', ht'⟩ := exists_hasPlaces (ν := below) (p := 2) (q := 2) le_rfl card_below.ge
    have h₂ := (step_of_places ht ht').1 rfl rfl
    have key := StendhalAlgebra.up_mul_cross_mul_down_of_eq Q ends a h₁ h₂ h
      (adjacent_of_places ht' (by decide) (by decide) a)
      (Fin.ext (hs.trans (lo_hi_val card_below a).1.symm)) (Subsingleton.elim _ _)
    rw [StendhalAlgebra.up_cast Q ends (swap_eq s a) (swap_eq t a),
      show ends 1 (t.seq (lo a)) = 1 from rfl, Finset.sum_range_one, pow_zero, mul_one, pow_zero,
      mul_one] at key
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul, key, map_add, add_smul, map_mul, mul_smul,
      H.up_smul (p := 1) ht, smul_zero, zero_add, H.idem_smul (p := 1) ht]

/-- The crossing with the right end on the first vector between the ends. -/
theorem down_down (hr : HasPlaces r 0 1) (h₂ : r.Step (2 : Fin 3) s) :
    ρ (down Q ends h₂) • ρ (down Q ends h₁) • e 1 = 0 := by
  obtain ⟨t', ht'⟩ := exists_hasPlaces (ν := below) (p := 1) (q := 1) le_rfl
    (by rw [card_below]; omega)
  rw [smul_smul, ← map_mul, StendhalAlgebra.down_mul_down_comm Q ends h₂ h₁
    ((step_of_places hr ht').1 rfl rfl) ((step_of_places ht' ht).2 rfl rfl) (by decide),
    map_mul, mul_smul, H.down_smul (p := 1) ht, smul_zero]

/-- A group closed under the dot above the cap that contains the two vectors and those between the
ends contains their images under the generating diagrams. -/
theorem gen_mem (hr : HasPlaces r 0 1) (hs : HasPlaces s 0 2) (h₂ : r.Step (2 : Fin 3) s)
    {S : AddSubgroup K} (hS : ∀ x ∈ S, δ • x ∈ S) (m₁ : e 1 ∈ S) (m₀ : e 0 ∈ S)
    (m₃ : ρ (down Q ends h₁) • e 1 ∈ S)
    (m₂ : ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 ∈ S)
    (g : StendhalAlgebra.Gen ends below) {x : K}
    (hx : x = e 1 ∨ x = e 0 ∨ x = ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 ∨
      x = ρ (down Q ends h₁) • e 1) :
    ρ (StendhalAlgebra.mk Q ends (FreeAlgebra.ι k g)) • x ∈ S := by
  -- each vector stands at one arrangement
  obtain ⟨u, hux, hu⟩ : ∃ u, ρ (idem Q ends u) • x = x ∧ (u = t ∧ x = e 1 ∨ u = r ∧ x = e 0 ∨
      u = s ∧ (x = ρ (cross Q ends a s h) • ρ (down Q ends h₁) • e 1 ∨
        x = ρ (down Q ends h₁) • e 1)) := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨t, H.idem_smul (p := 1) ht, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨r, H.idem_smul (p := 0) hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨s, ?_, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
      have := StendhalAlgebra.idem_mul_cross Q ends a s h
      rw [swap_eq] at this
      rw [smul_smul, ← map_mul, this]
    · refine ⟨s, ?_, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
      rw [smul_smul, ← map_mul, StendhalAlgebra.idem_mul_down]
  have hne : ∀ {z : StendhalAlgebra Q ends below} {v}, z * idem Q ends v = z → v ≠ u →
      ρ z • x ∈ S := fun {z v} hz hv => by
    rw [← hz, ← hux, smul_smul, ← map_mul, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q ends hv, mul_zero, map_zero, zero_smul]
    exact S.zero_mem
  rcases g with v | ⟨b, v⟩ | ⟨⟨b, v⟩, hb⟩ | ⟨⟨m, v, v'⟩, hm⟩ | ⟨⟨m, v', v⟩, hm⟩
  · show ρ (idem Q ends v) • x ∈ S
    by_cases hv : v = u
    · rw [hv, hux]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · exact hne (StendhalAlgebra.idem_mul_idem Q ends v) hv
  · show ρ (dot Q ends b v) • x ∈ S
    by_cases hv : v = u
    · subst hv
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · rw [H.dot_smul (p := 1) ht]
        split_ifs
        exacts [S.zero_mem, hS _ m₁]
      · rw [H.dot_smul (p := 0) hr]
        split_ifs
        exacts [S.zero_mem, hS _ m₀]
      · rw [H.dot_cross ht]
        split_ifs
        exacts [m₃, S.sub_mem (hS _ m₂) m₃]
      · rw [H.dot_down ht]
        split_ifs
        exacts [S.zero_mem, hS _ m₃]
    · exact hne (StendhalAlgebra.dot_mul_idem Q ends b v) hv
  · show ρ (cross Q ends b v hb) • x ∈ S
    by_cases hv : v = u
    · subst hv
      have h1 := (lo_hi_val card_below b).2
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩
      · exact absurd (ht.2.1.trans h1.symm) (hb 1)
      · exact absurd (hr.2.2.trans h1.symm) (hb 2)
      · obtain rfl : b = a := Fin.ext (by
          have := b.isLt
          have := a.isLt
          have := card_below
          omega)
        rcases hu with rfl | rfl
        · have := StendhalAlgebra.cross_mul_cross_of_eq Q ends h (Subsingleton.elim _ _)
          rw [StendhalAlgebra.cross_cast Q ends (swap_eq v b)] at this
          rw [smul_smul, ← map_mul, this, map_zero, zero_smul]
          exact S.zero_mem
        · exact m₂
    · exact hne (StendhalAlgebra.cross_mul_idem Q ends b v hb) hv
  · replace hm : v.Step m v' := hm
    show ρ (up Q ends hm) • x ∈ S
    by_cases hv : v = u
    · subst hv
      have hlt : (v'.kappa 2 : ℕ) ≤ 2 :=
        (Nat.le_of_lt_succ (v'.kappa 2).isLt).trans_eq card_below
      rcases step_places hm with ⟨rfl, i⟩ | ⟨rfl, i⟩ | ⟨rfl, i⟩
      · rw [← StendhalAlgebra.idem_mul_up, map_mul, H.violated (by omega), zero_mul, zero_smul]
        exact S.zero_mem
      · rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩
        · rw [H.up_smul (p := 1) ht]
          exact S.zero_mem
        · rw [H.up_smul (p := 0) hr]
          exact S.zero_mem
        · obtain rfl : v' = t := HasPlaces.unique (p := 1) (q := 2) (by omega) ht
          rcases hu with rfl | rfl
          · rw [(H.up_down ht h₁ h).2]
            exact m₁
          · rw [(H.up_down ht h₁ h).1]
            exact hS _ m₁
      · rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩
        · omega
        · obtain rfl : v' = s := HasPlaces.unique (p := 0) (q := 2) (by omega) hs
          rw [← neg_eq_iff_eq_neg.2 (H.pass_smul hr ht hm h₁ a h), smul_neg, smul_smul,
            ← map_mul, StendhalAlgebra.up_mul_down, show ends 2 (v.seq hm.strand) = 1 from rfl,
            pow_one, StendhalAlgebra.dot_mul_idem, H.dot_cross ht]
          split_ifs
          exacts [S.neg_mem m₃, S.neg_mem (S.sub_mem (hS _ m₂) m₃)]
        · omega
    · exact hne (StendhalAlgebra.up_mul_idem Q ends hm) hv
  · replace hm : v'.Step m v := hm
    show ρ (down Q ends hm) • x ∈ S
    by_cases hv : v = u
    · subst hv
      rcases step_places hm with ⟨rfl, i⟩ | ⟨rfl, i⟩ | ⟨rfl, i⟩ <;>
        rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu⟩
      · omega
      · omega
      · omega
      · obtain rfl : v' = s := HasPlaces.unique (p := 0) (q := 2) (by omega) hs
        exact m₃
      · omega
      · omega
      · rw [H.down_smul (p := 1) ht]
        exact S.zero_mem
      · rw [H.down_smul (p := 0) hr]
        exact S.zero_mem
      · obtain rfl : v' = r := HasPlaces.unique (p := 0) (q := 1) (by omega) hr
        rcases hu with rfl | rfl
        · rw [H.pass_smul hr ht]
          exact S.neg_mem m₀
        · rw [H.down_down ht h₁ hr]
          exact S.zero_mem
    · exact hne (StendhalAlgebra.down_mul_idem Q ends hm) hv

end IsCapPair

end FurtherTheory.WebsterCapBasis
