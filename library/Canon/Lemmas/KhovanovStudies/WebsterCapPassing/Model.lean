import Canon.Lemmas.KLR.TensorProductFlip
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-!
# A module for a cap of weight one with one strand besides it

For `𝔰𝔩₂`, the red labels `2`, `1`, `1` and two black strands, a module of rank four over a ring
with an element `y` of square zero: one basis vector for the outer strand on each side of a cap at
the last two red strands, and two for the arrangement with both black strands between them.

## Main definitions

* `KhovanovStudies.WebsterCapPassing.rep`: the representation.
-/

universe v w

namespace KhovanovStudies.WebsterCapPassing

open KLR Matrix
open KLRAlgebra (lo hi)

/-- The labels `2`, `1`, `1`. -/
abbrev ends : Fin (1 + 2) → Fin 1 → ℕ := ![fun _ => 2, fun _ => 1, fun _ => 1]

variable {ν : Multiset (Fin 1)}

/-- The strands of the arrangement stand at `0 ≤ p ≤ q`. -/
abbrev HasPlaces (s : StendhalTriple ends ν) (p q : ℕ) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = p ∧ (s.kappa 2 : ℕ) = q

/-- The places determine the arrangement. -/
theorem HasPlaces.unique {s t : StendhalTriple ends ν} {p q : ℕ} (hs : HasPlaces s p q)
    (ht : HasPlaces t p q) : s = t := by
  refine StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  fin_cases m
  exacts [hs.1.trans ht.1.symm, hs.2.1.trans ht.2.1.symm, hs.2.2.trans ht.2.2.symm]

/-- There is an arrangement with given places. -/
theorem exists_hasPlaces {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ Multiset.card ν) :
    ∃ s : StendhalTriple ends ν, HasPlaces s p q := by
  obtain ⟨a⟩ := KLRAlgebra.Seq.nonempty ν
  exact ⟨⟨a, ⟨![0, ⟨p, by omega⟩, ⟨q, by omega⟩], Fin.monotone_iff_le_succ.2 fun m => by
    fin_cases m
    exacts [Fin.zero_le _, hpq]⟩⟩, rfl, rfl, rfl⟩

/-- A step moves one of the three red strands past one black strand. -/
theorem step_places {s t : StendhalTriple ends ν} {m : Fin (1 + 2)} (h : s.Step m t) :
    (m = 0 ∧ (h.strand : ℕ) = s.kappa 0 ∧ (t.kappa 0 : ℕ) = s.kappa 0 + 1 ∧
        (t.kappa 1 : ℕ) = s.kappa 1 ∧ (t.kappa 2 : ℕ) = s.kappa 2) ∨
      (m = 1 ∧ (h.strand : ℕ) = s.kappa 1 ∧ (t.kappa 0 : ℕ) = s.kappa 0 ∧
        (t.kappa 1 : ℕ) = s.kappa 1 + 1 ∧ (t.kappa 2 : ℕ) = s.kappa 2) ∨
      (m = 2 ∧ (h.strand : ℕ) = s.kappa 2 ∧ (t.kappa 0 : ℕ) = s.kappa 0 ∧
        (t.kappa 1 : ℕ) = s.kappa 1 ∧ (t.kappa 2 : ℕ) = s.kappa 2 + 1) := by
  have hne : ∀ m', m' ≠ m → (t.kappa m' : ℕ) = s.kappa m' := fun m' h' =>
    congrArg Fin.val (h.2.2 m' h')
  fin_cases m
  · exact Or.inl ⟨rfl, rfl, h.2.1, hne 1 (by decide), hne 2 (by decide)⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, hne 0 (by decide), h.2.1, hne 2 (by decide)⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, hne 0 (by decide), hne 1 (by decide), h.2.1⟩)

/-- Two neighbouring black strands have no red strand between them. -/
theorem adjacent_places {s : StendhalTriple ends ν} {a : Fin (Multiset.card ν - 1)}
    (hν : Multiset.card ν = 2) (h : s.Adjacent a) :
    (s.kappa 0 : ℕ) ≠ 1 ∧ (s.kappa 1 : ℕ) ≠ 1 ∧ (s.kappa 2 : ℕ) ≠ 1 := by
  have : (hi a : ℕ) = 1 := by simp [hi]; omega
  have := h 0
  have := h 1
  have := h 2
  omega

/-- With one label an exchange of labels changes nothing. -/
theorem swap_eq (s : StendhalTriple ends ν) (a : Fin (Multiset.card ν - 1)) : s.swap a = s :=
  StendhalTriple.swap_eq_self (Subsingleton.elim _ _)

/-- The crossing is that of the strands `0` and `1`. -/
theorem lo_hi_val (hν : Multiset.card ν = 2) (a : Fin (Multiset.card ν - 1)) :
    (lo a : ℕ) = 0 ∧ (hi a : ℕ) = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [lo, hi] <;> omega

variable (R : Type w) [CommRing R] (y : R)

open Classical in
/-- The values of the generating diagrams: the vectors `0`, `1` have the outer strand on the left
and on the right of the cap, the vectors `2`, `3` both strands between the last two red ones. -/
noncomputable def value : StendhalAlgebra.Gen ends ν → Matrix (Fin 4) (Fin 4) R :=
  Sum.elim (fun s =>
      if HasPlaces s 1 2 then single 0 0 1
      else if HasPlaces s 0 1 then single 1 1 1
      else if HasPlaces s 0 2 then single 2 2 1 + single 3 3 1 else 0)
    (Sum.elim (fun x =>
        if HasPlaces x.2 1 2 then (if (x.1 : ℕ) = 0 then single 0 0 y else 0)
        else if HasPlaces x.2 0 1 then (if (x.1 : ℕ) = 0 then 0 else single 1 1 y)
        else if HasPlaces x.2 0 2 then
          (if (x.1 : ℕ) = 0 then single 3 2 1 + single 3 3 y else single 2 2 y - single 3 2 1)
        else 0)
      (Sum.elim (fun x => if HasPlaces x.1.2 0 2 then single 2 3 1 else 0)
        (Sum.elim (fun x =>
            if HasPlaces x.1.2.1 0 2 ∧ HasPlaces x.1.2.2 1 2 then single 0 2 1 + single 0 3 y
            else if HasPlaces x.1.2.1 0 1 ∧ HasPlaces x.1.2.2 0 2 then
              single 3 1 1 - single 2 1 y
            else 0)
          (fun x =>
            if HasPlaces x.1.2.1 0 2 ∧ HasPlaces x.1.2.2 1 2 then single 3 0 1
            else if HasPlaces x.1.2.1 0 1 ∧ HasPlaces x.1.2.2 0 2 then -single 1 2 1
            else 0))))

/-- A crossing of the first kind is zero, or leads to the outer strand on the left of the cap or
from the outer strand on its right. -/
theorem value_up {m : Fin (1 + 2)} {s t : StendhalTriple ends ν} (h : s.Step m t) :
    value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)) = 0 ∨
      (HasPlaces s 0 2 ∧ HasPlaces t 1 2 ∧ (m : ℕ) = 1 ∧
        value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)) = single 0 2 1 + single 0 3 y) ∨
      (HasPlaces s 0 1 ∧ HasPlaces t 0 2 ∧ (m : ℕ) = 2 ∧
        value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)) = single 3 1 1 - single 2 1 y) := by
  simp only [value, Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
  by_cases h1 : HasPlaces s 0 2 ∧ HasPlaces t 1 2
  · refine Or.inr (Or.inl ⟨h1.1, h1.2, ?_, if_pos h1⟩)
    rcases step_places h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> first | rfl | omega
  · by_cases h2 : HasPlaces s 0 1 ∧ HasPlaces t 0 2
    · refine Or.inr (Or.inr ⟨h2.1, h2.2, ?_, (if_neg h1).trans (if_pos h2)⟩)
      rcases step_places h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> first | rfl | omega
    · exact Or.inl ((if_neg h1).trans (if_neg h2))

/-- A crossing of the second kind is zero, or leads from the outer strand on the left of the cap
or to the outer strand on its right. -/
theorem value_down {m : Fin (1 + 2)} {s t : StendhalTriple ends ν} (h : s.Step m t) :
    value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)) = 0 ∨
      (HasPlaces s 0 2 ∧ HasPlaces t 1 2 ∧ (m : ℕ) = 1 ∧
        value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)) = single 3 0 1) ∨
      (HasPlaces s 0 1 ∧ HasPlaces t 0 2 ∧ (m : ℕ) = 2 ∧
        value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)) = -single 1 2 1) := by
  simp only [value, Sum3.in₂, Sum.elim_inr]
  by_cases h1 : HasPlaces s 0 2 ∧ HasPlaces t 1 2
  · refine Or.inr (Or.inl ⟨h1.1, h1.2, ?_, if_pos h1⟩)
    rcases step_places h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> first | rfl | omega
  · by_cases h2 : HasPlaces s 0 1 ∧ HasPlaces t 0 2
    · refine Or.inr (Or.inr ⟨h2.1, h2.2, ?_, (if_neg h1).trans (if_pos h2)⟩)
      rcases step_places h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> first | rfl | omega
    · exact Or.inl ((if_neg h1).trans (if_neg h2))

variable {R y}

/-- Two crossings of the first kind compose to zero. -/
theorem value_up_mul_up {m m' : Fin (1 + 2)} {s t u : StendhalTriple ends ν}
    (h : s.Step m t) (h' : t.Step m' u) :
    value R y (Sum3.in₂ (Sum3.in₁ ⟨(m', t, u), h'⟩)) *
      value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)) = 0 := by
  rcases value_up R y h with v | ⟨_, _, _, v⟩ | ⟨_, _, _, v⟩ <;>
    rcases value_up R y h' with v' | ⟨_, _, _, v'⟩ | ⟨_, _, _, v'⟩ <;>
      first | omega | simp [v, v', add_mul, mul_add, mul_sub]

/-- Two crossings of the second kind compose to zero. -/
theorem value_down_mul_down {m m' : Fin (1 + 2)} {s t u : StendhalTriple ends ν}
    (h : s.Step m t) (h' : t.Step m' u) :
    value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)) *
      value R y (Sum3.in₂ (Sum3.in₂ ⟨(m', t, u), h'⟩)) = 0 := by
  rcases value_down R y h with v | ⟨_, _, _, v⟩ | ⟨_, _, _, v⟩ <;>
    rcases value_down R y h' with v' | ⟨_, _, _, v'⟩ | ⟨_, _, _, v'⟩ <;>
      first | omega | simp [v, v']

/-- A crossing of the first kind and then one of the second, at different red strands, is zero. -/
theorem value_up_mul_down {m m' : Fin (1 + 2)} {s t u : StendhalTriple ends ν}
    (h : s.Step m t) (h' : u.Step m' t) (hne : (m : ℕ) ≠ m') :
    value R y (Sum3.in₂ (Sum3.in₂ ⟨(m', u, t), h'⟩)) *
      value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)) = 0 := by
  rcases value_up R y h with v | ⟨_, _, _, v⟩ | ⟨_, _, _, v⟩ <;>
    rcases value_down R y h' with v' | ⟨_, _, _, v'⟩ | ⟨_, _, _, v'⟩ <;>
      first | omega | simp [v, v']

/-- A crossing of the second kind and then one of the first, at different red strands, is zero. -/
theorem value_down_mul_up {m m' : Fin (1 + 2)} {s t u : StendhalTriple ends ν}
    (h : t.Step m u) (h' : t.Step m' s) (hne : (m : ℕ) ≠ m') :
    value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, t, u), h⟩)) *
      value R y (Sum3.in₂ (Sum3.in₂ ⟨(m', t, s), h'⟩)) = 0 := by
  rcases value_up R y h with v | ⟨_, _, _, v⟩ | ⟨_, _, _, v⟩ <;>
    rcases value_down R y h' with v' | ⟨_, _, _, v'⟩ | ⟨_, _, _, v'⟩ <;>
      first | omega | simp [v, v']

variable {k : Type v} [CommRing k] [Algebra k R] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  (hy : y * y = 0) (hν : Multiset.card ν = 2)

open Classical in
include hν in
/-- The values satisfy the relations of composition. -/
theorem value_idemRel {p q : FreeAlgebra k (StendhalAlgebra.Gen ends ν)}
    (h : StendhalAlgebra.IdemRel p q) :
    FreeAlgebra.lift k (value R y) p = FreeAlgebra.lift k (value R y) q := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
  · simp only [StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
      Sum.elim_inl]
    split_ifs <;> simp [add_mul, mul_add]
  · simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
      Sum3.in₀, Sum.elim_inl]
    split_ifs with a b <;> first
      | exact absurd (HasPlaces.unique ‹HasPlaces s _ _› ‹HasPlaces t _ _›) hst
      | simp [add_mul, mul_add]
  · obtain ⟨A, hA⟩ := exists_hasPlaces (ν := ν) (p := 1) (q := 2) (by omega) hν.ge
    obtain ⟨B, hB⟩ := exists_hasPlaces (ν := ν) (p := 0) (q := 1) (by omega) (by omega)
    obtain ⟨D, hD⟩ := exists_hasPlaces (ν := ν) (p := 0) (q := 2) (by omega) hν.ge
    have := Fintype.ofFinite (StendhalTriple ends ν)
    rw [finsum_eq_sum_of_fintype, map_sum, map_one,
      ← Finset.sum_subset (Finset.subset_univ {A, B, D}) fun s _ hs => ?_]
    · rw [Finset.sum_insert, Finset.sum_pair]
      · simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
          Sum.elim_inl]
        rw [if_pos hA, if_neg (by omega), if_pos hB, if_neg (by omega), if_neg (by omega),
          if_pos hD]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · rintro rfl; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> rintro rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum.elim_inl]
      rw [if_neg fun h => hs.1 (h.unique hA), if_neg fun h => hs.2.1 (h.unique hB),
        if_neg fun h => hs.2.2 (h.unique hD)]
  all_goals simp only [StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
    StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply, value, swap_eq,
    Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inl, Sum.elim_inr]
  all_goals (split_ifs <;> first | omega | simp [add_mul, mul_add, sub_mul, mul_sub])

open Classical in
include hy hν in
/-- The values satisfy the relations of isotopy. -/
theorem value_isotopyRel {p q : FreeAlgebra k (StendhalAlgebra.Gen ends ν)}
    (h : StendhalAlgebra.IsotopyRel p q) :
    FreeAlgebra.lift k (value R y) p = FreeAlgebra.lift k (value R y) q := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
    ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ | ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
  · simp only [StendhalAlgebra.dotF, map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₁,
      Sum.elim_inr, Sum.elim_inl]
    split_ifs <;> simp [add_mul, mul_add, sub_mul, mul_sub, hy]
  · exfalso
    have := lo_hi_val hν a
    have : (b : ℕ) ≠ lo a := fun e => hb1 (Fin.ext e)
    have : (b : ℕ) ≠ hi a := fun e => hb2 (Fin.ext e)
    omega
  · exact absurd (Fin.ext (by omega)) hab
  · simp only [StendhalAlgebra.dotF, StendhalAlgebra.upF, map_mul, FreeAlgebra.lift_ι_apply]
    rcases value_up R y hm with v | ⟨hs, ht, -, v⟩ | ⟨hs, ht, -, v⟩ <;> rw [v]
    · rw [zero_mul, mul_zero]
    all_goals
      simp only [value, Sum3.in₁, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> first | omega | simp [add_mul, mul_add, sub_mul, mul_sub, hy]
  · simp only [StendhalAlgebra.dotF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply]
    rcases value_down R y hm with v | ⟨hs, ht, -, v⟩ | ⟨hs, ht, -, v⟩ <;> rw [v]
    · rw [zero_mul, mul_zero]
    all_goals
      simp only [value, Sum3.in₁, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> first | omega | simp [add_mul, mul_add, sub_mul, mul_sub]
  · have := adjacent_places hν hs
    have := adjacent_places hν ht
    have := step_places hm
    simp only [StendhalAlgebra.crossF, StendhalAlgebra.upF, map_mul, FreeAlgebra.lift_ι_apply]
    rcases value_up R y hm with v | ⟨_, _, -, -⟩ | ⟨_, _, -, -⟩ <;> [skip; omega; omega]
    rcases value_up R y hm' with w | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩
    · rw [v, w, mul_zero, zero_mul]
    all_goals
      rw [swap_eq] at h₁ h₂
      omega
  · have := adjacent_places hν hs
    have := adjacent_places hν ht
    have := step_places hm
    simp only [StendhalAlgebra.crossF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply]
    rcases value_down R y hm with v | ⟨_, _, -, -⟩ | ⟨_, _, -, -⟩ <;> [skip; omega; omega]
    rcases value_down R y hm' with w | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩
    · rw [v, w, mul_zero, zero_mul]
    all_goals
      rw [swap_eq] at h₁ h₂
      omega
  all_goals
    have : (m : ℕ) ≠ m' := fun e => hne (Fin.ext e)
    simp only [StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply]
  · rw [value_up_mul_up e1 e2, value_up_mul_up e3 e4]
  · rw [value_down_mul_down e1 e2, value_down_mul_down e3 e4]
  · rw [value_up_mul_down e1 e2 this, value_down_mul_up e4 e3 this]

open Classical in
include hν in
/-- The values satisfy the relations of the black strands. -/
theorem value_blackRel {p q : FreeAlgebra k (StendhalAlgebra.Gen ends ν)}
    (h : StendhalAlgebra.BlackRel Q p q) :
    FreeAlgebra.lift k (value R y) p = FreeAlgebra.lift k (value R y) q := by
  rcases h with ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, -, rfl, rfl⟩ |
    ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, hne, -⟩ |
    ⟨a, b, s, ha, hb, hab, -⟩ | ⟨a, b, s, ha, hb, hab, -⟩
  · exact absurd (Subsingleton.elim _ _) hne
  · exact absurd (Subsingleton.elim _ _) hne
  · have := adjacent_places hν ha
    have := lo_hi_val hν a
    simp only [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, map_add,
      map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr,
      Sum.elim_inl]
    split_ifs <;> first | omega | simp [mul_add, sub_mul] <;>
      abel
  · have := adjacent_places hν ha
    have := lo_hi_val hν a
    simp only [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, map_add,
      map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr,
      Sum.elim_inl]
    split_ifs <;> first | omega | simp [add_mul, mul_sub]
  · simp only [StendhalAlgebra.crossF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value, swap_eq,
      Sum3.in₀, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
    split_ifs <;> simp
  · exact absurd (Subsingleton.elim _ _) hne
  · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
  · have := congrArg Fin.val hab; simp [lo, hi] at this; omega

open Classical in
include hy hν in
/-- The values satisfy the relations of the red strands. -/
theorem value_redRel {p q : FreeAlgebra k (StendhalAlgebra.Gen ends ν)}
    (h : StendhalAlgebra.RedRel ends p q) :
    FreeAlgebra.lift k (value R y) p = FreeAlgebra.lift k (value R y) q := by
  have hle : ∀ s : StendhalTriple ends ν, (s.kappa 0 : ℕ) ≤ s.kappa 1 ∧
      (s.kappa 1 : ℕ) ≤ s.kappa 2 ∧ (s.kappa 2 : ℕ) ≤ 2 := fun s =>
    ⟨s.kappa.monotone (by decide : (0 : Fin 3) ≤ 1), s.kappa.monotone (by decide : (1 : Fin 3) ≤ 2),
      by have := (s.kappa 2).isLt; omega⟩
  rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ |
    ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
    ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
    ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, hne, -⟩ |
    ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, hstrand, -, rfl, rfl⟩
  · have := hle s
    have := hle t
    simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
      StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
      Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
    rcases step_places hm with h | h | h <;> obtain ⟨rfl, h⟩ := h <;>
      split_ifs <;> first | omega |
        simp [ends, pow_two, add_mul, mul_add, mul_sub, hy]
  · have := hle s
    have := hle t
    simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
      StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
      Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
    rcases step_places hm with h | h | h <;> obtain ⟨rfl, h⟩ := h <;>
      split_ifs <;> first | omega |
        simp [ends, pow_two, add_mul, mul_add, sub_mul]
  · simp only [StendhalAlgebra.upF, map_mul, FreeAlgebra.lift_ι_apply]
    rw [value_up_mul_up e3 e4, mul_assoc, value_up_mul_up e1 e2, zero_mul, mul_zero]
  · simp only [StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply]
    rw [value_down_mul_down e3 e4, mul_assoc, value_down_mul_down e1 e2, zero_mul, mul_zero]
  · exact absurd (Subsingleton.elim _ _) hne
  · have := hle r
    have := hle s
    have := hle t
    have := lo_hi_val hν a
    have := congrArg Fin.val hstrand
    have := adjacent_places hν hr
    have := adjacent_places hν ht
    simp only [StendhalAlgebra.upF, StendhalAlgebra.downF, StendhalAlgebra.crossF,
      StendhalAlgebra.idemF, StendhalAlgebra.dotF, map_add, map_sum, map_mul, map_pow,
      FreeAlgebra.lift_ι_apply, value, swap_eq, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr,
      Sum.elim_inl]
    rcases step_places e1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases step_places e2 with ⟨h', g⟩ | ⟨h', g⟩ | ⟨h', g⟩ <;>
        first
        | exact absurd h' (by decide)
        | (simp (disch := omega) only [if_pos, if_neg]
           simp [ends, add_mul, mul_sub])

include hy hν in
/-- The values satisfy the local relations. -/
theorem value_rel {p q : FreeAlgebra k (StendhalAlgebra.Gen ends ν)}
    (h : StendhalAlgebra.Rel Q ends ν p q) :
    FreeAlgebra.lift k (value R y) p = FreeAlgebra.lift k (value R y) q := by
  rcases h with h | h | h | h
  exacts [value_idemRel hν h, value_isotopyRel hy hν h, value_blackRel Q hν h,
    value_redRel hy hν h]

variable (R y)

/-- The representation of the algebra of local relations. -/
noncomputable def stendhalRep : StendhalAlgebra Q ends ν →ₐ[k] Matrix (Fin 4) (Fin 4) R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (value R y), fun _ _ h => value_rel Q hy hν h⟩

/-- The value on a generator. -/
theorem stendhalRep_gen (g : StendhalAlgebra.Gen ends ν) :
    stendhalRep R y Q hy hν (StendhalAlgebra.mk Q ends (FreeAlgebra.ι k g)) = value R y g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

open Classical in
/-- The representation: a violated arrangement has a black strand left of all red ones. -/
noncomputable def rep : TensorProductAlgebra Q ends ν →ₐ[k] Matrix (Fin 4) (Fin 4) R :=
  RingQuot.liftAlgHom k ⟨stendhalRep R y Q hy hν, fun p q h => by
    obtain ⟨s, ⟨a, ha⟩, rfl, rfl⟩ := h
    have := ha 0
    rw [map_zero]
    refine (stendhalRep_gen R y Q hy hν _).trans ?_
    simp only [value, Sum3.in₀, Sum.elim_inl]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩

/-- The value on a class. -/
theorem rep_mk (x : StendhalAlgebra Q ends ν) :
    rep R y Q hy hν (TensorProductAlgebra.mk Q ends x) = stendhalRep R y Q hy hν x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The value on an idempotent. -/
theorem rep_idem (s : StendhalTriple ends ν) :
    rep R y Q hy hν (TensorProductAlgebra.idem Q ends s) = value R y (Sum3.in₀ s) :=
  (rep_mk R y Q hy hν _).trans (stendhalRep_gen R y Q hy hν _)

end KhovanovStudies.WebsterCapPassing
