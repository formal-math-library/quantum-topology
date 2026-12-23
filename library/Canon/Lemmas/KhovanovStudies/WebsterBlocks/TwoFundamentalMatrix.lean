/-
The block of two black strands for two red strands of weight one.
-/
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.TwoFundamentalVanishing
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases

/-!
# Two red strands of weight one and two black strands: matrices of size three

For one letter and two red strands of weight one, two arrangements of two black strands survive:
both on the right of the red strands, where the nilHecke algebra of two strands acts on a plane,
and one between the red strands, which gives a line. The block `T^{(ω,ω)}_2` is the algebra of
matrices of size three.

## Main results

* `KhovanovStudies.WebsterBlocks.TwoTwo.rep`: the representation on three coordinates.
* `KhovanovStudies.WebsterBlocks.TwoTwo.equivMatrix`: it is an isomorphism.
-/

universe u v

noncomputable section

namespace KhovanovStudies.WebsterBlocks.TwoTwo

open KLR Matrix
open KLRAlgebra (lo hi)

variable {I : Type u} [Subsingleton I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) {lam : Fin 2 → I → ℕ} {ν : Multiset I}
  (hν : Multiset.card ν = 2) (hlam : ∀ m i, lam m i = 1)

/-- Both black strands are on the right of the red strands. -/
def IsRight (s : StendhalTriple lam ν) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 0

/-- One black strand is between the red strands. -/
def IsBetween (s : StendhalTriple lam ν) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1

/-- An arrangement is determined by the places of the red strands. -/
theorem eq_of_kappa_val {s t : StendhalTriple lam ν} (h0 : (s.kappa 0 : ℕ) = t.kappa 0)
    (h1 : (s.kappa 1 : ℕ) = t.kappa 1) : s = t :=
  StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext (by fin_cases m; exacts [h0, h1])))

/-- An arrangement on the right is unique. -/
theorem IsRight.eq {s t : StendhalTriple lam ν} (hs : IsRight s) (ht : IsRight t) : s = t :=
  eq_of_kappa_val (hs.1.trans ht.1.symm) (hs.2.trans ht.2.symm)

/-- An arrangement with one strand between is unique. -/
theorem IsBetween.eq {s t : StendhalTriple lam ν} (hs : IsBetween s) (ht : IsBetween t) : s = t :=
  eq_of_kappa_val (hs.1.trans ht.1.symm) (hs.2.trans ht.2.symm)

omit [Subsingleton I] in
/-- The two arrangements differ. -/
theorem IsRight.not_isBetween {s : StendhalTriple lam ν} (hs : IsRight s) : ¬IsBetween s :=
  fun h => by
    have h1 := hs.2
    rw [h.2] at h1
    exact one_ne_zero h1

omit [Subsingleton I] in
/-- There is an arrangement with both black strands on the right. -/
theorem exists_isRight : ∃ s : StendhalTriple lam ν, IsRight s := by
  obtain ⟨q⟩ := KLRAlgebra.Seq.nonempty ν
  exact ⟨⟨q, ⟨fun _ => 0, monotone_const⟩⟩, rfl, rfl⟩

include hν in
omit [Subsingleton I] in
/-- There is an arrangement with one black strand between the red ones. -/
theorem exists_isBetween : ∃ s : StendhalTriple lam ν, IsBetween s := by
  obtain ⟨q⟩ := KLRAlgebra.Seq.nonempty ν
  exact ⟨⟨q, ⟨![0, ⟨1, by omega⟩], Fin.monotone_iff_le_succ.2 fun a => by
    obtain rfl := Subsingleton.elim a 0
    exact Fin.zero_le _⟩⟩, rfl, rfl⟩

omit [Subsingleton I] in
/-- A step that ends between starts on the right, at the second red strand. -/
theorem step_isBetween {m : Fin 2} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (ht : IsBetween t) : IsRight s ∧ m = 1 := by
  fin_cases m
  · exact absurd (ht.1.symm.trans h.2.1) (Nat.succ_ne_zero _).symm
  · have h1 : Nat.succ (s.kappa 1 : ℕ) = 1 := h.2.1.symm.trans ht.2
    have h0 : (t.kappa 0 : ℕ) = s.kappa 0 := congrArg Fin.val (h.2.2 0 (by decide))
    exact ⟨⟨h0.symm.trans ht.1, by omega⟩, rfl⟩

omit [Subsingleton I] in
/-- A step that starts on the right ends between. -/
theorem isBetween_of_step {m : Fin 2} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (hs : IsRight s) : IsBetween t := by
  have hle := Fin.le_def.1 (t.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide))
  fin_cases m
  · have h0 : (t.kappa 0 : ℕ) = Nat.succ (s.kappa 0) := h.2.1
    have h1 : (t.kappa 1 : ℕ) = s.kappa 1 := congrArg Fin.val (h.2.2 1 (by decide))
    have := hs.2
    omega
  · have h0 : (t.kappa 0 : ℕ) = s.kappa 0 := congrArg Fin.val (h.2.2 0 (by decide))
    have h1 : (t.kappa 1 : ℕ) = Nat.succ (s.kappa 1) := h.2.1
    exact ⟨h0.trans hs.1, h1.trans (congrArg Nat.succ hs.2)⟩

include hν in
omit [Subsingleton I] in
/-- Two neighbouring black strands have no red strand between. -/
theorem not_isBetween_of_adjacent {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (ha : s.Adjacent a) : ¬IsBetween s := fun h => ha 1 (by
  have := a.isLt
  simp [hi, h.2]
  omega)

open Classical in
/-- The matrices of the generating diagrams. -/
def value : StendhalAlgebra.Gen lam ν → Matrix (Fin 3) (Fin 3) k :=
  StendhalAlgebra.genMap
    (fun s => if IsRight s then single 0 0 1 + single 2 2 1
      else if IsBetween s then single 1 1 1 else 0)
    (fun a s => if IsRight s then (if (a : ℕ) = 0 then single 2 0 1 else -single 2 0 1) else 0)
    (fun _ s _ => if IsRight s then single 0 2 1 else 0)
    (fun _ _ t _ => if IsBetween t then single 1 0 1 else 0)
    (fun _ _ t _ => if IsBetween t then single 2 1 1 else 0)

include hν hlam in
/-- The matrices satisfy the local relations. -/
theorem value_rel {p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) p =
      FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) q := by
  classical
  have hswap : ∀ (s : StendhalTriple lam ν) a, s.swap a = s := fun s a =>
    StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have hfin : ∀ a : Fin (Multiset.card ν), (a : ℕ) = 0 ∨ (a : ℕ) = 1 := fun a => by omega
  have hlo : ∀ a : Fin (Multiset.card ν - 1), (lo a : ℕ) = 0 ∧ (hi a : ℕ) = 1 := fun a => by
    refine ⟨?_, ?_⟩ <;> simp [lo, hi] <;> omega
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
    · simp only [StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀]
      split_ifs <;> simp [add_mul, mul_add]
    · simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀]
      split_ifs with a b c d e f <;> first
        | exact absurd (IsRight.eq ‹_› ‹_›) hst
        | exact absurd (IsBetween.eq ‹_› ‹_›) hst
        | simp [add_mul, mul_add]
    · obtain ⟨r, hr⟩ := exists_isRight (lam := lam) (ν := ν)
      obtain ⟨b, hb⟩ := exists_isBetween (lam := lam) hν
      have hrb : r ≠ b := fun e => hr.not_isBetween (e ▸ hb)
      have := Fintype.ofFinite (StendhalTriple lam ν)
      rw [finsum_eq_sum_of_fintype, map_sum, map_one,
        Finset.sum_eq_add_of_mem r b (Finset.mem_univ _) (Finset.mem_univ _) hrb fun s _ hs => by
          have h1 : ¬IsRight s := fun h => hs.1 (h.eq hr)
          have h2 : ¬IsBetween s := fun h => hs.2 (h.eq hb)
          simp [StendhalAlgebra.idemF, value, StendhalAlgebra.genMap, h1, h2, Sum3.in₀]]
      simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value, StendhalAlgebra.genMap,
        Sum3.in₀, if_pos hr, if_neg (fun h : IsRight b => h.not_isBetween hb), if_pos hb]
      ext x y
      fin_cases x <;> fin_cases y <;> simp [single]
    · simp only [StendhalAlgebra.idemF, StendhalAlgebra.dotF, map_mul, FreeAlgebra.lift_ι_apply,
        value, StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁]
      split_ifs <;> simp [add_mul, mul_add]
    · simp only [StendhalAlgebra.idemF, StendhalAlgebra.crossF, map_mul, FreeAlgebra.lift_ι_apply,
        value, StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₂, hswap]
      split_ifs <;> simp [add_mul, mul_add]
    all_goals
      simp only [StendhalAlgebra.idemF, StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul,
        FreeAlgebra.lift_ι_apply, value, StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂]
      by_cases ht : IsBetween t
      · have hs := (step_isBetween hm ht).1
        have hnt : ¬IsRight t := fun h => h.not_isBetween ht
        simp [ht, hs, hnt, mul_add, add_mul]
      · simp [ht]
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ | ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
    · simp only [StendhalAlgebra.dotF, map_mul, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₁]
      split_ifs <;> simp
    · exfalso
      rcases hfin b with e | e
      · exact hb1 (Fin.ext (e.trans (hlo a).1.symm))
      · exact hb2 (Fin.ext (e.trans (hlo a).2.symm))
    · exact absurd (Fin.ext (by omega)) hab
    · simp only [StendhalAlgebra.dotF, StendhalAlgebra.upF, map_mul, FreeAlgebra.lift_ι_apply,
        value, StendhalAlgebra.genMap, Sum3.in₁, Sum3.in₂]
      split_ifs <;> simp
    · simp only [StendhalAlgebra.dotF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply,
        value, StendhalAlgebra.genMap, Sum3.in₁, Sum3.in₂]
      split_ifs <;> simp
    iterate 2
      · have h1 := not_isBetween_of_adjacent hν ht
        simp [StendhalAlgebra.crossF, StendhalAlgebra.upF, StendhalAlgebra.downF, value,
          StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂, hswap, h1]
    iterate 2
      · simp only [StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply,
          value, StendhalAlgebra.genMap, Sum3.in₁, Sum3.in₂]
        split_ifs <;> simp
    · simp only [StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply,
        value, StendhalAlgebra.genMap, Sum3.in₁, Sum3.in₂]
      by_cases ht : IsBetween t
      · exact absurd ((step_isBetween e1 ht).2.trans (step_isBetween e2 ht).2.symm) hne
      · simp [ht]
  · rcases h with ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, -, rfl, rfl⟩ |
      ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, hne, -⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨a, b, s, ha, hb, hab, -⟩
    · exact absurd (Subsingleton.elim _ _) hne
    · exact absurd (Subsingleton.elim _ _) hne
    iterate 2
      · simp only [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, map_add,
          map_mul, FreeAlgebra.lift_ι_apply, value, StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁,
          Sum3.in₂, hlo]
        have := not_isBetween_of_adjacent hν ha
        by_cases hs : IsRight s <;> simp [hs, this]
    · simp only [StendhalAlgebra.crossF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₂, hswap]
      split_ifs <;> simp
    · exact absurd (Subsingleton.elim _ _) hne
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
  · rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, hne, -⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, -, rfl, rfl⟩
    · simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂, hlam, pow_one]
      by_cases ht : IsBetween t
      · obtain ⟨hs, rfl⟩ := step_isBetween hm ht
        have h0 : s.kappa 1 = 0 := Fin.ext hs.2
        simp [ht, hs, h0, mul_add]
      · have hs : ¬IsRight s := fun h => ht (isBetween_of_step hm h)
        simp [ht, hs]
    · have hnt : ¬IsRight t := fun h => by
        have := hm.2.1
        fin_cases m
        · exact absurd (h.1.symm.trans this) (Nat.succ_ne_zero _).symm
        · exact absurd (h.2.symm.trans this) (Nat.succ_ne_zero _).symm
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂, hlam, pow_one, if_neg hnt]
      split_ifs <;> simp
    iterate 2
      · simp only [StendhalAlgebra.crossF, StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul,
          FreeAlgebra.lift_ι_apply, value, StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂,
          hswap]
        split_ifs <;> simp
    · exact absurd (Subsingleton.elim _ _) hne
    · have htn : ¬IsBetween t := not_isBetween_of_adjacent hν ht
      simp only [hlam, Finset.sum_range_one, pow_zero, mul_one, Nat.sub_self,
        map_add, map_mul, StendhalAlgebra.upF, StendhalAlgebra.downF,
        StendhalAlgebra.crossF, StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value,
        StendhalAlgebra.genMap, Sum3.in₀, Sum3.in₁, Sum3.in₂, hswap, if_neg htn]
      by_cases hs : IsBetween s
      · have hsn : ¬IsRight s := fun h => h.not_isBetween hs
        simp [hs, hsn, (step_isBetween e1 hs).1]
      · have hsn : ¬IsRight s := fun h => by
          have := e1.2.1
          fin_cases m
          · exact absurd (h.1.symm.trans this) (Nat.succ_ne_zero _).symm
          · exact absurd (h.2.symm.trans this) (Nat.succ_ne_zero _).symm
        simp [hs, hsn]

/-- The representation of the algebra of local relations. -/
def stendhalRep : StendhalAlgebra Q lam ν →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  StendhalAlgebra.lift Q lam value fun _ _ h => value_rel Q hν hlam h

/-- **The representation of `T^{(ω,ω)}_2` on three coordinates.** -/
def rep : TensorProductAlgebra Q lam ν →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  TensorProductAlgebra.lift Q lam (stendhalRep Q hν hlam) fun s ⟨a, ha⟩ => by
    classical
    rw [stendhalRep, StendhalAlgebra.lift_idem]
    have h0 : (s.kappa 0 : ℕ) ≠ 0 := Nat.ne_zero_of_lt (ha 0)
    simp [value, StendhalAlgebra.genMap, IsRight, IsBetween, h0]

/-- The representation on a class. -/
theorem rep_mk (x : StendhalAlgebra Q lam ν) :
    rep Q hν hlam (TensorProductAlgebra.mk Q lam x) = stendhalRep Q hν hlam x :=
  TensorProductAlgebra.lift_mk _ _ _ _ x

/-! ### The inverse -/

include hν hlam in
/-- Only the two arrangements survive. -/
theorem idem_eq_zero_of_not {s : StendhalTriple lam ν}
    (h1 : ¬IsRight s) (h2 : ¬IsBetween s) : TensorProductAlgebra.idem Q lam s = 0 := by
  by_cases h0 : (s.kappa 0 : ℕ) = 0
  · refine idem_eq_zero_of_two_le_kappa Q hlam ?_
    have := (s.kappa 1).isLt
    have h1' : (s.kappa 1 : ℕ) ≠ 0 := fun h => h1 ⟨h0, h⟩
    have h2' : (s.kappa 1 : ℕ) ≠ 1 := fun h => h2 ⟨h0, h⟩
    omega
  · exact idem_eq_zero_of_kappa_zero_ne_zero Q h0

section Units

variable {r b : StendhalTriple lam ν} (hr : IsRight r) (hb : IsBetween b) (h : r.Step 1 b)
  {a : Fin (Multiset.card ν - 1)} (hadj : r.Adjacent a)

omit [Subsingleton I] in
include hν in
/-- The two black strands are the first and the second. -/
theorem lo_hi_val : (lo a : ℕ) = 0 ∧ (hi a : ℕ) = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [lo, hi] <;> omega

include hν hlam hb in
/-- A dot on the arrangement with a strand between is zero. -/
theorem dot_between (c : Fin (Multiset.card ν)) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam c b) = 0 := by
  have := c.isLt
  rcases Nat.eq_zero_or_pos (c : ℕ) with hc | hc
  · exact dot_first_eq_zero_of_kappa_one_ne_zero Q hlam hb.1 (by rw [hb.2]; omega) hc
  · exact dot_second_eq_zero_of_kappa_one_eq_one Q hlam hb.2 (by omega)

include hν hlam hr hb in
/-- The unit is the sum of the idempotents of the two arrangements. -/
theorem idem_add_idem :
    TensorProductAlgebra.idem Q lam r + TensorProductAlgebra.idem Q lam b = 1 := by
  classical
  rw [← TensorProductAlgebra.sum_idem Q lam]
  refine (Finset.sum_eq_add_of_mem r b (Finset.mem_univ _) (Finset.mem_univ _)
    (fun e => hr.not_isBetween (e ▸ hb)) fun s _ hs => ?_).symm
  exact idem_eq_zero_of_not Q hν hlam (fun e => hs.1 (e.eq hr)) fun e => hs.2 (e.eq hb)

include hν hlam hb in
/-- Crossing to the left and back from the arrangement with a strand between gives zero. -/
theorem up_mul_down_between : TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) = 0 := by
  rw [← map_mul, StendhalAlgebra.up_mul_down, hlam, pow_one, StendhalAlgebra.dot_mul_idem,
    dot_between Q hν hlam hb]

omit [Subsingleton I] in
include hlam in
/-- Crossing to the left and back from the right gives the dot on the first strand. -/
theorem down_mul_up_right (ha : h.strand = lo a) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) := by
  rw [← map_mul, StendhalAlgebra.down_mul_up, hlam, pow_one, StendhalAlgebra.dot_mul_idem, ha]

omit [Subsingleton I] in
include hν hr in
/-- The strand that crosses first is the first one. -/
theorem strand_eq : h.strand = lo a :=
  Fin.ext (hr.2.trans (lo_hi_val hν (a := a)).1.symm)

include hν hlam hr hb h in
/-- The nilHecke relations on the right: the second dot is the negative of the first, which
writes the idempotent. -/
theorem cross_dot_add_dot_cross :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (hi a) r) =
        -TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) ∧
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) = 0 ∧
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) +
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) =
      TensorProductAlgebra.idem Q lam r := by
  have heq : r.seq (lo a) = r.seq (hi a) := Subsingleton.elim _ _
  have hswap : r.swap a = r := StendhalTriple.swap_eq_self heq
  have e1 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.cross_mul_dot_lo_of_eq Q lam hadj heq)
  have e2 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
  have e3 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq)
  have e4 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.dot_mul_dot_comm Q lam (lo a) (hi a) r)
  have e5 := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.dot_mul_idem Q lam (lo a) r)
  have e6 := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.dot_mul_idem Q lam (hi a) r)
  have e7 := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem_mul_dot Q lam (lo a) r)
  simp only [hswap] at e3
  rw [map_add, map_mul, map_mul, TensorProductAlgebra.mk_idem] at e1 e2
  rw [map_mul, map_zero] at e3
  rw [map_mul, map_mul] at e4
  rw [map_mul, TensorProductAlgebra.mk_idem] at e5 e6 e7
  have hX : TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) = 0 := by
    rw [← down_mul_up_right Q hlam h (strand_eq hν hr h), mul_assoc,
      ← mul_assoc (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)),
      up_mul_down_between Q hν hlam hb h, zero_mul, mul_zero]
  generalize TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) = c at *
  generalize TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) = x at *
  generalize TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (hi a) r) = y at *
  generalize TensorProductAlgebra.idem Q lam r = e at *
  have hz : y * y * c + (x + y) = 0 := by
    calc y * y * c + (x + y) = (y * c + e) * x := by
          rw [add_mul, e7, mul_assoc y c x, e1, mul_add, e6, ← mul_assoc]
          abel
      _ = c * (x * x) := by rw [← e1, mul_assoc]
      _ = 0 := by rw [hX, mul_zero]
  have hzc : (x + y) * c = 0 := by
    have := congrArg (· * c) hz
    simpa [add_mul, mul_assoc, e3] using this
  have hy : x + y = 0 := by
    calc x + y = (x + y) * e := by rw [add_mul, e5, e6]
      _ = (x + y) * (c * x - y * c) := by rw [e1]; congr 1; abel
      _ = ((x + y) * c) * x - y * ((x + y) * c) := by
          rw [mul_sub, mul_assoc, ← mul_assoc (x + y) y c, ← mul_assoc y (x + y) c,
            add_mul x y y, mul_add y x y, e4]
      _ = 0 := by rw [hzc, zero_mul, mul_zero, sub_zero]
  have hy' : y = -x := (neg_eq_of_add_eq_zero_right hy).symm
  refine ⟨hy', e3, ?_⟩
  rw [e1, hy', neg_mul]
  abel

/-- The columns through the arrangement with a strand between. -/
def col : Fin 3 → TensorProductAlgebra Q lam ν :=
  ![TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h),
    TensorProductAlgebra.idem Q lam b,
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)]

/-- The rows through the arrangement with a strand between. -/
def row : Fin 3 → TensorProductAlgebra Q lam ν :=
  ![TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h),
    TensorProductAlgebra.idem Q lam b,
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj)]

include hν hlam hr hb h hadj in
/-- A row meets a column in the idempotent between or in zero. -/
theorem row_mul_col (i j : Fin 3) :
    row Q h hadj i * col Q h hadj j =
      if i = j then TensorProductAlgebra.idem Q lam b else 0 := by
  obtain ⟨t, h₂⟩ := b.exists_step 1 (by rw [hb.2]; omega) fun m hm => by
    fin_cases m <;> simp at hm
  have hswap : ∀ (s : StendhalTriple lam ν) c, s.swap c = s := fun s c =>
    StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have ht : t.Adjacent a := fun m => by
    have h0 : (t.kappa 0 : ℕ) = b.kappa 0 := congrArg Fin.val (h₂.2.2 0 (by decide))
    have h1 := h₂.2.1
    rw [(lo_hi_val hν (a := a)).2]
    fin_cases m
    · show (t.kappa 0 : ℕ) ≠ 1
      rw [h0, hb.1]
      omega
    · show (t.kappa 1 : ℕ) ≠ 1
      rw [h1, hb.2]
      omega
  have hc : TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a t ht) = 0 := by
    rw [← StendhalAlgebra.cross_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
      idem_eq_zero_of_two_le_kappa Q hlam (by rw [h₂.2.1, hb.2]), mul_zero]
  have hUcD : TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) =
      TensorProductAlgebra.idem Q lam b := by
    have e := congrArg (TensorProductAlgebra.mk Q lam)
      (StendhalAlgebra.up_mul_cross_mul_down_of_eq Q lam a h h₂ hadj ht (strand_eq hν hr h)
        (Subsingleton.elim _ _))
    simp only [hswap, map_mul, map_add, hc, mul_zero, zero_mul, zero_add, hlam,
      Finset.sum_range_one, pow_zero, Nat.sub_self, mul_one] at e
    exact e
  have hrb : r ≠ b := fun e => hr.not_isBetween (e ▸ hb)
  have hfD : TensorProductAlgebra.idem Q lam b *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) = 0 := by
    rw [← StendhalAlgebra.idem_mul_down, map_mul, TensorProductAlgebra.mk_idem, ← mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q lam hrb.symm, zero_mul]
  have hUf : TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
      TensorProductAlgebra.idem Q lam b = 0 := by
    rw [← StendhalAlgebra.up_mul_idem, map_mul, TensorProductAlgebra.mk_idem, mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q lam hrb, mul_zero]
  have hfc : TensorProductAlgebra.idem Q lam b *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) = 0 := by
    rw [← StendhalAlgebra.idem_mul_cross, map_mul, TensorProductAlgebra.mk_idem, hswap, ← mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q lam hrb.symm, zero_mul]
  have hcf : TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
      TensorProductAlgebra.idem Q lam b = 0 := by
    rw [← StendhalAlgebra.cross_mul_idem, map_mul, TensorProductAlgebra.mk_idem, mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q lam hrb, mul_zero]
  have hcc := (cross_dot_add_dot_cross Q hν hlam hr hb h hadj).2.1
  have hUD := up_mul_down_between Q hν hlam hb h
  fin_cases i <;> fin_cases j <;>
    simp [row, col, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam b), hfD, hfc, hUf,
      hcf, hUD, TensorProductAlgebra.idem_mul_idem] <;>
    simp [← mul_assoc, hUcD, hcc]

include hν hlam hr hb h hadj in
/-- The units of the diagonal add up to one. -/
theorem sum_col_mul_row : ∑ i, col Q h hadj i * row Q h hadj i = 1 := by
  have hX := down_mul_up_right Q hlam h (strand_eq hν hr h (a := a))
  simp [Fin.sum_univ_three, col, row, mul_assoc, hX, TensorProductAlgebra.idem_mul_idem]
  rw [← mul_assoc (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)), hX, add_right_comm,
    (cross_dot_add_dot_cross Q hν hlam hr hb h hadj).2.2]
  exact idem_add_idem Q hν hlam hr hb

include hν hlam hr hb h hadj in
/-- The products of a column and a row multiply as the matrix units do. -/
theorem col_row_mul_col_row (i j i' j' : Fin 3) :
    col Q h hadj i * row Q h hadj j * (col Q h hadj i' * row Q h hadj j') =
      if j = i' then col Q h hadj i * row Q h hadj j' else 0 := by
  have hcol : col Q h hadj i * TensorProductAlgebra.idem Q lam b = col Q h hadj i := by
    have hD : TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) *
        TensorProductAlgebra.idem Q lam b =
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
      rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.down_mul_idem]
    fin_cases i <;> simp [col, mul_assoc, hD, TensorProductAlgebra.idem_mul_idem]
  rw [mul_assoc, ← mul_assoc (row Q h hadj j), row_mul_col Q hν hlam hr hb h hadj]
  split_ifs
  · rw [← mul_assoc, hcol]
  · rw [zero_mul, mul_zero]

/-- The linear map that sends the matrix units to the products of a column and a row. -/
def ofMatrixLinear : Matrix (Fin 3) (Fin 3) k →ₗ[k] TensorProductAlgebra Q lam ν :=
  ∑ i, ∑ j, (Matrix.entryLinearMap k k i j).smulRight (col Q h hadj i * row Q h hadj j)

omit [Subsingleton I] in
/-- The value on a matrix. -/
theorem ofMatrixLinear_apply (M : Matrix (Fin 3) (Fin 3) k) :
    ofMatrixLinear Q h hadj M = ∑ i, ∑ j, M i j • (col Q h hadj i * row Q h hadj j) := by
  simp [ofMatrixLinear]

/-- The homomorphism from matrices to the block. -/
def ofMatrix : Matrix (Fin 3) (Fin 3) k →ₐ[k] TensorProductAlgebra Q lam ν :=
  AlgHom.ofLinearMap (ofMatrixLinear Q h hadj)
    (by
      rw [ofMatrixLinear_apply, ← sum_col_mul_row Q hν hlam hr hb h hadj]
      simp [Fin.sum_univ_three])
    fun M N => by
      simp only [ofMatrixLinear_apply, Matrix.mul_apply, Fin.sum_univ_three, add_mul, mul_add,
        smul_mul_smul_comm, col_row_mul_col_row Q hν hlam hr hb h hadj, add_smul]
      simp
      abel

/-- The value of the homomorphism on a matrix. -/
theorem ofMatrix_apply (M : Matrix (Fin 3) (Fin 3) k) :
    ofMatrix Q hν hlam hr hb h hadj M = ∑ i, ∑ j, M i j • (col Q h hadj i * row Q h hadj j) :=
  ofMatrixLinear_apply Q h hadj M

/-- Every product of a column and a row is in the image. -/
theorem col_mul_row_mem_range (i j : Fin 3) :
    col Q h hadj i * row Q h hadj j ∈ (ofMatrix Q hν hlam hr hb h hadj).range := by
  refine ⟨single i j 1, ?_⟩
  show ofMatrix Q hν hlam hr hb h hadj (single i j 1) = _
  rw [ofMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- The homomorphism from matrices is surjective: every generating diagram is in its image. -/
theorem ofMatrix_surjective : Function.Surjective (ofMatrix Q hν hlam hr hb h hadj) := by
  classical
  intro x
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam x
  let S := (ofMatrix Q hν hlam hr hb h hadj).range
  have hX := down_mul_up_right Q hlam h (strand_eq hν hr h (a := a))
  obtain ⟨hY, -, hsum⟩ := cross_dot_add_dot_cross Q hν hlam hr hb h hadj
  have hU : TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) ∈ S := by
    convert col_mul_row_mem_range Q hν hlam hr hb h hadj 1 0 using 1
    simp [col, row, ← TensorProductAlgebra.mk_idem, ← map_mul]
  have hD : TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) ∈ S := by
    convert col_mul_row_mem_range Q hν hlam hr hb h hadj 2 1 using 1
    simp [col, row, ← TensorProductAlgebra.mk_idem, ← map_mul]
  have hb' : TensorProductAlgebra.idem Q lam b ∈ S := by
    convert col_mul_row_mem_range Q hν hlam hr hb h hadj 1 1 using 1
    simp [col, row, TensorProductAlgebra.idem_mul_idem]
  have hr' : TensorProductAlgebra.idem Q lam r ∈ S := by
    rw [eq_sub_of_add_eq (idem_add_idem Q hν hlam hr hb)]
    exact S.sub_mem S.one_mem hb'
  have hXS : TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) r) ∈ S := by
    rw [← hX]
    exact S.mul_mem hD hU
  have hc : TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) ∈ S := by
    convert col_mul_row_mem_range Q hν hlam hr hb h hadj 0 2 using 1
    rw [show col Q h hadj 0 = TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) from rfl,
      show row Q h hadj 2 = TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj) from rfl,
      mul_assoc, ← mul_assoc (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)), hX,
      ← eq_sub_of_add_eq' hsum |>.symm, mul_sub, ← mul_assoc,
      (cross_dot_add_dot_cross Q hν hlam hr hb h hadj).2.1, zero_mul, sub_zero,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.cross_mul_idem]
  refine StendhalAlgebra.mem_of_generators Q lam (S.comap (TensorProductAlgebra.mk Q lam))
    (fun s => ?_) (fun c s => ?_) (fun c s hs => ?_) (fun m s t hst => ?_)
    (fun m s t hst => ?_) y <;>
      show TensorProductAlgebra.mk Q lam _ ∈ S
  · rw [TensorProductAlgebra.mk_idem]
    by_cases h1 : IsRight s
    · exact h1.eq hr ▸ hr'
    · by_cases h2 : IsBetween s
      · exact h2.eq hb ▸ hb'
      · rw [idem_eq_zero_of_not Q hν hlam h1 h2]
        exact S.zero_mem
  · by_cases h1 : IsRight s
    · obtain rfl := h1.eq hr
      obtain ⟨hl, hh⟩ := lo_hi_val hν (a := a)
      have := c.isLt
      rcases Nat.eq_zero_or_pos (c : ℕ) with hc | hc
      · obtain rfl : c = lo a := Fin.ext (hc.trans hl.symm)
        exact hXS
      · obtain rfl : c = hi a := Fin.ext (by omega)
        rw [hY]
        exact S.neg_mem hXS
    · by_cases h2 : IsBetween s
      · rw [dot_between Q hν hlam h2]
        exact S.zero_mem
      · rw [← StendhalAlgebra.dot_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
          idem_eq_zero_of_not Q hν hlam h1 h2, mul_zero]
        exact S.zero_mem
  · by_cases h1 : IsRight s
    · obtain rfl := h1.eq hr
      obtain rfl : c = a := Fin.ext (by have := c.isLt; have := a.isLt; omega)
      exact hc
    · rw [← StendhalAlgebra.cross_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
        idem_eq_zero_of_not Q hν hlam h1 (not_isBetween_of_adjacent hν hs), mul_zero]
      exact S.zero_mem
  all_goals
    by_cases h2 : IsBetween t
    · obtain ⟨hs, rfl⟩ := step_isBetween hst h2
      obtain rfl := hs.eq hr
      obtain rfl := h2.eq hb
      assumption
    · have h1 : ¬IsRight t := fun hh => by
        have := hst.2.1
        fin_cases m
        · exact absurd (hh.1.symm.trans this) (Nat.succ_ne_zero _).symm
        · exact absurd (hh.2.symm.trans this) (Nat.succ_ne_zero _).symm
      first
        | rw [← StendhalAlgebra.idem_mul_up, map_mul, TensorProductAlgebra.mk_idem,
            idem_eq_zero_of_not Q hν hlam h1 h2, zero_mul]
        | rw [← StendhalAlgebra.down_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
            idem_eq_zero_of_not Q hν hlam h1 h2, mul_zero]
      exact S.zero_mem

/-- The representation undoes the homomorphism from matrices. -/
theorem rep_comp_ofMatrix :
    ∀ M, rep Q hν hlam (ofMatrix Q hν hlam hr hb h hadj M) = M := fun M => by
  classical
  have hU : rep Q hν hlam (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)) =
      single 1 0 1 := by
    rw [rep_mk, stendhalRep, StendhalAlgebra.lift_up]
    exact if_pos hb
  have hD : rep Q hν hlam (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)) =
      single 2 1 1 := by
    rw [rep_mk, stendhalRep, StendhalAlgebra.lift_down]
    exact if_pos hb
  have hc : rep Q hν hlam (TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a r hadj)) =
      single 0 2 1 := by
    rw [rep_mk, stendhalRep, StendhalAlgebra.lift_cross]
    exact if_pos hr
  have hb' : rep Q hν hlam (TensorProductAlgebra.idem Q lam b) = single 1 1 1 := by
    rw [← TensorProductAlgebra.mk_idem, rep_mk, stendhalRep, StendhalAlgebra.lift_idem]
    exact (if_neg fun hh => IsRight.not_isBetween hh hb).trans (if_pos hb)
  have hcol : ∀ i, rep Q hν hlam (col Q h hadj i) = single i 1 1 := fun i => by
    fin_cases i <;> simp [col, hD, hc, hb']
  have hrow : ∀ i, rep Q hν hlam (row Q h hadj i) = single 1 i 1 := fun i => by
    fin_cases i <;> simp [row, hU, hc, hb']
  rw [ofMatrix_apply]
  simp only [map_sum, map_smul, map_mul, hcol, hrow]
  simp [← Matrix.matrix_eq_sum_single]

end Units

include hν hlam in
/-- **The representation is bijective**: `T^{(ω,ω)}_2` is the algebra of matrices of size three. -/
theorem rep_bijective : Function.Bijective (rep Q hν hlam) := by
  obtain ⟨r, hr⟩ := exists_isRight (lam := lam) (ν := ν)
  obtain ⟨b, h⟩ := r.exists_step 1 (by rw [hr.2]; omega) fun m hm => by
    fin_cases m <;> simp at hm
  have hb := isBetween_of_step h hr
  have hadj : r.Adjacent (⟨0, by omega⟩ : Fin (Multiset.card ν - 1)) := fun m => by
    fin_cases m
    · simp [hi, hr.1]
    · simp [hi, hr.2]
  refine ⟨fun x y hxy => ?_, fun M => ⟨_, rep_comp_ofMatrix Q hν hlam hr hb h hadj M⟩⟩
  obtain ⟨M, rfl⟩ := ofMatrix_surjective Q hν hlam hr hb h hadj x
  obtain ⟨N, rfl⟩ := ofMatrix_surjective Q hν hlam hr hb h hadj y
  rw [rep_comp_ofMatrix, rep_comp_ofMatrix] at hxy
  rw [hxy]

/-- **`T^{(ω,ω)}_2 ≃ End(k³)`.** -/
def equivMatrix : TensorProductAlgebra Q lam ν ≃ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  AlgEquiv.ofBijective (rep Q hν hlam) (rep_bijective Q hν hlam)

end KhovanovStudies.WebsterBlocks.TwoTwo

end
