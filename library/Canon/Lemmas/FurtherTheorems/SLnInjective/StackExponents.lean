/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcExponents
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The exponents of stacks of arcs and vertices in the triangle

The values of the corner arcs of `SL₃` with the highest state at one end and the next one at the
other have leading exponents.  The exponents of products of highest corner arcs and of vertices
determine the numbers of their factors.

## Main definitions

* `FurtherTheorems.SLnInjective.nextLeftExponent`, `FurtherTheorems.SLnInjective.nextRightExponent`: the
  exponents of these arcs.
* `FurtherTheorems.SLnInjective.stackExponent`: the exponent of a product.

## Main results

* `FurtherTheorems.SLnInjective.hasLead_slnCornerValue_next`,
  `FurtherTheorems.SLnInjective.slnReverseCornerValue_next`: the values of the arcs.
* `FurtherTheorems.SLnInjective.stackExponent_injective`: the exponents are different.
* `FurtherTheorems.SLnInjective.linearIndependent_of_hasLead`: elements with different leading
  exponents are linearly independent.
-/

open Set Skein Surface SLnTriangle

namespace FurtherTheorems.SLnInjective

/-- **Elements with different leading exponents are linearly independent.** -/
theorem linearIndependent_of_hasLead {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*}
    [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} [PartialOrder Λ] {ι : Type*} {k : ι → Λ}
    {x : ι → QuantumTorus R q ω} (hk : Function.Injective k) (hx : ∀ i, HasLead (k i) (x i)) :
    LinearIndependent R x := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi => by_contra fun hci => ?_
  obtain ⟨j, hj, hmax⟩ := (s.filter (c · ≠ 0)).exists_maximalFor k
    ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.1 hj
  have h := congrArg (fun y => (QuantumTorus.basis q ω).repr y (k j)) hc
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, map_zero,
    Finsupp.zero_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem j hjs fun l hl hlj => ?_] at h
  · exact hcj ((hx j).isUnit_repr.mul_left_eq_zero.1 h)
  · by_cases hcl : c l = 0
    · rw [hcl, zero_mul]
    · refine mul_eq_zero_of_right _ (by_contra fun hr => hlj (hk ?_))
      have h1 := (hx l).le_of_repr_ne_zero hr
      exact le_antisymm (hmax (Finset.mem_filter.2 ⟨hl, hcl⟩) h1) h1

/-- The highest exponent of an arc of `SL₃` which has the corner `a` on its left, with the highest
state at the side `a` and the next one at the other side. -/
def nextLeftExponent (a : Fin 3) (v : SmallVertex 3) : ℤ :=
  leftExponent a v - if (v.1 a : ℕ) = 1 ∧ (v.1 (a + 2) : ℕ) = 2 then 3 else 0

/-- The exponent of such an arc which has the corner `a` on its right. -/
def nextRightExponent (a : Fin 3) (v : SmallVertex 3) : ℤ :=
  rightExponent a v - if (v.1 a : ℕ) = 2 ∧ (v.1 (a + 2) : ℕ) = 1 then 3 else 0

variable {D F E' : Type*} [TopologicalSpace D] [Fintype F]
  {τ : IdealTriangulation D F E'} {f : F} {R : Type*} [CommRing R] {w : Rˣ} {a : Fin 3}

/-- The paths which climb through one line. -/
theorem mem_climbingPaths_iff {L : ℕ} {dec : Bool} {p : Fin 3 → Fin 3} (hL : L < 3) :
    p ∈ climbingPaths L (L + 1) dec ↔ ∃ i : Fin 3, 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ L ∧
      p = Pi.single ⟨L, hL⟩ i := by
  simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h1 := h ⟨L, hL⟩
    rw [if_pos ⟨le_rfl, Nat.lt_succ_self L⟩] at h1
    refine ⟨p ⟨L, hL⟩, h1.1, h1.2.1, funext fun d => ?_⟩
    by_cases hd : d = ⟨L, hL⟩
    · rw [hd, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hd]
      have h2 := h d
      rw [if_neg] at h2
      · exact Fin.ext h2
      · rintro ⟨h3, h4⟩
        exact hd (Fin.ext (by dsimp only; omega))
  · rintro ⟨i, h1, h2, rfl⟩ d
    by_cases hd : d = ⟨L, hL⟩
    · subst hd
      rw [if_pos ⟨le_rfl, Nat.lt_succ_self L⟩, Pi.single_eq_same]
      refine ⟨h1, h2, fun d' hd' hd'' => ?_⟩
      have : L < (d' : ℕ) := hd'
      omega
    · rw [Pi.single_eq_of_ne hd, if_neg]
      · rfl
      · rintro ⟨h3, h4⟩
        exact hd (Fin.ext (by dsimp only; omega))

/-- The vertices west of a path which climbs through one line. -/
theorem isWestOfPath_single_iff {L : ℕ} (hL : L < 3) {i : Fin 3} {b : SmallVertex 3} :
    IsWestOfPath L (L + 1) (Pi.single ⟨L, hL⟩ i) a b ↔
      L + b.1 a = 3 ∧ (b.1 (a + 2) : ℕ) < i := by
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    obtain rfl : d = ⟨L, hL⟩ := Fin.ext (by dsimp only; omega)
    rw [Pi.single_eq_same] at h4
    exact ⟨h1, h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨L, hL⟩, h1, le_rfl, Nat.lt_succ_self L, by rwa [Pi.single_eq_same]⟩

/-- **The entry for the states `2`, `1`** of an arc which has the corner on its left. -/
theorem hasLead_slnCornerValue_next :
    HasLead (triangleExponent τ f (nextLeftExponent a)) (slnCornerValue w τ f a (2 : Fin 3) 1) := by
  have h : climbingPaths (n := 3) 2 3 true = {Pi.single 2 2, Pi.single 2 1} := by
    ext p
    refine (mem_climbingPaths_iff (L := 2) (by norm_num)).trans ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, h1, h2, rfl⟩
      obtain rfl | rfl : i = 2 ∨ i = 1 := by omega
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨2, by decide, by decide, rfl⟩, ⟨1, by decide, by decide, rfl⟩]
  have hexp : ∀ (i : Fin 3) {_ : ∀ b : SmallVertex 3, Decidable
      (3 ≤ ((1 : Fin 3) : ℕ) + (b.1 a : ℕ) ∨ IsWestOfPath 2 3 (Pi.single 2 i) a b)},
      (fun b : SmallVertex 3 => (if 3 ≤ ((1 : Fin 3) : ℕ) + (b.1 a : ℕ) ∨
        IsWestOfPath 2 3 (Pi.single 2 i) a b then ((3 : ℕ) : ℤ) else 0) - (b.1 a : ℤ)) =
        fun b => leftExponent a b -
          if (b.1 a : ℕ) = 1 ∧ (i : ℕ) ≤ b.1 (a + 2) then 3 else 0 := fun i _ => by
    funext b
    have h1 : IsWestOfPath 2 3 (Pi.single 2 i) a b ↔ 2 + (b.1 a : ℕ) = 3 ∧ (b.1 (a + 2) : ℕ) < i :=
      isWestOfPath_single_iff (L := 2) (by norm_num)
    have h2 := (b.1 a).isLt
    rw [leftExponent, if_congr (or_congr Iff.rfl h1) rfl rfl,
      show ((1 : Fin 3) : ℕ) = 1 from rfl]
    split_ifs <;> omega
  have hne : (Pi.single 2 2 : Fin 3 → Fin 3) ≠ Pi.single 2 1 := by decide
  have hval : slnCornerValue w τ f a (2 : Fin 3) 1 =
      QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f fun b => leftExponent a b -
          if (b.1 a : ℕ) = 1 ∧ ((2 : Fin 3) : ℕ) ≤ b.1 (a + 2) then 3 else 0) +
      QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f fun b => leftExponent a b -
          if (b.1 a : ℕ) = 1 ∧ ((1 : Fin 3) : ℕ) ≤ b.1 (a + 2) then 3 else 0) := by
    rw [slnCornerValue, if_pos (by decide)]
    refine (congrArg (fun A : Finset (Fin 3 → Fin 3) => A.sum _) h).trans ?_
    rw [Finset.sum_pair hne]
    exact congrArg₂ (fun x y => QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f x) +
      QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f y)) (hexp 2) (hexp 1)
  have h2 : (fun b : SmallVertex 3 => leftExponent a b -
      if (b.1 a : ℕ) = 1 ∧ ((2 : Fin 3) : ℕ) ≤ b.1 (a + 2) then 3 else 0) = nextLeftExponent a := by
    funext b
    have h3 := (b.1 (a + 2)).isLt
    rw [nextLeftExponent, if_congr (and_congr Iff.rfl ⟨fun h => le_antisymm (by omega) h, fun h =>
      h.ge⟩) rfl rfl]
    rfl
  rw [hval, h2]
  refine (hasLead_e _).add (e_mem_exponentsIn (triangleExponent_strictMono (Pi.lt_def.2
    ⟨fun b => ?_, ⟨fun _ => 1, by simp⟩, ?_⟩)))
  · rw [nextLeftExponent]
    have h3 : ((1 : Fin 3) : ℕ) = 1 := rfl
    dsimp only
    split_ifs <;> omega
  · rw [nextLeftExponent]
    simp

/-- **The entry for the states `2`, `1`** of an arc which has the corner on its right. -/
theorem slnReverseCornerValue_next : slnReverseCornerValue w τ f a (2 : Fin 3) 1 =
    QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f (nextRightExponent a)) := by
  classical
  have h : climbingPaths (n := 3) 1 2 false = {Pi.single 1 1} := by
    ext p
    refine (mem_climbingPaths_iff (L := 1) (by norm_num)).trans ?_
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨i, h1, h2, rfl⟩
      obtain rfl : i = 1 := by omega
      rfl
    · rintro rfl
      exact ⟨1, by decide, by decide, rfl⟩
  rw [slnReverseCornerValue, if_pos (by decide)]
  refine ((congrArg (fun A : Finset (Fin 3 → Fin 3) => A.sum _) h).trans
    (Finset.sum_singleton _ _)).trans ?_
  refine congrArg (fun x => QuantumTorus.e w (τ.nForm 3) (triangleExponent τ f x))
    (funext fun b => ?_)
  have h1 : IsWestOfPath 1 2 (Pi.single 1 1) a b ↔ 1 + (b.1 a : ℕ) = 3 ∧ (b.1 (a + 2) : ℕ) < 1 :=
    isWestOfPath_single_iff (L := 1) (by norm_num)
  have h2 := coord_sum a b
  have h3 := (b.1 a).isLt
  have h4 := (b.1 (a + 2)).isLt
  have h5 := (b.1 (a + 1)).isLt
  rw [nextRightExponent, rightExponent, show ((1 : Fin 3) : ℕ) = 1 from rfl]
  refine (congrArg (· - (((3 : ℕ) : ℤ) - (b.1 a : ℤ)))
    (if_congr (or_congr Iff.rfl h1) rfl rfl)).trans ?_
  split_ifs <;> omega

/-- The highest exponent of a product of `m a` arcs which have the corner `a` on their left, `r a`
arcs which have it on their right, and `|s|` vertices, sinks for positive `s`. -/
def stackExponent (d : (Fin 3 → ℕ) × (Fin 3 → ℕ) × ℤ) (v : SmallVertex 3) : ℤ :=
  ∑ a, (d.1 a * leftExponent a v + d.2.1 a * rightExponent a v) +
    (d.2.2.toNat * (rightExponent 0 v + nextLeftExponent 1 v) +
      (-d.2.2).toNat * (leftExponent 0 v + nextRightExponent 1 v))

/-- **The exponent determines the numbers of arcs and vertices.** -/
theorem stackExponent_injective : Function.Injective stackExponent := by
  rintro ⟨m, r, s⟩ ⟨m', r', s'⟩ h
  have h1 := congrFun h ⟨![2, 1, 0], by decide⟩
  have h2 := congrFun h ⟨![2, 0, 1], by decide⟩
  have h3 := congrFun h ⟨![1, 2, 0], by decide⟩
  have h4 := congrFun h ⟨![0, 2, 1], by decide⟩
  have h5 := congrFun h ⟨![1, 0, 2], by decide⟩
  have h6 := congrFun h ⟨![0, 1, 2], by decide⟩
  have h7 := congrFun h ⟨![1, 1, 1], by decide⟩
  simp [stackExponent, leftExponent, rightExponent, nextLeftExponent, nextRightExponent,
    Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) ?_)
  · fin_cases a <;> simp <;> omega
  · fin_cases a <;> simp <;> omega
  · dsimp only
    omega

end FurtherTheorems.SLnInjective
