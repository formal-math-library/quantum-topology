import Canon.Lemmas.KazhdanWenzl.PowerTower
import Canon.Lemmas.KazhdanWenzl.Relation
import Mathlib.Data.ENat.Basic

/-!
# Ladders of direct summands of the tensor powers

A ladder for an object `X` of a linear monoidal category is a sequence of objects `L j`, each
a direct summand of `L (j - 1) ⊗ X`, with `L 0` the unit object, such that `L j ⊗ X` is the
direct sum of `L (j + 1)` and one further object `H j` with scalar endomorphisms. The ladder
may stop at a level `M`: then `L M ⊗ X` is `H M` alone. In a category with the fusion rules of
`SL_n` the exterior powers of the vector object form a ladder that stops at `M = n`, and its
symmetric powers form a ladder that never stops.

A ladder gives idempotents `z j = proj j ≫ incl j` of the tensor powers `lpow X j`, and
`z j ▷ X = z (j + 1) + p j` with an idempotent `p j` that cuts the endomorphisms of
`lpow X (j + 1)` down to its multiples. If the idempotent `e` of `X ⊗ X` with
`lastTwo e (𝟙_ C) = z 2`, placed on the last two factors of `lpow X (j + 2)`, absorbs
`z (j + 2)` for every `j`, these idempotents form a chain in the tower of the tensor powers
(`KazhdanWenzl.Ladder.chain`), to which the recursion of
`Canon/Lemmas/KazhdanWenzl/TowerRecursion.lean` applies.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

/-- A ladder of direct summands for an object `X`, up to the level `M` (which may be `⊤`):
objects `L j` and `H j`, with `L 0` the unit object, `L 0 ⊗ X ≅ L 1`, for `1 ≤ j < M` the object
`L j ⊗ X` is the direct sum of `L (j + 1)` and `H j`, and `L M ⊗ X` is `H M`. All the objects
are nonzero and the `H j` have scalar endomorphisms. Beyond the level `M` nothing is asked. -/
structure Ladder (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (X : C) (M : ℕ∞) where
  /-- The objects of the ladder. -/
  L : ℕ → C
  /-- The complements. -/
  H : ℕ → C
  /-- The object of level `0` is the unit object. -/
  unitIso : L 0 ≅ 𝟙_ C
  /-- The inclusion of the next object. -/
  a : ∀ j, L (j + 1) ⟶ L j ⊗ X
  /-- The projection onto the next object. -/
  b : ∀ j, L j ⊗ X ⟶ L (j + 1)
  /-- The inclusion of the complement. -/
  a' : ∀ j, H j ⟶ L j ⊗ X
  /-- The projection onto the complement. -/
  b' : ∀ j, L j ⊗ X ⟶ H j
  a_b : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) ≤ M → a j ≫ b j = 𝟙 (L (j + 1))
  a'_b' : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ M → a' j ≫ b' j = 𝟙 (H j)
  sum_zero : b 0 ≫ a 0 = 𝟙 (L 0 ⊗ X)
  sum : ∀ j : ℕ, 1 ≤ j → ((j + 1 : ℕ) : ℕ∞) ≤ M → b j ≫ a j + b' j ≫ a' j = 𝟙 (L j ⊗ X)
  top : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) = M → b' j ≫ a' j = 𝟙 (L j ⊗ X)
  scalar : ∀ (j : ℕ) (f : H j ⟶ H j), ∃ c : k, f = c • 𝟙 (H j)
  L_ne_zero : ∀ j : ℕ, 𝟙 (L j) ≠ 0
  H_ne_zero : ∀ j : ℕ, 𝟙 (H j) ≠ 0

namespace Ladder

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {M : ℕ∞}

/-- The inclusion of the `j`-th object of a ladder into the `j`-th tensor power. -/
def incl (Λ : Ladder k X M) : ∀ j, Λ.L j ⟶ lpow X j
  | 0 => Λ.unitIso.hom
  | j + 1 => Λ.a j ≫ incl Λ j ▷ X

/-- The projection of the `j`-th tensor power onto the `j`-th object of a ladder. -/
def proj (Λ : Ladder k X M) : ∀ j, lpow X j ⟶ Λ.L j
  | 0 => Λ.unitIso.inv
  | j + 1 => proj Λ j ▷ X ≫ Λ.b j

/-- The inclusion of the next level. -/
theorem incl_succ (Λ : Ladder k X M) (j : ℕ) : Λ.incl (j + 1) = Λ.a j ≫ Λ.incl j ▷ X :=
  rfl

/-- The projection of the next level. -/
theorem proj_succ (Λ : Ladder k X M) (j : ℕ) : Λ.proj (j + 1) = Λ.proj j ▷ X ≫ Λ.b j :=
  rfl

/-- Up to the level `M` the inclusion is a section of the projection. -/
theorem incl_proj (Λ : Ladder k X M) : ∀ j : ℕ, (j : ℕ∞) ≤ M → Λ.incl j ≫ Λ.proj j = 𝟙 (Λ.L j)
  | 0, _ => Λ.unitIso.hom_inv_id
  | j + 1, hj => by
    have hj' : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj
    rw [incl_succ, proj_succ, Category.assoc, ← Category.assoc (Λ.incl j ▷ X),
      ← comp_whiskerRight, incl_proj Λ j hj', id_whiskerRight, Category.id_comp, Λ.a_b j hj]

open Classical in
/-- The idempotent of the `j`-th tensor power with image the `j`-th object of the ladder; zero
beyond the level `M`. -/
noncomputable def z (Λ : Ladder k X M) (j : ℕ) : lpow X j ⟶ lpow X j :=
  if (j : ℕ∞) ≤ M then Λ.proj j ≫ Λ.incl j else 0

/-- Up to the level `M`, `z j = proj j ≫ incl j`. -/
theorem z_of_le (Λ : Ladder k X M) {j : ℕ} (hj : (j : ℕ∞) ≤ M) :
    Λ.z j = Λ.proj j ≫ Λ.incl j :=
  if_pos hj

/-- Beyond the level `M`, `z j = 0`. -/
theorem z_of_not_le (Λ : Ladder k X M) {j : ℕ} (hj : ¬ (j : ℕ∞) ≤ M) : Λ.z j = 0 :=
  if_neg hj

/-- The `z j` are idempotent. -/
theorem z_comp_z (Λ : Ladder k X M) (j : ℕ) : Λ.z j ≫ Λ.z j = Λ.z j := by
  by_cases hj : (j : ℕ∞) ≤ M
  · rw [z_of_le Λ hj, Category.assoc, ← Category.assoc (Λ.incl j), Λ.incl_proj j hj,
      Category.id_comp]
  · rw [z_of_not_le Λ hj, Limits.zero_comp]

/-- Up to the level `M` the `z j` are not zero. -/
theorem z_ne_zero (Λ : Ladder k X M) {j : ℕ} (hj : (j : ℕ∞) ≤ M) : Λ.z j ≠ 0 := by
  intro h
  apply Λ.L_ne_zero j
  have : 𝟙 (Λ.L j) = Λ.incl j ≫ (Λ.proj j ≫ Λ.incl j) ≫ Λ.proj j := by
    rw [Category.assoc, ← Category.assoc (Λ.incl j) (Λ.proj j), Λ.incl_proj j hj,
      Category.id_comp]
  rw [this, ← z_of_le Λ hj, h, Limits.zero_comp, Limits.comp_zero]

/-- The idempotent `z 1` is the identity. -/
theorem z_one (Λ : Ladder k X M) (hM : 1 ≤ M) : Λ.z 1 = 𝟙 (lpow X 1) := by
  rw [z_of_le Λ (by exact_mod_cast hM)]
  change (Λ.unitIso.inv ▷ X ≫ Λ.b 0) ≫ Λ.a 0 ≫ Λ.unitIso.hom ▷ X = 𝟙 (𝟙_ C ⊗ X)
  rw [Category.assoc, ← Category.assoc (Λ.b 0), Λ.sum_zero, Category.id_comp,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

/-- The idempotent of `lpow X (j + 1)` with image the complement `H j`. -/
def p (Λ : Ladder k X M) (j : ℕ) : lpow X (j + 1) ⟶ lpow X (j + 1) :=
  (Λ.proj j ▷ X ≫ Λ.b' j) ≫ (Λ.a' j ≫ Λ.incl j ▷ X)

/-- The inclusion of the complement `H j` into `lpow X (j + 1)` is a section of the
projection. -/
theorem incl_proj' (Λ : Ladder k X M) {j : ℕ} (hj1 : 1 ≤ j) (hj : (j : ℕ∞) ≤ M) :
    (Λ.a' j ≫ Λ.incl j ▷ X) ≫ (Λ.proj j ▷ X ≫ Λ.b' j) = 𝟙 (Λ.H j) := by
  rw [Category.assoc, ← Category.assoc (Λ.incl j ▷ X), ← comp_whiskerRight, Λ.incl_proj j hj,
    id_whiskerRight, Category.id_comp, Λ.a'_b' j hj1 hj]

/-- Up to the level `M` the idempotents `p j` are not zero. -/
theorem p_ne_zero (Λ : Ladder k X M) {j : ℕ} (hj1 : 1 ≤ j) (hj : (j : ℕ∞) ≤ M) : Λ.p j ≠ 0 := by
  intro h
  apply Λ.H_ne_zero j
  have h1 := Λ.incl_proj' hj1 hj
  have : 𝟙 (Λ.H j) = (Λ.a' j ≫ Λ.incl j ▷ X) ≫ Λ.p j ≫ (Λ.proj j ▷ X ≫ Λ.b' j) := by
    calc 𝟙 (Λ.H j) = 𝟙 (Λ.H j) ≫ 𝟙 (Λ.H j) := (Category.id_comp _).symm
      _ = ((Λ.a' j ≫ Λ.incl j ▷ X) ≫ (Λ.proj j ▷ X ≫ Λ.b' j)) ≫
          ((Λ.a' j ≫ Λ.incl j ▷ X) ≫ (Λ.proj j ▷ X ≫ Λ.b' j)) := by rw [h1]
      _ = _ := by
          rw [p]
          simp only [Category.assoc]
  rw [this, h, Limits.zero_comp, Limits.comp_zero]

/-- The idempotent `p j` cuts the endomorphisms of `lpow X (j + 1)` down to its multiples. -/
theorem p_comp_comp_p (Λ : Ladder k X M) (j : ℕ) (g : lpow X (j + 1) ⟶ lpow X (j + 1)) :
    ∃ c : k, Λ.p j ≫ g ≫ Λ.p j = c • Λ.p j :=
  exists_smul_of_split (Λ.scalar j) g

/-- For `1 ≤ j ≤ M` the idempotent `z j ▷ X` is the sum of `z (j + 1)` and `p j`. -/
theorem z_whiskerRight (Λ : Ladder k X M) {j : ℕ} (hj1 : 1 ≤ j) (hj : (j : ℕ∞) ≤ M) :
    Λ.z j ▷ X = Λ.z (j + 1) + Λ.p j := by
  rw [z_of_le Λ hj]
  by_cases hj' : ((j + 1 : ℕ) : ℕ∞) ≤ M
  · rw [z_of_le Λ hj', proj_succ, incl_succ, p]
    have h := Λ.sum j hj1 hj'
    calc (Λ.proj j ≫ Λ.incl j) ▷ X = Λ.proj j ▷ X ≫ 𝟙 (Λ.L j ⊗ X) ≫ Λ.incl j ▷ X := by
          rw [Category.id_comp, comp_whiskerRight]
      _ = _ := by
          rw [← h]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  · rw [z_of_not_le Λ hj', zero_add, p]
    have hM : (j : ℕ∞) = M := by
      refine le_antisymm hj ?_
      by_contra hlt
      exact hj' (Order.add_one_le_of_lt (lt_of_not_ge hlt))
    have h := Λ.top j hj1 hM
    calc (Λ.proj j ≫ Λ.incl j) ▷ X = Λ.proj j ▷ X ≫ 𝟙 (Λ.L j ⊗ X) ≫ Λ.incl j ▷ X := by
          rw [Category.id_comp, comp_whiskerRight]
      _ = _ := by
          rw [← h]
          simp only [Category.assoc]

/-- The idempotents `p j` and `z (j + 1)` are orthogonal. -/
theorem p_comp_z (Λ : Ladder k X M) {j : ℕ} (hj1 : 1 ≤ j) :
    Λ.p j ≫ Λ.z (j + 1) = 0 ∧ Λ.z (j + 1) ≫ Λ.p j = 0 := by
  by_cases hj' : ((j + 1 : ℕ) : ℕ∞) ≤ M
  · have hj : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj'
    have hab := Λ.a_b j hj'
    have hab' := Λ.a'_b' j hj1 hj
    have hsum := Λ.sum j hj1 hj'
    have h1 : Λ.a' j ≫ Λ.b j = 0 := by
      have e1 : (Λ.a' j ≫ Λ.b j) ≫ Λ.a j = 0 := by
        have : Λ.a' j ≫ (Λ.b j ≫ Λ.a j + Λ.b' j ≫ Λ.a' j) = Λ.a' j := by
          rw [hsum, Category.comp_id]
        rw [Preadditive.comp_add, ← Category.assoc (Λ.a' j) (Λ.b' j), hab', Category.id_comp]
          at this
        rw [Category.assoc]
        exact add_eq_right.mp this
      calc Λ.a' j ≫ Λ.b j = ((Λ.a' j ≫ Λ.b j) ≫ Λ.a j) ≫ Λ.b j := by
            rw [Category.assoc, Category.assoc, hab, Category.comp_id]
        _ = 0 := by rw [e1, Limits.zero_comp]
    have h2 : Λ.a j ≫ Λ.b' j = 0 := by
      have e1 : (Λ.a j ≫ Λ.b' j) ≫ Λ.a' j = 0 := by
        have : Λ.a j ≫ (Λ.b j ≫ Λ.a j + Λ.b' j ≫ Λ.a' j) = Λ.a j := by
          rw [hsum, Category.comp_id]
        rw [Preadditive.comp_add, ← Category.assoc (Λ.a j) (Λ.b j), hab, Category.id_comp]
          at this
        rw [Category.assoc]
        exact add_eq_left.mp this
      calc Λ.a j ≫ Λ.b' j = ((Λ.a j ≫ Λ.b' j) ≫ Λ.a' j) ≫ Λ.b' j := by
            rw [Category.assoc, Category.assoc, hab', Category.comp_id]
        _ = 0 := by rw [e1, Limits.zero_comp]
    have hw : Λ.incl j ▷ X ≫ Λ.proj j ▷ X = 𝟙 (Λ.L j ⊗ X) := by
      rw [← comp_whiskerRight, Λ.incl_proj j hj, id_whiskerRight]
    rw [z_of_le Λ hj', proj_succ, incl_succ, p]
    constructor
    · have : ((Λ.proj j ▷ X ≫ Λ.b' j) ≫ Λ.a' j ≫ Λ.incl j ▷ X) ≫
          (Λ.proj j ▷ X ≫ Λ.b j) ≫ Λ.a j ≫ Λ.incl j ▷ X =
          (Λ.proj j ▷ X ≫ Λ.b' j) ≫ (Λ.a' j ≫ (Λ.incl j ▷ X ≫ Λ.proj j ▷ X) ≫ Λ.b j) ≫
            Λ.a j ≫ Λ.incl j ▷ X := by
        simp only [Category.assoc]
      rw [this, hw, Category.id_comp, h1, Limits.zero_comp, Limits.comp_zero]
    · have : ((Λ.proj j ▷ X ≫ Λ.b j) ≫ Λ.a j ≫ Λ.incl j ▷ X) ≫
          (Λ.proj j ▷ X ≫ Λ.b' j) ≫ Λ.a' j ≫ Λ.incl j ▷ X =
          (Λ.proj j ▷ X ≫ Λ.b j) ≫ (Λ.a j ≫ (Λ.incl j ▷ X ≫ Λ.proj j ▷ X) ≫ Λ.b' j) ≫
            Λ.a' j ≫ Λ.incl j ▷ X := by
        simp only [Category.assoc]
      rw [this, hw, Category.id_comp, h2, Limits.zero_comp, Limits.comp_zero]
  · rw [z_of_not_le Λ hj', Limits.comp_zero, Limits.zero_comp]
    exact ⟨rfl, rfl⟩

/-- The idempotent `z (j + 1)` lies below `z j ▷ X`. -/
theorem z_succ_le (Λ : Ladder k X M) (j : ℕ) :
    Λ.z j ▷ X ≫ Λ.z (j + 1) = Λ.z (j + 1) ∧ Λ.z (j + 1) ≫ Λ.z j ▷ X = Λ.z (j + 1) := by
  by_cases hj' : ((j + 1 : ℕ) : ℕ∞) ≤ M
  · have hj : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj'
    have hw : Λ.incl j ▷ X ≫ Λ.proj j ▷ X = 𝟙 (Λ.L j ⊗ X) := by
      rw [← comp_whiskerRight, Λ.incl_proj j hj, id_whiskerRight]
    rw [z_of_le Λ hj', z_of_le Λ hj, proj_succ, incl_succ, comp_whiskerRight]
    constructor
    · have : (Λ.proj j ▷ X ≫ Λ.incl j ▷ X) ≫ (Λ.proj j ▷ X ≫ Λ.b j) ≫ Λ.a j ≫ Λ.incl j ▷ X =
          Λ.proj j ▷ X ≫ (Λ.incl j ▷ X ≫ Λ.proj j ▷ X) ≫ Λ.b j ≫ Λ.a j ≫ Λ.incl j ▷ X := by
        simp only [Category.assoc]
      rw [this, hw, Category.id_comp, Category.assoc]
    · have : ((Λ.proj j ▷ X ≫ Λ.b j) ≫ Λ.a j ≫ Λ.incl j ▷ X) ≫ Λ.proj j ▷ X ≫ Λ.incl j ▷ X =
          Λ.proj j ▷ X ≫ Λ.b j ≫ Λ.a j ≫ (Λ.incl j ▷ X ≫ Λ.proj j ▷ X) ≫ Λ.incl j ▷ X := by
        simp only [Category.assoc]
      rw [this, hw, Category.id_comp, Category.assoc]
  · rw [z_of_not_le Λ hj', Limits.comp_zero, Limits.zero_comp]
    exact ⟨rfl, rfl⟩

section Chain

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The scalar of the compression of `e`, on the last two factors of `lpow X (j + 2)`, to the
idempotent `p (j + 1)`. -/
noncomputable def s (Λ : Ladder k X M) (e : X ⊗ X ⟶ X ⊗ X) (j : ℕ) : k :=
  Classical.choose (Λ.p_comp_comp_p (j + 1) (lastTwo e (lpow X j)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The defining property of the scalar `s`. -/
theorem p_comp_lastTwo_comp_p (Λ : Ladder k X M) (e : X ⊗ X ⟶ X ⊗ X) (j : ℕ) :
    Λ.p (j + 1) ≫ lastTwo e (lpow X j) ≫ Λ.p (j + 1) = Λ.s e j • Λ.p (j + 1) :=
  Classical.choose_spec (Λ.p_comp_comp_p (j + 1) (lastTwo e (lpow X j)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The corner relation.** If `e` on the last two factors absorbs `z (j + 2)`, then the
compression of `e` to `z (j + 1) ▷ X` is `s (z (j + 1) ▷ X) + (1 - s) z (j + 2)`. -/
theorem corner (Λ : Ladder k X M) (e : X ⊗ X ⟶ X ⊗ X) {j : ℕ}
    (hle : lastTwo e (lpow X j) ≫ Λ.z (j + 2) = Λ.z (j + 2) ∧
      Λ.z (j + 2) ≫ lastTwo e (lpow X j) = Λ.z (j + 2))
    (hj : ((j + 1 : ℕ) : ℕ∞) ≤ M) :
    Λ.z (j + 1) ▷ X ≫ lastTwo e (lpow X j) ≫ Λ.z (j + 1) ▷ X =
      Λ.s e j • Λ.z (j + 1) ▷ X + (1 - Λ.s e j) • Λ.z (j + 2) := by
  have hw := Λ.z_whiskerRight (Nat.succ_le_succ (Nat.zero_le j)) hj
  obtain ⟨hpz, hzp⟩ := Λ.p_comp_z (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j))
  have hs := Λ.p_comp_lastTwo_comp_p e j
  have hzz := Λ.z_comp_z (j + 2)
  obtain ⟨h1, h2⟩ := hle
  have e1 : Λ.z (j + 2) ≫ lastTwo e (lpow X j) ≫ Λ.z (j + 2) = Λ.z (j + 2) := by
    rw [h1, hzz]
  have e2 : Λ.z (j + 2) ≫ lastTwo e (lpow X j) ≫ Λ.p (j + 1) = 0 := by
    rw [← Category.assoc, h2, hzp]
  have e3 : Λ.p (j + 1) ≫ lastTwo e (lpow X j) ≫ Λ.z (j + 2) = 0 := by
    rw [h1, hpz]
  rw [hw]
  simp only [Preadditive.add_comp, Preadditive.comp_add]
  rw [e1, e2, e3, hs]
  module

/-- **The chain of a ladder.** Let `T` be a tower on the endomorphism algebras of the tensor
powers of `X` whose inclusions are `x ↦ x ▷ X` and whose idempotents are `e` on the last two
factors, where `e` on `lpow X 2` is the idempotent `z 2` of the ladder and `e` on the last two
factors of `lpow X (j + 2)` absorbs `z (j + 2)` for every `j`. Then the idempotents of the
ladder form a chain of `T` of every length `N ≤ M`, with the scalars `s`. -/
noncomputable def chain (Λ : Ladder k X M) (T : Tower k (fun m => End (lpow X m)))
    (e : X ⊗ X ⟶ X ⊗ X)
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo e (lpow X m)) (hz2 : lastTwo e (lpow X 0) = Λ.z 2)
    (hle : ∀ j, lastTwo e (lpow X j) ≫ Λ.z (j + 2) = Λ.z (j + 2) ∧
      Λ.z (j + 2) ≫ lastTwo e (lpow X j) = Λ.z (j + 2))
    (hM : 1 ≤ M) (N : ℕ) (hN : (N : ℕ∞) ≤ M) : T.Chain N where
  z := Λ.z
  s := Λ.s e
  z_one := Λ.z_one hM
  z_two := by
    rw [hTe]
    exact hz2.symm
  e_ne_one := by
    rw [hTe, hz2]
    intro h
    have hw := Λ.z_whiskerRight (j := 1) le_rfl (by exact_mod_cast hM)
    rw [Λ.z_one hM, id_whiskerRight] at hw
    have h' : Λ.z (1 + 1) = 𝟙 (lpow X 1 ⊗ X) := h
    rw [h', left_eq_add] at hw
    exact Λ.p_ne_zero le_rfl (by exact_mod_cast hM) hw
  idem j := Λ.z_comp_z j
  le_ι j := by
    rw [hι]
    exact ⟨(Λ.z_succ_le j).1, (Λ.z_succ_le j).2⟩
  le_e j := by
    rw [hTe]
    exact ⟨(hle j).1, (hle j).2⟩
  corner j hj := by
    rw [hι, hTe]
    have h := Λ.corner e (hle j)
      (le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hN)
    simpa only [End.mul_def, Category.assoc, whiskerRightAlgHom_apply] using h
  ne_zero j _ hjN := Λ.z_ne_zero (le_trans (by exact_mod_cast hjN) hN)
  ι_ne j hj := by
    rw [hι]
    intro h
    have hjM : ((j + 1 + 1 : ℕ) : ℕ∞) ≤ M :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hN
    have hw := Λ.z_whiskerRight (j := j + 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) hjM
    have h' : Λ.z (j + 1 + 1) ▷ X = Λ.z (j + 1 + 1 + 1) := h
    rw [h', left_eq_add] at hw
    exact Λ.p_ne_zero (Nat.succ_le_succ (Nat.zero_le _)) hjM hw

end Chain

end Ladder

end KazhdanWenzl
