import Canon.GroupTheory.MagnusExpansion
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Mathlib.GroupTheory.Nilpotent

/-!
# The Magnus expansion on the lower central series of a free group

The Magnus expansion of an element of the `k`-th term of the lower central series of a free group
is `1` plus terms of degree at least `k`, and its term of degree `k` is the noncommutative
polynomial of a Lie element of degree `k`
(`FreeGroup.exists_leadsIn_of_mem_lowerCentralSeries`). That Lie element is additive on
products and sends commutators to brackets.
-/

open GradedCompletion

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `m + n` of a product of a series that starts in degree `m` and one that
starts in degree `n` is the product of their terms of degrees `m` and `n`. -/
theorem component_add_mul_of_mem_degreeGE {m n : ℕ} {x y : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 m) (hy : y ∈ degreeGE 𝒜 n) :
    component 𝒜 (m + n) (x * y) = component 𝒜 m x * component 𝒜 n y := by
  rw [mem_degreeGE] at hx hy
  rw [component_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨p, q⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : p < m
    · rw [hx _ h, zero_mul]
    · have hq : q < n := by
        by_contra hq
        exact hne (Prod.ext (by dsimp only at hp ⊢; omega) (by dsimp only at hp ⊢; omega))
      rw [hy _ hq, mul_zero]
  · intro h
    exact absurd
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) h

/-- If `x` and `y` are `1` plus terms of degree at least `n`, so is `x * y`. -/
theorem sub_one_mul_mem_degreeGE {n : ℕ} {x y : GradedCompletion 𝒜}
    (hx : x - 1 ∈ degreeGE 𝒜 n) (hy : y - 1 ∈ degreeGE 𝒜 n) : x * y - 1 ∈ degreeGE 𝒜 n := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ hx hy)
    (degreeGE_antitone 𝒜 (Nat.le_add_right n n) (mul_mem_degreeGE hx hy))

/-- If `x` and `y` are `1` plus terms of degree at least `n`, with `n` positive, the term of
degree `n` of `x * y` is the sum of those of `x` and `y`. -/
theorem component_mul_of_sub_one_mem_degreeGE {n : ℕ} (hn : 0 < n) {x y : GradedCompletion 𝒜}
    (hx : x - 1 ∈ degreeGE 𝒜 n) (hy : y - 1 ∈ degreeGE 𝒜 n) :
    component 𝒜 n (x * y - 1) = component 𝒜 n (x - 1) + component 𝒜 n (y - 1) := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]; abel
  rw [e, map_add, map_add, mem_degreeGE.mp (mul_mem_degreeGE hx hy) n (by omega), add_zero]

/-- If `x` is `1` plus terms of degree at least `n`, so is a right inverse of `x`. -/
theorem sub_one_mem_degreeGE_of_mul_eq_one {n : ℕ} {x y : GradedCompletion 𝒜} (h : x * y = 1)
    (hx : x - 1 ∈ degreeGE 𝒜 n) : y - 1 ∈ degreeGE 𝒜 n := by
  have e : y - 1 = -((x - 1) * y) := by rw [sub_mul, h, one_mul, neg_sub]
  rw [e]
  have := mul_mem_degreeGE hx (show y ∈ degreeGE 𝒜 0 by simp)
  exact Submodule.neg_mem _ (by simpa using this)

/-- If `x` is `1` plus terms of degree at least `n`, with `n` positive, the term of degree `n`
of a right inverse of `x` is the opposite of that of `x`. -/
theorem component_of_mul_eq_one {n : ℕ} (hn : 0 < n) {x y : GradedCompletion 𝒜} (h : x * y = 1)
    (hx : x - 1 ∈ degreeGE 𝒜 n) :
    component 𝒜 n (y - 1) = -component 𝒜 n (x - 1) := by
  have hy := sub_one_mem_degreeGE_of_mul_eq_one h hx
  have e : (y - 1) = -(x - 1) - (x - 1) * (y - 1) := by
    rw [sub_mul, mul_sub, mul_sub, h, mul_one, one_mul, mul_one]; abel
  rw [e, map_sub, map_neg, mem_degreeGE.mp (mul_mem_degreeGE hx hy) n (by omega), sub_zero]

/-- The commutator `x * y * x⁻¹ * y⁻¹` minus `1` is the commutator of `x - 1` and `y - 1` times
`x⁻¹ * y⁻¹`. -/
theorem commutator_sub_one_eq {x y x' y' : GradedCompletion 𝒜} (hx : x * x' = 1)
    (hy : y * y' = 1) :
    x * y * x' * y' - 1 = ((x - 1) * (y - 1) - (y - 1) * (x - 1)) * (x' * y') := by
  have e : ((x - 1) * (y - 1) - (y - 1) * (x - 1)) = x * y - y * x := by
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one, one_mul,
      mul_one]
    abel
  rw [e, sub_mul, mul_assoc (x * y), mul_assoc y x, ← mul_assoc x x' y', hx, one_mul, hy,
    ← mul_assoc]

end GradedCompletion

namespace FreeGroup

open FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The Magnus expansion of `g` starts, after the constant term `1`, in degree `n`, and its
term of degree `n` is the image of the Lie element `ℓ` of bracket length `n`. -/
def LeadsIn (n : ℕ) (g : FreeGroup X) (ℓ : FreeLieAlgebra R X) : Prop :=
  ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 ∈
      degreeGE (FreeAlgebra.gradedPart R X) n ∧
    ℓ ∈ FreeLieAlgebra.gradedPart R X n ∧
    toFreeAlgebra R X ℓ = component (FreeAlgebra.gradedPart R X) n
      (((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart R X)) - 1)

variable {R X}

/-- The Magnus expansion of every element is `1` plus terms of positive degree. -/
theorem magnus_sub_one_mem_degreeGE_one (g : FreeGroup X) :
    ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 ∈
      degreeGE (FreeAlgebra.gradedPart R X) 1 := by
  have h := magnusAlg_mem_degreeGE_one R X (x := MonoidAlgebra.single g 1 - 1)
    (by rw [GroupAlgebra.mem_augSub]; simp [GroupAlgebra.aug_single])
  rwa [map_sub, _root_.map_one, magnusAlg_single, one_smul] at h

/-- The unit element leads with zero in every degree. -/
theorem leadsIn_one (n : ℕ) : LeadsIn R X n 1 0 := by
  refine ⟨?_, Submodule.zero_mem _, ?_⟩ <;> simp

/-- Leading Lie elements in a positive degree add up on products. -/
theorem LeadsIn.mul {n : ℕ} (hn : 0 < n) {g h : FreeGroup X} {ℓ ℓ' : FreeLieAlgebra R X}
    (hg : LeadsIn R X n g ℓ) (hh : LeadsIn R X n h ℓ') : LeadsIn R X n (g * h) (ℓ + ℓ') := by
  refine ⟨?_, Submodule.add_mem _ hg.2.1 hh.2.1, ?_⟩
  · rw [_root_.map_mul, Units.val_mul]
    exact sub_one_mul_mem_degreeGE hg.1 hh.1
  · rw [_root_.map_mul, Units.val_mul, component_mul_of_sub_one_mem_degreeGE hn hg.1 hh.1,
      map_add, hg.2.2, hh.2.2]

/-- The leading Lie element of an inverse, in a positive degree, is the opposite. -/
theorem LeadsIn.inv {n : ℕ} (hn : 0 < n) {g : FreeGroup X} {ℓ : FreeLieAlgebra R X}
    (hg : LeadsIn R X n g ℓ) : LeadsIn R X n g⁻¹ (-ℓ) := by
  have h1 : ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) * (magnus R X g⁻¹ :
        (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
    rw [← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Units.val_one]
  refine ⟨sub_one_mem_degreeGE_of_mul_eq_one h1 hg.1, Submodule.neg_mem _ hg.2.1, ?_⟩
  rw [component_of_mul_eq_one hn h1 hg.1, map_neg, hg.2.2]

/-- The commutator `g * h * g⁻¹ * h⁻¹` of elements that lead in degrees `p` and `q` leads in degree
`p + q`, with the bracket of their leading Lie elements. -/
theorem LeadsIn.commutator {p q : ℕ} {g h : FreeGroup X} {ℓ ℓ' : FreeLieAlgebra R X}
    (hg : LeadsIn R X p g ℓ) (hh : LeadsIn R X q h ℓ') :
    LeadsIn R X (p + q) (g * h * g⁻¹ * h⁻¹) ⁅ℓ, ℓ'⁆ := by
  have h1 : ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) * (magnus R X g⁻¹ :
        (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
    rw [← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Units.val_one]
  have h2 : ((magnus R X h : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) * (magnus R X h⁻¹ :
        (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 1 := by
    rw [← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Units.val_one]
  have e : ((magnus R X (g * h * g⁻¹ * h⁻¹) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 =
      (((magnus R X g).val - 1) * ((magnus R X h).val - 1) -
        ((magnus R X h).val - 1) * ((magnus R X g).val - 1)) *
          ((magnus R X g⁻¹).val * (magnus R X h⁻¹).val) := by
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, Units.val_mul, Units.val_mul,
      Units.val_mul]
    exact commutator_sub_one_eq h1 h2
  have hc : ((magnus R X g).val - 1) * ((magnus R X h).val - 1) -
      ((magnus R X h).val - 1) * ((magnus R X g).val - 1) ∈
        degreeGE (FreeAlgebra.gradedPart R X) (p + q) :=
    Submodule.sub_mem _ (mul_mem_degreeGE hg.1 hh.1)
      (by rw [add_comm]; exact mul_mem_degreeGE hh.1 hg.1)
  have h0 : component (FreeAlgebra.gradedPart R X) 0
      ((magnus R X g⁻¹).val * (magnus R X h⁻¹).val) = 1 := by
    have hg0 := mem_degreeGE.mp (magnus_sub_one_mem_degreeGE_one (R := R) g⁻¹) 0 Nat.one_pos
    have hh0 := mem_degreeGE.mp (magnus_sub_one_mem_degreeGE_one (R := R) h⁻¹) 0 Nat.one_pos
    rw [map_sub, component_zero_one, sub_eq_zero] at hg0 hh0
    rw [component_zero_mul, hg0, hh0, one_mul]
  refine ⟨?_, lie_mem_gradedPart hg.2.1 hh.2.1, ?_⟩
  · rw [e]
    have := mul_mem_degreeGE hc (show (magnus R X g⁻¹).val * (magnus R X h⁻¹).val ∈
      degreeGE (FreeAlgebra.gradedPart R X) 0 by simp)
    simpa using this
  · rw [e]
    have := component_add_mul_of_mem_degreeGE hc (show (magnus R X g⁻¹).val *
      (magnus R X h⁻¹).val ∈ degreeGE (FreeAlgebra.gradedPart R X) 0 by simp)
    rw [add_zero] at this
    rw [this, h0, mul_one, map_sub, component_add_mul_of_mem_degreeGE hg.1 hh.1,
      add_comm p q, component_add_mul_of_mem_degreeGE hh.1 hg.1, toFreeAlgebra_lie, hg.2.2,
      hh.2.2]

/-- A generator of the free group leads in degree one with the generator of the free Lie
algebra. -/
theorem leadsIn_of (x : X) : LeadsIn R X 1 (of x) (FreeLieAlgebra.of R x) := by
  refine ⟨magnus_sub_one_mem_degreeGE_one _, of_mem_gradedPart_one x, ?_⟩
  rw [magnus_of, add_sub_cancel_left, magnusVar, component_ofHomogeneous_self, toFreeAlgebra_of]

/-- The term of degree one of the Magnus expansion of every element is the polynomial of a Lie
element of degree one. -/
theorem exists_leadsIn_one (g : FreeGroup X) : ∃ ℓ, LeadsIn R X 1 g ℓ := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨0, leadsIn_one 1⟩
  | of x => exact ⟨_, leadsIn_of x⟩
  | inv_of x ih => obtain ⟨ℓ, hℓ⟩ := ih; exact ⟨_, hℓ.inv Nat.one_pos⟩
  | mul g h hg hh =>
    obtain ⟨ℓ, hℓ⟩ := hg
    obtain ⟨ℓ', hℓ'⟩ := hh
    exact ⟨_, hℓ.mul Nat.one_pos hℓ'⟩

/-- The Magnus expansion of an element of the term `F_{k+1}` of the lower central series of a
free group (index `k` in Mathlib) is `1` plus terms of degree at least `k + 1`, and its term of
degree `k + 1` is the noncommutative polynomial of a Lie element of degree `k + 1`. -/
theorem exists_leadsIn_of_mem_lowerCentralSeries (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    ∃ ℓ, LeadsIn R X (k + 1) g ℓ := by
  induction k generalizing g with
  | zero => exact exists_leadsIn_one g
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, -, rfl⟩ := hx
      obtain ⟨ℓ, hℓ⟩ := ih hp
      obtain ⟨ℓ', hℓ'⟩ := exists_leadsIn_one (R := R) q
      exact ⟨_, hℓ.commutator hℓ'⟩
    | one => exact ⟨0, leadsIn_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨ℓ, hℓ⟩ := hx
      obtain ⟨ℓ', hℓ'⟩ := hy
      exact ⟨_, hℓ.mul (Nat.succ_pos _) hℓ'⟩
    | inv x _ hx =>
      obtain ⟨ℓ, hℓ⟩ := hx
      exact ⟨_, hℓ.inv (Nat.succ_pos _)⟩

end FreeGroup
