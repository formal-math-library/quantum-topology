/-
Exponent sums in a free group and the lower central series.
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Exponent sums in a free group

The exponent sum of a letter in a word of a free group, written with Mathlib's `FreeGroup.sum`
and `FreeGroup.map`: it is the value of the homomorphism to the integers that sends the letter to
`1` and the other letters to `0`; it vanishes on the commutator subgroup and on the later terms
of the lower central series; and a word in finitely many letters all of whose exponent sums
vanish lies in the commutator subgroup. Also: homomorphisms respect the lower central series.
-/

noncomputable section

/-- The image of a term of the lower central series of a group under a homomorphism lies in the
same term of the lower central series of the target. -/
theorem Subgroup.map_top_lowerCentralSeries_le {G K : Type*} [Group G] [Group K] (f : G →* K)
    (n : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries n).map f ≤
      (⊤ : Subgroup K).lowerCentralSeries n := by
  induction n with
  | zero => exact le_top
  | succ d hd =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_commutator]
    exact Subgroup.commutator_mono hd le_top

/-- The homomorphism from a free group to the integers with given values on the letters is the
sum of the values of the letters of a word, counted with their signs. -/
theorem FreeGroup.lift_ofAdd_eq {α : Type*} (f : α → ℤ) (w : FreeGroup α) :
    FreeGroup.lift (fun i => Multiplicative.ofAdd (f i)) w =
      Multiplicative.ofAdd (FreeGroup.sum (FreeGroup.map f w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp
  | inv_of x ih => simp
  | mul x y hx hy => simp [hx, hy]

/-- The sum of the values of the letters vanishes on the second term of the lower central series
of a free group, and on all later terms. -/
theorem FreeGroup.sum_map_eq_zero_of_mem_lowerCentralSeries {α : Type*} (f : α → ℤ) {k : ℕ}
    {u : FreeGroup α} (hu : u ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries (k + 1)) :
    FreeGroup.sum (FreeGroup.map f u) = 0 := by
  have h1 : u ∈ commutator (FreeGroup α) := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_add_left 1 k) hu
  have h2 := Abelianization.commutator_subset_ker
    (FreeGroup.lift fun i => Multiplicative.ofAdd (f i)) h1
  rw [MonoidHom.mem_ker, FreeGroup.lift_ofAdd_eq] at h2
  exact h2

/-- A word of a free group on finitely many letters in which every letter has exponent sum zero
lies in the commutator subgroup. -/
theorem FreeGroup.mem_commutator_of_sum_map_eq_zero {n : ℕ} {w : FreeGroup (Fin n)}
    (h : ∀ l : Fin n, FreeGroup.sum (FreeGroup.map (fun i => if i = l then (1 : ℤ) else 0) w) = 0) :
    w ∈ commutator (FreeGroup (Fin n)) := by
  let ψ : FreeGroup (Fin n) →* Abelianization (FreeGroup (Fin n)) :=
    { toFun := fun w => ∏ l : Fin n, Abelianization.of (FreeGroup.of l) ^
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0)) w).toAdd
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [MonoidHom.map_mul, toAdd_mul, zpow_add] }
  have hψ : ψ = Abelianization.of := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    show ∏ l : Fin n, Abelianization.of (FreeGroup.of l) ^
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0))
          (FreeGroup.of a)).toAdd = _
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have h1 : Abelianization.of w = 1 := by
    rw [← hψ]
    show ∏ l : Fin n, Abelianization.of (FreeGroup.of l) ^
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0)) w).toAdd = 1
    refine Finset.prod_eq_one fun l _ => ?_
    rw [FreeGroup.lift_ofAdd_eq, h l]
    simp
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact h1

/-- A word in one letter with exponent sum zero is trivial: every element of the free group on
one letter is a power of the letter. -/
theorem FreeGroup.eq_one_of_sum_map_eq_zero_of_unique {w : FreeGroup (Fin 1)}
    (h : FreeGroup.sum (FreeGroup.map (fun _ => (1 : ℤ)) w) = 0) : w = 1 := by
  have key : ∀ w : FreeGroup (Fin 1), w = FreeGroup.of 0 ^
      FreeGroup.sum (FreeGroup.map (fun _ => (1 : ℤ)) w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x => simp [Subsingleton.elim x 0]
    | inv_of x ih => simp [Subsingleton.elim x 0]
    | mul x y hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← zpow_add]
      simp
  rw [key w, h, zpow_zero]

end
