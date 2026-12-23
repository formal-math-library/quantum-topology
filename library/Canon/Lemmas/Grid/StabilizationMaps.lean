/-
The inclusion and the projection between the generators of a grid diagram and of its
stabilization.
-/
import Canon.Lemmas.Grid.StabilizationDefs
import Canon.Lemmas.Homology.MonomialDivision

/-!
# Stabilization: the inclusion and the projection of generators

Properties of the maps `Grid.Diagram.stabEmbed` (`s`) and `Grid.Diagram.stabProj` (`E`) between
the free modules on the generators `U^m x` of the grids of size `n` and `n + 1`, and of the spans
`Grid.pointSubmodule` (`I`) and `Grid.pointComplement` (`N`) of the generators whose state
contains, respectively misses, a lattice point:

* the module is the direct sum of `I` and `N`, and the variables preserve both;
* `s` maps into `I`, `E` kills `N`, and `E ∘ s = 1`;
* `s` and `E` intertwine the variable of an old column `i` with that of the column
  `p.succAbove i`, and `E` turns the variable of the new column `p` into that of the old column
  `q`;
* on `I`, the composition `s ∘ E` substitutes the variable of the column `p.succAbove q` for that
  of the new column `p`.
-/

namespace Grid

open MonomialGenerators

variable {n : ℕ} {k : Type*} [CommRing k]

/-- Every chain is the sum of a chain on the states through a lattice point and of a chain on
the states off it. -/
theorem exists_add_of_point (a b : Fin n) (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    ∃ i ∈ pointSubmodule k a b, ∃ m ∈ pointComplement k a b, z = i + m := by
  classical
  refine ⟨z.filter fun g => g.1 a = b, ?_, z.filter fun g => ¬ g.1 a = b, ?_,
    (Finsupp.filter_add_filter_not z _).symm⟩
  · rw [pointSubmodule, Finsupp.mem_supported]
    intro g hg
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
    exact hg.2
  · rw [pointComplement, Finsupp.mem_supported]
    intro g hg
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
    exact hg.2

/-- A chain on the states through a lattice point and on the states off it is zero. -/
theorem eq_zero_of_mem_point (a b : Fin n) (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hI : z ∈ pointSubmodule k a b) (hN : z ∈ pointComplement k a b) : z = 0 := by
  rw [pointSubmodule, Finsupp.mem_supported] at hI
  rw [pointComplement, Finsupp.mem_supported] at hN
  rw [← Finsupp.support_eq_empty]
  refine Finset.eq_empty_of_forall_notMem fun g hg => ?_
  exact hN (Finset.mem_coe.2 hg) (hI (Finset.mem_coe.2 hg))

/-- Multiplication by a variable preserves the span of the states through a lattice point. -/
theorem mulVar_mem_pointSubmodule (a b i : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hz : z ∈ pointSubmodule k a b) :
    mulVar k (Equiv.Perm (Fin n)) i z ∈ pointSubmodule k a b :=
  mulVar_mem_supported i {x : Equiv.Perm (Fin n) | x a = b} hz

/-- Multiplication by a variable preserves the span of the states off a lattice point. -/
theorem mulVar_mem_pointComplement (a b i : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hz : z ∈ pointComplement k a b) :
    mulVar k (Equiv.Perm (Fin n)) i z ∈ pointComplement k a b :=
  mulVar_mem_supported i {x : Equiv.Perm (Fin n) | x a ≠ b} hz

namespace Diagram

/-- The value of the projection on a generator whose state contains the point. -/
theorem stabProj_single_of_eq (p : Fin (n + 1)) (c j q : Fin n)
    (g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) (hg : g.1 c.succ = j.succ) (r : k) :
    stabProj k p c j q (Finsupp.single g r) =
      Finsupp.single (removePoint c.succ j.succ g.1,
        fun i => g.2 (p.succAbove i) + if i = q then g.2 p else 0) r := by
  rw [stabProj, Finsupp.linearCombination_single, if_pos hg, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- The value of the projection on a generator whose state misses the point. -/
theorem stabProj_single_of_ne (p : Fin (n + 1)) (c j q : Fin n)
    (g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) (hg : g.1 c.succ ≠ j.succ) (r : k) :
    stabProj k p c j q (Finsupp.single g r) = 0 := by
  rw [stabProj, Finsupp.linearCombination_single, if_neg hg, smul_zero]

/-- The inclusion maps into the span of the states through the inserted point. -/
theorem stabEmbed_mem_pointSubmodule (p : Fin (n + 1)) (c j : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    stabEmbed k p c j z ∈ pointSubmodule k c.succ j.succ := by
  classical
  rw [pointSubmodule, Finsupp.mem_supported]
  intro g' hg'
  rw [stabEmbed, Finsupp.lmapDomain_apply] at hg'
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg')
  exact insertPoint_apply_self c.succ j.succ g.1

/-- The projection kills the span of the states off the point. -/
theorem stabProj_eq_zero_of_mem_pointComplement (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : z ∈ pointComplement k c.succ j.succ) : stabProj k p c j q z = 0 := by
  rw [pointComplement, Finsupp.mem_supported] at hz
  rw [stabProj, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have h : g.1 c.succ ≠ j.succ := hz (Finset.mem_coe.2 hg)
  rw [if_neg h, smul_zero]

/-- The projection is a left inverse of the inclusion. -/
theorem stabProj_stabEmbed (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    stabProj k p c j q (stabEmbed k p c j z) = z := by
  have h : stabProj k p c j q ∘ₗ stabEmbed k p c j = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro g r
    rw [LinearMap.comp_apply, stabEmbed_single,
      stabProj_single_of_eq p c j q _ (insertPoint_apply_self c.succ j.succ g.1),
      LinearMap.id_apply]
    congr 1
    refine Prod.ext (removePoint_insertPoint c.succ j.succ g.1) (funext fun i => ?_)
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, ite_self, add_zero]
  exact LinearMap.congr_fun h z

/-- The inclusion turns the variable of the old column `i` into that of the column
`p.succAbove i`. -/
theorem stabEmbed_mulVar (p : Fin (n + 1)) (c j i : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    stabEmbed k p c j (mulVar k (Equiv.Perm (Fin n)) i z) =
      mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i) (stabEmbed k p c j z) := by
  have h : stabEmbed k p c j ∘ₗ mulVar k (Equiv.Perm (Fin n)) i =
      mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i) ∘ₗ stabEmbed k p c j := by
    apply Finsupp.lhom_ext
    intro g r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, stabEmbed_single,
      stabEmbed_single, mulVar_single]
    congr 2
    funext l
    rcases eq_or_ne l p with rfl | hl
    · simp
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hl
      simp [Pi.single_apply]
  exact LinearMap.congr_fun h z

/-- The projection turns the variable of the column `p.succAbove i` into that of the old column
`i`. -/
theorem stabProj_mulVar_succAbove (p : Fin (n + 1)) (c j q i : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    stabProj k p c j q (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i) z) =
      mulVar k (Equiv.Perm (Fin n)) i (stabProj k p c j q z) := by
  have h : stabProj k p c j q ∘ₗ mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove i) =
      mulVar k (Equiv.Perm (Fin n)) i ∘ₗ stabProj k p c j q := by
    apply Finsupp.lhom_ext
    intro g r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single]
    by_cases hg : g.1 c.succ = j.succ
    · rw [stabProj_single_of_eq p c j q (g.1, g.2 + Pi.single (p.succAbove i) 1) hg,
        stabProj_single_of_eq p c j q g hg, mulVar_single]
      congr 2
      funext l
      have hp : p ≠ p.succAbove i := (Fin.succAbove_ne p i).symm
      simp only [Pi.add_apply, Pi.single_apply, Fin.succAbove_right_inj, if_neg hp, add_zero]
      omega
    · rw [stabProj_single_of_ne p c j q (g.1, g.2 + Pi.single (p.succAbove i) 1) hg,
        stabProj_single_of_ne p c j q g hg, map_zero]
  exact LinearMap.congr_fun h z

/-- The projection turns the variable of the new column `p` into that of the old column `q`. -/
theorem stabProj_mulVar_new (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    stabProj k p c j q (mulVar k (Equiv.Perm (Fin (n + 1))) p z) =
      mulVar k (Equiv.Perm (Fin n)) q (stabProj k p c j q z) := by
  have h : stabProj k p c j q ∘ₗ mulVar k (Equiv.Perm (Fin (n + 1))) p =
      mulVar k (Equiv.Perm (Fin n)) q ∘ₗ stabProj k p c j q := by
    apply Finsupp.lhom_ext
    intro g r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single]
    by_cases hg : g.1 c.succ = j.succ
    · rw [stabProj_single_of_eq p c j q (g.1, g.2 + Pi.single p 1) hg,
        stabProj_single_of_eq p c j q g hg, mulVar_single]
      congr 2
      funext l
      simp only [Pi.add_apply, Pi.single_apply, Fin.succAbove_ne, if_false, if_true, add_zero]
      by_cases hl : l = q
      · simp only [if_pos hl]
        omega
      · simp only [if_neg hl, add_zero]
    · rw [stabProj_single_of_ne p c j q (g.1, g.2 + Pi.single p 1) hg,
        stabProj_single_of_ne p c j q g hg, map_zero]
  exact LinearMap.congr_fun h z

/-- On the states through the point, the inclusion of the projection substitutes the variable of
the column `p.succAbove q` for the variable of the new column `p`. -/
theorem stabEmbed_stabProj (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : z ∈ pointSubmodule k c.succ j.succ) :
    stabEmbed k p c j (stabProj k p c j q z) =
      substVar k (Equiv.Perm (Fin (n + 1))) p (p.succAbove q) z := by
  rw [pointSubmodule, Finsupp.mem_supported] at hz
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h : g.1 c.succ = j.succ := hz (Finset.mem_coe.2 hg)
  rw [stabProj_single_of_eq p c j q g h, stabEmbed_single, substVar_single]
  congr 1
  refine Prod.ext (insertPoint_removePoint c.succ j.succ g.1 h) (funext fun l => ?_)
  rcases eq_or_ne l p with rfl | hl
  · simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hl
    simp [Pi.single_apply]

end Diagram

end Grid
