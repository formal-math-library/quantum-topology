/-
The grid τ-invariant through the complex `Ĉ(G)` for the grid diagram of the unknot of grid
number two: the levels of the Alexander filtration with a cycle that is not a boundary modulo a
variable.
-/
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.TwoGrid
import Canon.Lemmas.Grid.UnknotTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The grid `τ`-invariant of the `2 × 2` diagram of the unknot through `Ĉ(G)`

The grid diagram `Grid.Diagram.unknotTwo` has two grid states, the identity `x` and the
transposition `y`.  Over the field with two elements its differential is `∂x = (U_0 + U_1) y`,
`∂y = 0`; the Alexander function is `-1` at `x` and `0` at `y`.

Let `i` be a column.  The state `y` is a chain of the level `0` of the Alexander filtration, it
is a cycle, and it is not a boundary modulo `U_i`, since the coefficient of `y` in a boundary has
no constant term.  In the level `-1` every chain is, modulo boundaries and multiples of `U_i`, a
multiple `a x` of `x`, and `a x` is a cycle modulo `U_i` only if `U_i` divides `a`.  So the
levels with a chain that is a cycle and not a boundary modulo `U_i` are the integers `k ≥ 0`
(`Grid.Diagram.hasHatCycle_unknotTwo_iff`), for both columns: the grid `τ`-invariant of this
diagram through `Ĉ(G)` is `0`.
-/

namespace Grid

namespace Diagram

/-- The differential of the grid complex of `Grid.Diagram.unknotTwo` over the field with two
elements, on a multiple of the identity state: the two empty rectangles leaving it are the cells
of the two `O`s, and both lead to the transposition. -/
theorem unknotTwo_differential_single_one (p : MvPolynomial (Fin 2) (ZMod 2)) :
    unknotTwo.differential (ZMod 2) (fun _ => 1) (Finsupp.single 1 p) =
      Finsupp.single (Equiv.swap 0 1) ((MvPolynomial.X 0 + MvPolynomial.X 1) * p) := by
  have c1 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (0, unknotTwo.O 0) = 1 := by decide
  have c2 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by decide
  have c3 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by decide
  have c4 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (1, unknotTwo.O 1) = 1 := by decide
  have t1 : (TwoGrid.rect 1 0 1 (by decide)).tgt = Equiv.swap 0 1 := by decide
  have t2 : (TwoGrid.rect 1 1 0 (by decide)).tgt = Equiv.swap 0 1 := by decide
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne 1), Fin.prod_univ_two, Fin.prod_univ_two, c1, c2, c3, c4,
    t1, t2, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
  congr 1
  simp
  ring

/-- The differential of the grid complex of `Grid.Diagram.unknotTwo` over the field with two
elements vanishes on the multiples of the transposition: the two empty rectangles leaving it
are the cells of the two `X`s, they lead to the identity state, and they cancel. -/
theorem unknotTwo_differential_single_swap (p : MvPolynomial (Fin 2) (ZMod 2)) :
    unknotTwo.differential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.swap 0 1) p) = 0 := by
  have c1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by
    decide
  have c2 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by
    decide
  have c3 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by
    decide
  have c4 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by
    decide
  have t1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).tgt = 1 := by decide
  have t2 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).tgt = 1 := by decide
  have h2 : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := by
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← map_one (MvPolynomial.C (σ := Fin 2) (R := ZMod 2)), ← map_add, this, map_zero]
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne (Equiv.swap 0 1)), Fin.prod_univ_two, Fin.prod_univ_two,
    c1, c2, c3, c4, t1, t2, ← Finsupp.single_add]
  simp [h2]

/-- Neither variable divides `U_0 + U_1`. -/
theorem not_X_dvd_X_zero_add_X_one (i : Fin 2) :
    ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) ∣ MvPolynomial.X 0 + MvPolynomial.X 1 := by
  intro h
  have h' := map_dvd (MvPolynomial.eval fun j : Fin 2 => if j = i then (0 : ZMod 2) else 1) h
  rw [MvPolynomial.eval_X, if_pos rfl, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X,
    zero_dvd_iff] at h'
  revert h'
  fin_cases i <;> decide

/-- A monomial that is not constant is a combination of `U_0 + U_1` and of the variable of any
column. -/
theorem exists_monomial_eq_add (i : Fin 2) (m : Fin 2 →₀ ℕ) (hm : 1 ≤ m 0 + m 1) :
    ∃ q q' : MvPolynomial (Fin 2) (ZMod 2),
      MvPolynomial.monomial m 1 = (MvPolynomial.X 0 + MvPolynomial.X 1) * q +
        MvPolynomial.X i * q' := by
  by_cases hi : m i = 0
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · have h1 : m 1 ≠ 0 := by omega
      obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : ZMod 2))).2 (Or.inr h1)
      exact ⟨q, -q, by rw [hq]; ring⟩
    · have h0 : m 0 ≠ 0 := by omega
      obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : ZMod 2))).2 (Or.inr h0)
      exact ⟨q, -q, by rw [hq]; ring⟩
  · obtain ⟨q', hq'⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : ZMod 2))).2 (Or.inr hi)
    exact ⟨0, q', by rw [hq', mul_zero, zero_add]⟩

/-- The coefficient of the transposition in a boundary `∂e` of the grid complex of
`Grid.Diagram.unknotTwo` is `U_0 + U_1` times the coefficient of the identity state in `e`. -/
theorem unknotTwo_differential_apply_swap
    (e : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    unknotTwo.differential (ZMod 2) (fun _ => 1) e (Equiv.swap 0 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * e 1 := by
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  induction e using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, mul_zero]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg, mul_add]
  | single x p =>
    rcases perm_fin_two x with rfl | rfl
    · rw [unknotTwo_differential_single_one, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [unknotTwo_differential_single_swap, Finsupp.zero_apply,
        Finsupp.single_eq_of_ne hne.symm, mul_zero]

/-- The coefficient of the transposition in a boundary of the grid complex of
`Grid.Diagram.unknotTwo` has no constant term. -/
theorem unknotTwo_constantCoeff_differential_swap
    (e : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    MvPolynomial.constantCoeff
      (unknotTwo.differential (ZMod 2) (fun _ => 1) e (Equiv.swap 0 1)) = 0 := by
  rw [unknotTwo_differential_apply_swap, map_mul, map_add, MvPolynomial.constantCoeff_X,
    MvPolynomial.constantCoeff_X, add_zero, zero_mul]

/-- For the grid diagram `Grid.Diagram.unknotTwo` and either column `i`, the transposition is a
chain of the level `0` of the Alexander filtration that is a cycle and not a boundary modulo
`U_i`. -/
theorem unknotTwo_hasHatCycle_zero (i : Fin 2) : unknotTwo.HasHatCycle i 0 := by
  refine ⟨Finsupp.single (Equiv.swap 0 1) 1, ?_, ⟨0, ?_⟩, fun e f hef => ?_⟩
  · refine Submodule.subset_span ⟨Equiv.swap 0 1, 0, fun comp => ?_, by simp⟩
    rw [unknotTwo_alexander_swap]
    simp
  · rw [unknotTwo_differential_single_swap, smul_zero]
  · have h := map_dvd MvPolynomial.constantCoeff
      (X_dvd_apply_of_eq_X_smul hef (Equiv.swap 0 1))
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, map_sub,
      unknotTwo_constantCoeff_differential_swap, MvPolynomial.constantCoeff_X, map_one, sub_zero,
      zero_dvd_iff] at h
    exact one_ne_zero h

/-- Every chain of the level `-1` of the Alexander filtration of the grid complex of
`Grid.Diagram.unknotTwo` is the sum of a boundary, a multiple of the identity state and a
multiple of the variable of the column `i`; here `N` is the submodule of these multiples. -/
theorem unknotTwo_alexanderFiltration_neg_one_le (i : Fin 2)
    {N : Submodule (MvPolynomial (Fin 2) (ZMod 2))
      (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2))}
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • e = c) :
    unknotTwo.alexanderFiltration (ZMod 2) (fun _ => ((-1 : ℤ) : ℚ)) ≤
      LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1) ⊔
        LinearMap.range (Finsupp.lsingle (1 : Equiv.Perm (Fin 2)) :
          MvPolynomial (Fin 2) (ZMod 2) →ₗ[MvPolynomial (Fin 2) (ZMod 2)]
            Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) ⊔
        N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, m, hm, rfl⟩
  rcases perm_fin_two x with rfl | rfl
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩)
  · have h1 := hm (unknotTwo.comp 0)
    rw [unknotTwo_alexander_swap, unknotTwo_columns, Fin.sum_univ_two] at h1
    have h2 : 1 ≤ m 0 + m 1 := by
      have h3 : ((1 : ℕ) : ℚ) ≤ ((m 0 + m 1 : ℕ) : ℚ) := by
        push_cast at h1 ⊢
        linarith
      exact_mod_cast h3
    obtain ⟨q, q', hq⟩ := exists_monomial_eq_add i m h2
    have h4 : (Finsupp.single (Equiv.swap 0 1) (MvPolynomial.monomial m 1) :
        Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) =
        unknotTwo.differential (ZMod 2) (fun _ => 1) (Finsupp.single 1 q) +
          Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X i * q') := by
      rw [unknotTwo_differential_single_one, ← Finsupp.single_add, hq]
    rw [h4]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩))
      (Submodule.mem_sup_right ((single_mem_iff_X_dvd hN).2 (dvd_mul_right _ _)))

/-- For the grid diagram `Grid.Diagram.unknotTwo` and either column `i`, every chain of the level
`-1` of the Alexander filtration that is a cycle modulo `U_i` is a boundary modulo `U_i`. -/
theorem unknotTwo_not_hasHatCycle_neg_one (i : Fin 2) : ¬ unknotTwo.HasHatCycle i (-1) := by
  obtain ⟨N, hN⟩ := exists_submodule_forall_mem_iff 2 i
  rw [unknotTwo.hasHatCycle_iff_mem hN]
  rintro ⟨c, hc, hdc, hce⟩
  obtain ⟨b, hb, f, hf, rfl⟩ :=
    Submodule.mem_sup.1 (unknotTwo_alexanderFiltration_neg_one_le i hN hc)
  obtain ⟨_, ⟨e, rfl⟩, _, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
  have hdd : unknotTwo.differential (ZMod 2) (fun _ => 1)
      (unknotTwo.differential (ZMod 2) (fun _ => 1) e) = 0 :=
    LinearMap.congr_fun (unknotTwo.differential_comp_differential_of_two_eq_zero (ZMod 2)
      (by decide) fun _ => 1) e
  have hdf : unknotTwo.differential (ZMod 2) (fun _ => 1) f ∈ N :=
    unknotTwo.le_comap_differential hN hf
  rw [map_add, map_add, hdd, zero_add, Finsupp.lsingle_apply,
    unknotTwo_differential_single_one] at hdc
  have h1 := (Submodule.add_mem_iff_left _ hdf).1 hdc
  rw [single_mem_iff_X_dvd hN, MvPolynomial.X_dvd_mul_iff] at h1
  have h2 := h1.resolve_left (not_X_dvd_X_zero_add_X_one i)
  refine hce e ?_
  rw [Finsupp.lsingle_apply, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem _ ((single_mem_iff_X_dvd hN).2 h2) hf

/-- **The levels of the `2 × 2` diagram of the unknot.**  For the grid diagram
`Grid.Diagram.unknotTwo` and either column `i`, the levels of the Alexander filtration with a
chain that is a cycle and not a boundary modulo `U_i` are the integers `k ≥ 0`. -/
theorem hasHatCycle_unknotTwo_iff (i : Fin 2) (k : ℤ) : unknotTwo.HasHatCycle i k ↔ 0 ≤ k :=
  hasHatCycle_iff_le (unknotTwo_hasHatCycle_zero i) (unknotTwo_not_hasHatCycle_neg_one i)
    (by decide) k

end Diagram

end Grid
