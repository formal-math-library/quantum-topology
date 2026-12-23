/-
The tessellation of hyperbolic 3-space by regular ideal tetrahedra, as the chambers of a Coxeter
group.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Tiles

/-!
# The Coxeter group of a regular ideal tetrahedron

The reflections in the sides of a regular ideal tetrahedron generate a Coxeter group, any two sides
making the angle `π / 3`. In the coordinates of the four null vectors at the vertices it acts by the
contragredient of the canonical representation, the tetrahedron is the closed chamber, and the
future lies inside the Tits cone.

## Main definitions

* `FurtherNotions.RegularGluing.bonds`: the Coxeter matrix.
* `FurtherNotions.RegularGluing.chamberMap`: the action in coordinates.

## Main results

* `FurtherNotions.RegularGluing.exists_nonneg`: the chambers cover the future.
* `FurtherNotions.RegularGluing.form_chamberMap`, `FurtherNotions.RegularGluing.sum_chamberMap_pos`
-/

noncomputable section

open FurtherTheorems.FigureEight (form act cross)

namespace FurtherNotions.RegularGluing

/-- The Coxeter matrix: any two of the four reflections generate a group of order `6`. -/
def bonds : CoxeterMatrix (Fin 4) where
  M := Matrix.of fun i j => if i = j then 1 else 3
  isSymm := by
    ext i j
    simp [eq_comm]
  diagonal := by simp
  off_diagonal i j h := by simp [h]

/-- The action of the group in the coordinates at the vertices. -/
abbrev chamberMap : bonds.Group →* Module.End ℝ (Fin 4 → ℝ) :=
  bonds.dualTitsRepresentation

/-- The reflection in a side. -/
theorem chamberMap_simple (i : Fin 4) (x : Fin 4 → ℝ) (j : Fin 4) :
    chamberMap (bonds.simple i) x j = if j = i then -x i else x j + x i := by
  rw [chamberMap, bonds.dualTitsRepresentation_simple_apply', CoxeterMatrix.geometricCartanMatrix]
  split_ifs with h
  · subst h
    simp
    ring
  · have : bonds j i = 3 := if_neg h
    simp [this]

/-- Properties of the identity and the reflections that are kept by products hold for all. -/
theorem induction_simple {p : bonds.Group → Prop} (one : p 1) (simple : ∀ i, p (bonds.simple i))
    (mul : ∀ v w, p v → p w → p (v * w)) (w : bonds.Group) : p w :=
  bonds.toCoxeterSystem.simple_induction w
    (fun i => by rw [bonds.toCoxeterSystem_simple]; exact simple i) one mul

theorem simple_mul_simple (i : Fin 4) : bonds.simple i * bonds.simple i = 1 := by
  simpa using bonds.toCoxeterSystem.simple_mul_simple_self i

/-- Two of the reflections generate a group of order `6`. -/
theorem exists_word {J : Set (Fin 4)} (hJ : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≠ j → k = i ∨ k = j)
    {w : bonds.Group} (hw : w ∈ bonds.toCoxeterSystem.parabolicSubgroup J) :
    w = 1 ∨ ∃ i ∈ J, w = bonds.simple i ∨ ∃ j ∈ J, i ≠ j ∧ (w = bonds.simple i * bonds.simple j ∨
      w = bonds.simple i * bonds.simple j * bonds.simple i) := by
  have hbraid : ∀ i j, i ≠ j → bonds.simple i * bonds.simple j * bonds.simple i * bonds.simple j =
      bonds.simple j * bonds.simple i := fun i j hij => by
    have h := bonds.toCoxeterSystem.simple_mul_simple_pow i j
    rw [bonds.toCoxeterSystem_simple, show bonds i j = 3 from if_neg hij, pow_succ, pow_two] at h
    have h2 : bonds.simple i * bonds.simple j * (bonds.simple j * bonds.simple i) = 1 := by
      rw [mul_assoc, ← mul_assoc (bonds.simple j), simple_mul_simple, one_mul, simple_mul_simple]
    rw [mul_assoc _ (bonds.simple i), mul_eq_one_iff_eq_inv.1 h, inv_eq_of_mul_eq_one_right h2]
  have hc : ∀ i v, v * bonds.simple i * bonds.simple i = v := fun i v => by
    rw [mul_assoc, simple_mul_simple, mul_one]
  have hstep : ∀ k ∈ J, ∀ v, (v = 1 ∨ ∃ i ∈ J, v = bonds.simple i ∨ ∃ j ∈ J, i ≠ j ∧
      (v = bonds.simple i * bonds.simple j ∨
        v = bonds.simple i * bonds.simple j * bonds.simple i)) →
      v * bonds.simple k = 1 ∨ ∃ i ∈ J, v * bonds.simple k = bonds.simple i ∨ ∃ j ∈ J, i ≠ j ∧
        (v * bonds.simple k = bonds.simple i * bonds.simple j ∨
          v * bonds.simple k = bonds.simple i * bonds.simple j * bonds.simple i) := by
    rintro k hk v (rfl | ⟨i, hi, rfl | ⟨j, hj, hij, rfl | rfl⟩⟩)
    · exact .inr ⟨k, hk, .inl (one_mul _)⟩
    · by_cases h : i = k
      · exact .inl (h ▸ simple_mul_simple i)
      · exact .inr ⟨i, hi, .inr ⟨k, hk, h, .inl rfl⟩⟩
    · rcases hJ i hi j hj k hk hij with rfl | rfl
      · exact .inr ⟨k, hi, .inr ⟨j, hj, hij, .inr rfl⟩⟩
      · exact .inr ⟨i, hi, .inl (hc _ _)⟩
    · rcases hJ i hi j hj k hk hij with rfl | rfl
      · exact .inr ⟨k, hi, .inr ⟨j, hj, hij, .inl (hc _ _)⟩⟩
      · exact .inr ⟨k, hj, .inr ⟨i, hi, hij.symm, .inl (hbraid i k hij)⟩⟩
  induction hw using Subgroup.closure_induction_right with
  | one => exact .inl rfl
  | mul_right v _ y hy hv =>
    obtain ⟨k, hk, rfl⟩ := hy
    exact hstep k hk v hv
  | mul_inv_cancel v _ y hy hv =>
    obtain ⟨k, hk, rfl⟩ := hy
    rw [bonds.toCoxeterSystem_simple, inv_eq_of_mul_eq_one_right (simple_mul_simple k)]
    exact hstep k hk v hv

theorem sum_simple (i : Fin 4) (x : Fin 4 → ℝ) :
    ∑ j, chamberMap (bonds.simple i) x j = ∑ j, x j + x i := by
  simp only [chamberMap_simple, Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

/-- The group keeps the quadratic form. -/
theorem form_chamberMap (w : bonds.Group) (x : Fin 4 → ℝ) : form (chamberMap w x) = form x := by
  induction w using induction_simple generalizing x with
  | one => simp
  | simple i =>
    rw [form, sum_simple, form]
    simp only [chamberMap_simple, Fin.sum_univ_four]
    fin_cases i <;> simp <;> ring
  | mul v w hv hw => rw [map_mul, Module.End.mul_apply, hv, hw]

/-- The group keeps the future. -/
theorem sum_chamberMap_pos (w : bonds.Group) {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j)
    (hf : 0 < form x) : 0 < ∑ j, chamberMap w x j := by
  induction w using induction_simple generalizing x with
  | one => simpa using hs
  | simple i =>
    have h : x i ^ 2 < (∑ j, x j) ^ 2 :=
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)).trans_lt (sub_pos.1 hf)
    rw [sum_simple]
    linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq h hs.le)).1]
  | mul v w hv hw =>
    rw [map_mul]
    exact hv (hw hs hf) (by rwa [form_chamberMap])

/-- Permutations of the vertices normalise the group. -/
theorem exists_comp (σ : Equiv.Perm (Fin 4)) (w : bonds.Group) :
    ∃ w', ∀ x, chamberMap w' (x ∘ σ) = chamberMap w x ∘ σ := by
  induction w using induction_simple with
  | one => exact ⟨1, by simp⟩
  | simple i =>
    refine ⟨bonds.simple (σ.symm i), fun x => funext fun j => ?_⟩
    simp only [chamberMap_simple, Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.eq_symm_apply]
  | mul v w hv hw =>
    obtain ⟨v', hv⟩ := hv
    obtain ⟨w', hw⟩ := hw
    exact ⟨v' * w', fun x => by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hw,
        hv]⟩

/-- A crossing is a reflection up to the order of the coordinates. -/
theorem exists_cross_eq (i : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ x, cross ℝ i x = chamberMap (bonds.simple (i + 2)) x ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ j,
      σ j = ![![2, 0, 1, 3], ![0, 3, 1, 2], ![1, 2, 0, 3], ![0, 2, 3, 1]] i j := by
    revert i
    decide
  refine ⟨σ, fun x => funext fun j => ?_⟩
  rw [Function.comp_apply, chamberMap_simple, hσ]
  fin_cases i <;> fin_cases j <;> simp [cross]

/-- **The chambers cover the future.** -/
theorem exists_nonneg {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j) (hf : 0 < form x) :
    ∃ w, 0 ≤ chamberMap w x := by
  obtain ⟨ω, y, hy, rfl⟩ := FurtherTheorems.FigureEight.exists_act_eq hs hf
  clear hs hf
  induction ω with
  | nil => exact ⟨1, by simpa [Pi.le_def] using hy⟩
  | cons i ω ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨σ, hσ⟩ := exists_cross_eq i
    obtain ⟨w', hw'⟩ := exists_comp σ (w * bonds.simple (i + 2))
    refine ⟨w', ?_⟩
    rw [FurtherTheorems.FigureEight.act_cons, Module.End.mul_apply, hσ, hw', ← Module.End.mul_apply,
      ← map_mul, mul_assoc, simple_mul_simple, mul_one]
    exact fun j => show (0 : ℝ) ≤ _ from hw (σ j)

end FurtherNotions.RegularGluing

end
