/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Squares
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Solutions of a quadratic word with two factors that are not trivial

Two factors of a quadratic word whose values are inverse to each other, with trivial matrices at all
other generators, make a solution.  This file gives matrices for a commutator and another
commutator, or a commutator and a square: the matrices `FurtherNotions.SurfaceCharacters.handleA` and
`FurtherNotions.SurfaceCharacters.handleB` do not commute, have distinct eigenvalues each, and the
inverse of their commutator is a square.

## Main results

* `FurtherNotions.SurfaceCharacters.lift_quadraticWord_eq_one`: two inverse factors.
* `FurtherNotions.SurfaceCharacters.exists_sq_eq_handle`: the square root.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

/-- A product over a list in which two factors are inverse to each other and the others are trivial
is trivial. -/
theorem prod_map_eq_one {ι G : Type*} [Group G] {l : List ι} (hl : l.Nodup) {i j : ι} (hi : i ∈ l)
    (hj : j ∈ l) (hij : i ≠ j) {φ : ι → G} (h : φ j = (φ i)⁻¹)
    (h1 : ∀ k ∈ l, k ≠ i → k ≠ j → φ k = 1) : (l.map φ).prod = 1 := by
  classical
  let e : ι → ℤ := fun k => (if k = i then 1 else 0) - if k = j then 1 else 0
  have h2 : ∀ k ∈ l, φ k = φ i ^ e k := fun k hk => by
    by_cases hki : k = i
    · subst hki
      simp [e, hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [e, hki, h]
      · simp [e, hki, hkj, h1 k hk hki hkj]
  have h3 : ∀ m : List ι, (m.map fun k => φ i ^ e k).prod = φ i ^ (m.map e).sum := fun m => by
    induction m with
    | nil => simp
    | cons k m ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, zpow_add]
  have h4 : (l.map e).sum = 0 := by
    rw [← List.sum_toFinset e hl, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (List.mem_toFinset.2 hi), if_pos (List.mem_toFinset.2 hj), sub_self]
  rw [List.map_congr_left h2, h3, h4, zpow_zero]

variable {α : Type*} {fs : List (QuadraticFactor α)}

/-- A factor uses a generator. -/
theorem support_ne_nil (f : QuadraticFactor α) : f.support ≠ [] := by
  cases f <;> simp [QuadraticFactor.support]

/-- The factors of a list in which no generator is used twice are different. -/
theorem nodup_of_nodup_flatMap (h : (fs.flatMap QuadraticFactor.support).Nodup) : fs.Nodup := by
  rw [List.nodup_flatMap] at h
  refine h.2.imp fun {f g} hfg hne => ?_
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (support_ne_nil f)
  exact hfg ha (hne ▸ ha)

/-- Different factors of a list in which no generator is used twice use different generators. -/
theorem disjoint_support (h : (fs.flatMap QuadraticFactor.support).Nodup) {f g : QuadraticFactor α}
    (hf : f ∈ fs) (hg : g ∈ fs) (hfg : f ≠ g) : f.support.Disjoint g.support := by
  rw [List.nodup_flatMap] at h
  have : Std.Symm (Function.onFun List.Disjoint (QuadraticFactor.support (α := α))) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact h.2.forall hf hg hfg

/-- The value of a factor at a family of matrices which are trivial at its generators. -/
theorem lift_word_eq_one {G : Type*} [Group G] {Y : α → G} {f : QuadraticFactor α}
    (h : ∀ a ∈ f.support, Y a = 1) : FreeGroup.lift Y f.word = 1 := by
  cases f with
  | comm a b =>
    have ha := h a (by simp [QuadraticFactor.support])
    have hb := h b (by simp [QuadraticFactor.support])
    simp [QuadraticFactor.word, ha, hb]
  | sq c =>
    have hc := h c (by simp [QuadraticFactor.support])
    simp [QuadraticFactor.word, hc]

/-- A family which is trivial outside of two factors, whose values at these are inverse to each
other, solves the quadratic word. -/
theorem lift_quadraticWord_eq_one {G : Type*} [Group G]
    (h : (fs.flatMap QuadraticFactor.support).Nodup) {f g : QuadraticFactor α} (hf : f ∈ fs)
    (hg : g ∈ fs) (hfg : f ≠ g) {Y : α → G}
    (hY : ∀ a, a ∉ f.support → a ∉ g.support → Y a = 1)
    (hval : FreeGroup.lift Y g.word = (FreeGroup.lift Y f.word)⁻¹) :
    FreeGroup.lift Y (quadraticWord fs) = 1 := by
  rw [quadraticWord, map_list_prod, List.map_map]
  refine prod_map_eq_one (nodup_of_nodup_flatMap h) hf hg hfg hval fun k hk hkf hkg => ?_
  exact lift_word_eq_one fun a ha => hY a
    (fun haf => disjoint_support h hk hf hkf ha haf) fun hag => disjoint_support h hk hg hkg ha hag

/-- A family of matrices of `SL₂(ℂ)` which solves the quadratic word gives a solution. -/
theorem isSolution_of_lift [DecidableEq α] {Y : α → SpecialLinearGroup (Fin 2) ℂ}
    (h : FreeGroup.lift Y (quadraticWord fs) = 1) : IsSolution fs fun a => (Y a).1 where
  det a := (Y a).2
  rel := by
    rw [listMatrix_eq_lift, mk_flatMap_letters, h]
    rfl

/-- The first matrix of the explicit handle: the diagonal matrix with the entries `2` and `1/2`. -/
noncomputable def handleA : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2, 0; 0, 1 / 2], by simp [det_fin_two]⟩

/-- The second matrix of the explicit handle. -/
noncomputable def handleB : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 1; 1, 2], by simp [det_fin_two]; norm_num⟩

/-- The matrices of the explicit handle do not commute. -/
theorem handleA_mul_handleB_ne : handleA.1 * handleB.1 ≠ handleB.1 * handleA.1 := fun h => by
  have h1 := congrFun (congrFun h 0) 1
  simp [handleA, handleB] at h1
  norm_num at h1

/-- The trace of the first matrix. -/
theorem trace_handleA : handleA.1.trace = 5 / 2 := by
  simp [handleA, trace_fin_two]
  norm_num

/-- The trace of the second matrix. -/
theorem trace_handleB : handleB.1.trace = 3 := by
  simp [handleB, trace_fin_two]
  norm_num

/-- The inverse of the commutator of the explicit handle is the square of a matrix of non-zero
trace. -/
theorem exists_sq_eq_handle : ∃ C : SpecialLinearGroup (Fin 2) ℂ, C.1.trace ≠ 0 ∧
    C * C = (handleA * handleB * handleA⁻¹ * handleB⁻¹)⁻¹ := by
  have htr : ((handleA * handleB * handleA⁻¹ * handleB⁻¹)⁻¹).1.trace + 2 = 7 / 4 := by
    simp only [_root_.mul_inv_rev, inv_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    simp [handleA, handleB, trace_fin_two, adjugate_fin_two]
    norm_num
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (7 / 4 : ℂ)
  have ht0 : t ≠ 0 := fun h => by norm_num [h] at ht
  obtain ⟨h1, h2, h3⟩ := exists_mul_self_eq
    ((handleA * handleB * handleA⁻¹ * handleB⁻¹)⁻¹).2 (htr.trans ht) ht0
  exact ⟨⟨_, h1⟩, by rw [h3]; exact ht0, Subtype.ext h2⟩

end FurtherNotions.SurfaceCharacters
