import Canon.Lemmas.GarsideBaxter.Artin.Root
import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# Inversions in the canonical representation

For a positive root `α` with reflection `t` the length of `w * t` is below that of `w` exactly
when `w` makes `α` negative. Then `w * t` is obtained from any word of `w` by deleting one letter,
which is the strong exchange condition, and there are finitely many such roots.

* `GarsideBaxter.exists_split_of_apply_nonpos`: the letter that changes the sign of a root.
* `GarsideBaxter.length_mul_reflectionOf_lt_iff`: the criterion.
* `GarsideBaxter.finite_inversions`: finiteness.
* `GarsideBaxter.isReduced_of_nodup_toCoxeterSystem`: words without repetition are reduced.
-/

namespace GarsideBaxter

open CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {α : B → ℝ}

/-- A word that makes a positive root negative has a letter whose own root is the image of that
root under the letters after it; deleting the letter multiplies by the reflection of the root. -/
theorem exists_split_of_apply_nonpos (hα : IsRoot M α) (hp : 0 ≤ α) {ω : List B}
    (h : M.titsRepresentation (M.toCoxeterSystem.wordProd ω) α ≤ 0) :
    ∃ (l₁ : List B) (i : B) (l₂ : List B), ω = l₁ ++ i :: l₂ ∧
      M.titsRepresentation (M.toCoxeterSystem.wordProd l₂) α = Pi.single i 1 ∧
      M.toCoxeterSystem.wordProd ω * reflectionOf M α =
        M.toCoxeterSystem.wordProd (l₁ ++ l₂) := by
  induction ω with
  | nil => exact absurd (by simpa using h) (hα.not_nonpos hp)
  | cons i ω ih =>
    set z := M.titsRepresentation (M.toCoxeterSystem.wordProd ω) α with hz
    rcases (hα.apply (M.toCoxeterSystem.wordProd ω)).nonneg_or_nonpos with hn | hn
    · have hi : z = Pi.single i 1 := by
        by_contra hne
        refine (hα.apply _).not_nonpos ?_ h
        rw [wordProd_cons, map_mul, Module.End.mul_apply, M.toCoxeterSystem_simple]
        exact (hα.apply _).nonneg_simple_apply hn hne
      refine ⟨[], i, ω, rfl, hi, ?_⟩
      have hr : M.toCoxeterSystem.wordProd ω * reflectionOf M α *
          (M.toCoxeterSystem.wordProd ω)⁻¹ = M.simple i := by
        rw [← reflectionOf_titsRepresentation hα, ← hz, hi, reflectionOf_single]
      rw [mul_inv_eq_iff_eq_mul] at hr
      rw [List.nil_append, wordProd_cons, mul_assoc, hr, M.toCoxeterSystem_simple, ← mul_assoc,
        ← M.toCoxeterSystem_simple, simple_mul_simple_self, one_mul]
    · obtain ⟨l₁, j, l₂, rfl, h₁, h₂⟩ := ih hn
      refine ⟨i :: l₁, j, l₂, rfl, h₁, ?_⟩
      rw [List.cons_append, wordProd_cons, wordProd_cons, mul_assoc, h₂]

/-- **Length and sign.** Multiplying by the reflection of a positive root lowers the length
exactly when the root is sent to a negative one. -/
theorem length_mul_reflectionOf_lt_iff (hα : IsRoot M α) (hp : 0 ≤ α) (w : M.Group) :
    M.toCoxeterSystem.length (w * reflectionOf M α) < M.toCoxeterSystem.length w ↔
      M.titsRepresentation w α ≤ 0 := by
  have key : ∀ w : M.Group, M.titsRepresentation w α ≤ 0 →
      M.toCoxeterSystem.length (w * reflectionOf M α) < M.toCoxeterSystem.length w := fun w h => by
    obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced w
    obtain ⟨l₁, i, l₂, rfl, -, he⟩ := exists_split_of_apply_nonpos hα hp h
    rw [he, hω.eq]
    refine (M.toCoxeterSystem.length_wordProd_le _).trans_lt ?_
    simp
  refine ⟨fun h => ?_, key w⟩
  rcases (hα.apply w).nonneg_or_nonpos with hn | hn
  · have h' := key (w * reflectionOf M α) (by
      rw [map_mul, Module.End.mul_apply, titsRepresentation_reflectionOf hα,
        rootReflection_self hα, map_neg, neg_nonpos]
      exact hn)
    rw [mul_assoc, reflectionOf_mul_self hα, mul_one] at h'
    omega
  · exact hn

/-- An element makes finitely many positive roots negative. -/
theorem finite_inversions (w : M.Group) :
    {β : B → ℝ | IsRoot M β ∧ 0 ≤ β ∧ M.titsRepresentation w β ≤ 0}.Finite := by
  obtain ⟨ω, rfl⟩ := M.toCoxeterSystem.wordProd_surjective w
  induction ω with
  | nil =>
    refine Set.finite_empty.subset fun β ⟨hβ, h0, h1⟩ => ?_
    exact hβ.not_nonpos h0 (by simpa using h1)
  | cons i ω ih =>
    refine (ih.insert
      (M.titsRepresentation (M.toCoxeterSystem.wordProd ω)⁻¹ (Pi.single i 1))).subset
      fun β ⟨hβ, h0, h1⟩ => ?_
    rcases (hβ.apply (M.toCoxeterSystem.wordProd ω)).nonneg_or_nonpos with hn | hn
    · left
      have hi : M.titsRepresentation (M.toCoxeterSystem.wordProd ω) β = Pi.single i 1 := by
        by_contra hne
        refine (hβ.apply _).not_nonpos ?_ h1
        rw [wordProd_cons, map_mul, Module.End.mul_apply, M.toCoxeterSystem_simple]
        exact (hβ.apply _).nonneg_simple_apply hn hne
      rw [← hi, Representation.inv_self_apply]
    · exact Or.inr ⟨hβ, h0, hn⟩

/-- A word without the letter `a` keeps the `a`-coordinate of every vector. -/
theorem titsRepresentation_wordProd_apply_of_notMem {ω : List B} {a : B} (h : a ∉ ω)
    (v : B → ℝ) : M.titsRepresentation (M.toCoxeterSystem.wordProd ω) v a = v a := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    obtain ⟨hai, hω⟩ := not_or.1 (mt List.mem_cons.2 h)
    rw [wordProd_cons, map_mul, Module.End.mul_apply, M.toCoxeterSystem_simple,
      M.titsRepresentation_simple_apply']
    simp [hai, ih hω]

/-- A word without repeated letters is reduced. -/
theorem isReduced_of_nodup_toCoxeterSystem {ω : List B} (h : ω.Nodup) :
    M.toCoxeterSystem.IsReduced ω := by
  induction ω with
  | nil => simp [CoxeterSystem.IsReduced]
  | cons i ω ih =>
    obtain ⟨hi, hω⟩ := List.nodup_cons.1 h
    have hnd : ¬M.toCoxeterSystem.IsLeftDescent (M.toCoxeterSystem.wordProd ω) i := fun hd => by
      have h1 := M.root_nonpos _ i hd i
      rw [CoxeterMatrix.root, ← wordProd_reverse,
        titsRepresentation_wordProd_apply_of_notMem (by simpa using hi)] at h1
      simp at h1
      linarith
    rw [CoxeterSystem.IsReduced, wordProd_cons, M.toCoxeterSystem.not_isLeftDescent_iff.1 hnd,
      (ih hω).eq, List.length_cons]

end GarsideBaxter
