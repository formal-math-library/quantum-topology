import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.Artin.Interval

/-!
# The positive root of a reflection

Every reflection of a Coxeter group has exactly one positive root. Reduced reflection
factorisations of elements of the interval below a Coxeter element give, through these roots,
triangular bases of the subspaces of the elements.

* `GarsideBaxter.positiveRoot`: the positive root of a reflection.
* `GarsideBaxter.IsReflectionBelow.positiveRoot_mem_intervalSpace`: the root of a reflection
  below an element lies in its subspace.
* `GarsideBaxter.IsReducedFactorization.pairwise_positiveRoot`,
  `GarsideBaxter.IsReducedFactorization.intervalSpace_eq`: the roots of a reduced factorisation
  are triangular and span the subspace.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- The positive root of a reflection (`0` off the reflections). -/
noncomputable def positiveRoot (M : CoxeterMatrix B) (t : M.Group) : B → ℝ :=
  open Classical in
  if h : ∃ α, IsRoot M α ∧ 0 ≤ α ∧ reflectionOf M α = t then h.choose else 0

variable {t : M.Group}

/-- The defining properties of the positive root of a reflection. -/
theorem positiveRoot_spec (ht : M.toCoxeterSystem.IsReflection t) :
    IsRoot M (positiveRoot M t) ∧ 0 ≤ positiveRoot M t ∧
      reflectionOf M (positiveRoot M t) = t := by
  have h := isReflection_iff.1 ht
  simp only [positiveRoot, dif_pos h]
  exact h.choose_spec

/-- A positive root is the positive root of its reflection. -/
theorem positiveRoot_reflectionOf {α : B → ℝ} (hα : IsRoot M α) (hp : 0 ≤ α) :
    positiveRoot M (reflectionOf M α) = α :=
  have h := positiveRoot_spec (isReflection_reflectionOf hα)
  eq_of_reflectionOf_eq h.1 hα h.2.1 hp h.2.2

/-- The positive root of the conjugate of a reflection is the translate of the root, when that
translate is positive. -/
theorem positiveRoot_conj (ht : M.toCoxeterSystem.IsReflection t) (g : M.Group)
    (hp : 0 ≤ M.titsRepresentation g (positiveRoot M t)) :
    positiveRoot M (g * t * g⁻¹) = M.titsRepresentation g (positiveRoot M t) := by
  obtain ⟨hα, -, h⟩ := positiveRoot_spec ht
  conv_lhs => rw [← h, ← reflectionOf_titsRepresentation hα g]
  exact positiveRoot_reflectionOf (hα.apply g) hp

/-- Reflections with equal or opposite positive roots are equal. -/
theorem eq_of_positiveRoot_eq_or_eq_neg {s : M.Group} (hs : M.toCoxeterSystem.IsReflection s)
    (ht : M.toCoxeterSystem.IsReflection t)
    (h : positiveRoot M t = positiveRoot M s ∨ positiveRoot M t = -positiveRoot M s) : s = t := by
  rw [← (positiveRoot_spec hs).2.2, ← (positiveRoot_spec ht).2.2]
  exact (reflectionOf_eq_iff (positiveRoot_spec hs).1 (positiveRoot_spec ht).1).2 h

/-- The root of a reflection below an element lies in the subspace of the element. -/
theorem IsReflectionBelow.positiveRoot_mem_intervalSpace {u : M.Group}
    (h : IsReflectionBelow M.toCoxeterSystem u t) : positiveRoot M t ∈ intervalSpace M u := by
  obtain ⟨hα, -, he⟩ := positiveRoot_spec h.isReflection
  refine subset_span ⟨hα, ?_⟩
  rw [he]
  have := h.length_mul
  omega

/-- The product of the positive roots of a list of reflections is the product of the list. -/
theorem rootProd_map_positiveRoot {L : List M.Group}
    (hL : ∀ s ∈ L, M.toCoxeterSystem.IsReflection s) :
    rootProd M (L.map (positiveRoot M)) = L.prod := by
  rw [rootProd, List.map_map]
  conv_rhs => rw [← L.map_id]
  exact congrArg List.prod (List.map_congr_left fun s hs ↦ (positiveRoot_spec (hL s hs)).2.2)

section Coxeter

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)
variable {u : M.Group}
variable (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))

include hl hmem hker hu in
/-- The roots of a reduced factorisation of an element of the interval span its subspace. -/
theorem IsReducedFactorization.intervalSpace_eq {L : List M.Group}
    (hL : IsReducedFactorization M.toCoxeterSystem u L) :
    intervalSpace M u = span ℝ (positiveRoot M '' {s | s ∈ L}) := by
  rw [intervalSpace_eq_span hl hmem hker hu (as := L.map (positiveRoot M))
    (by simpa using fun s hs ↦ (positiveRoot_spec (hL.isReflection s hs)).1)
    (by rw [rootProd_map_positiveRoot hL.isReflection, hL.prod_eq])
    (by rw [List.length_map, hL.length_eq])]
  exact congrArg _ (by ext x; simp [List.mem_map])

include hl hmem hker hu in
/-- The roots of a reduced factorisation of an element of the interval are triangular for the
Euler form. -/
theorem IsReducedFactorization.pairwise_positiveRoot {L : List M.Group}
    (hL : IsReducedFactorization M.toCoxeterSystem u L) :
    L.Pairwise fun s s' ↦ eulerForm M l (positiveRoot M s') (positiveRoot M s) = 0 := by
  obtain ⟨L', hL'⟩ := exists_isReducedFactorization M.toCoxeterSystem
    (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have hroot : ∀ L : List M.Group, (∀ s ∈ L, M.toCoxeterSystem.IsReflection s) →
      ∀ a ∈ L.map (positiveRoot M), IsRoot M a := fun L h ↦ by
    simpa using fun s hs ↦ (positiveRoot_spec (h s hs)).1
  have := (pairwise_append_of_mem hl hmem hker hu (hroot L hL.isReflection)
    (hroot L' hL'.isReflection) (by rw [rootProd_map_positiveRoot hL.isReflection, hL.prod_eq])
    (by rw [rootProd_map_positiveRoot hL'.isReflection, hL'.prod_eq])
    (by rw [List.length_map, hL.length_eq]) (by rw [List.length_map, hL'.length_eq])).1
  exact List.pairwise_map.1 (List.pairwise_append.1 this).1

end Coxeter

end GarsideBaxter
