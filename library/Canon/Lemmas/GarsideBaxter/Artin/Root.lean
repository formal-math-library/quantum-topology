import Canon.Lemmas.Coxeter.Deligne.RootSign
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Reflection

/-!
# Roots and reflections in the canonical representation

For a Coxeter matrix `M` with finite index set the roots are the translates of the basis vectors
of `V`. They correspond, up to sign, to the reflections of the group.

* `GarsideBaxter.cartanForm`: the invariant form `⟨e_s, e_t⟩ = -2 cos (π / m_st)`.
* `GarsideBaxter.IsRoot`, `GarsideBaxter.rootReflection`, `GarsideBaxter.reflectionOf`.
* `GarsideBaxter.isReflection_iff`, `GarsideBaxter.reflectionOf_eq_iff`: the correspondence.
-/

namespace GarsideBaxter

open Module

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B]

/-- The bilinear form of the geometric Cartan matrix, twice the standard form. -/
noncomputable def cartanForm : LinearMap.BilinForm ℝ (B → ℝ) :=
  Matrix.toBilin' M.geometricCartanMatrix

/-- A root is a translate of a basis vector. -/
def IsRoot (α : B → ℝ) : Prop :=
  ∃ (w : M.Group) (s : B), M.titsRepresentation w (Pi.single s 1) = α

/-- The reflection `v ↦ v - ⟨α, v⟩ α`. -/
noncomputable def rootReflection (α : B → ℝ) : End ℝ (B → ℝ) :=
  preReflection α (cartanForm M α)

/-- The value of the reflection in `α`. -/
theorem rootReflection_apply (α v : B → ℝ) :
    rootReflection M α v = v - cartanForm M α v • α :=
  preReflection_apply α (cartanForm M α) v

/-- The form on two basis vectors. -/
theorem cartanForm_single (s t : B) :
    cartanForm M (Pi.single s 1) (Pi.single t 1) = M.geometricCartanMatrix s t := by
  simp [cartanForm]

/-- The form is symmetric. -/
theorem cartanForm_comm (v w : B → ℝ) : cartanForm M v w = cartanForm M w v := by
  simp only [cartanForm, Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [M.geometricCartanMatrix_comm i j]
  ring

/-- A generator acts by the reflection in its basis vector. -/
theorem titsRepresentation_simple (s : B) :
    M.titsRepresentation (M.simple s) = rootReflection M (Pi.single s 1) := by
  refine LinearMap.ext fun v => funext fun r => ?_
  rw [M.titsRepresentation_simple_apply', rootReflection_apply, cartanForm_comm]
  by_cases hr : r = s <;>
    simp [cartanForm, Matrix.toBilin'_apply, hr, Pi.single_apply]

/-- The form is invariant under the group. -/
@[simp] theorem cartanForm_titsRepresentation (w : M.Group) (u v : B → ℝ) :
    cartanForm M (M.titsRepresentation w u) (M.titsRepresentation w v) = cartanForm M u v := by
  induction w using M.toCoxeterSystem.simple_induction_left generalizing u v with
  | one => simp
  | mul_simple_left w s ih =>
    simp only [map_mul, End.mul_apply, M.toCoxeterSystem_simple, titsRepresentation_simple,
      rootReflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, cartanForm_single, M.geometricCartanMatrix_self, ih]
    rw [cartanForm_comm M (M.titsRepresentation w u) (Pi.single s 1)]
    ring

variable {M} {α β : B → ℝ}

/-- The basis vectors are roots. -/
theorem isRoot_single (M : CoxeterMatrix B) (s : B) : IsRoot M (Pi.single s 1) :=
  ⟨1, s, by simp⟩

/-- The translates of a root are roots. -/
theorem IsRoot.apply (h : IsRoot M α) (w : M.Group) : IsRoot M (M.titsRepresentation w α) := by
  obtain ⟨g, s, rfl⟩ := h
  exact ⟨w * g, s, by simp⟩

/-- The negative of a root is a root. -/
theorem IsRoot.neg (h : IsRoot M α) : IsRoot M (-α) := by
  obtain ⟨g, s, rfl⟩ := h
  refine ⟨g * M.simple s, s, ?_⟩
  simp [titsRepresentation_simple, rootReflection_apply, cartanForm_single,
    M.geometricCartanMatrix_self, two_smul]

/-- Roots have square length `2`. -/
theorem IsRoot.cartanForm_self (h : IsRoot M α) : cartanForm M α α = 2 := by
  obtain ⟨g, s, rfl⟩ := h
  simp [cartanForm_single, M.geometricCartanMatrix_self]

/-- Roots are not zero. -/
theorem IsRoot.ne_zero (h : IsRoot M α) : α ≠ 0 := fun h0 => by
  have := h.cartanForm_self
  simp [h0] at this

/-- A root is positive or negative. -/
theorem IsRoot.nonneg_or_nonpos (h : IsRoot M α) : 0 ≤ α ∨ α ≤ 0 := by
  obtain ⟨g, s, rfl⟩ := h
  by_cases hd : M.toCoxeterSystem.IsLeftDescent g⁻¹ s
  · exact .inr (by simpa [CoxeterMatrix.root] using M.root_nonpos g⁻¹ s hd)
  · exact .inl (by simpa [CoxeterMatrix.root] using M.root_nonneg g⁻¹ s hd)

/-- A root is not both positive and negative. -/
theorem IsRoot.not_nonpos (h : IsRoot M α) (hp : 0 ≤ α) : ¬α ≤ 0 :=
  fun hn => h.ne_zero (le_antisymm hn hp)

/-- Two proportional roots are equal or opposite. -/
theorem IsRoot.eq_or_eq_neg_of_smul (hα : IsRoot M α) (hβ : IsRoot M β) {c : ℝ}
    (h : β = c • α) : β = α ∨ β = -α := by
  have h2 := hβ.cartanForm_self
  rw [h, map_smul, LinearMap.map_smul] at h2
  simp only [LinearMap.smul_apply, smul_eq_mul, hα.cartanForm_self] at h2
  rcases mul_self_eq_one_iff.1 (show c * c = 1 by linarith) with rfl | rfl <;> simp [h]

/-- A generator changes the sign of no other positive root than its own. -/
theorem IsRoot.nonneg_simple_apply (h : IsRoot M α) (hp : 0 ≤ α) {s : B}
    (hne : α ≠ Pi.single s 1) : 0 ≤ M.titsRepresentation (M.simple s) α := by
  rcases (h.apply (M.simple s)).nonneg_or_nonpos with h' | h'
  · exact h'
  · refine absurd ?_ hne
    have hz : ∀ r ≠ s, α r = 0 := fun r hr => by
      have := h' r
      rw [M.titsRepresentation_simple_apply'] at this
      simp only [hr, if_false, sub_zero, Pi.zero_apply] at this
      exact le_antisymm this (hp r)
    have hα : α = α s • Pi.single s 1 := funext fun r => by
      by_cases hr : r = s
      · subst hr; simp
      · simp [hz r hr, hr]
    rcases (isRoot_single M s).eq_or_eq_neg_of_smul h hα with h1 | h1
    · exact h1
    · have := hp s
      simp [h1] at this
      linarith

/-- A reflection negates its root. -/
theorem rootReflection_self (h : IsRoot M α) : rootReflection M α α = -α :=
  Module.preReflection_apply_self h.cartanForm_self

/-- Conjugating a reflection moves its root. -/
theorem rootReflection_titsRepresentation (w : M.Group) (α : B → ℝ) :
    rootReflection M (M.titsRepresentation w α) =
      M.titsRepresentation w * rootReflection M α * M.titsRepresentation w⁻¹ := by
  refine LinearMap.ext fun v => ?_
  simp only [End.mul_apply, rootReflection_apply, map_sub, map_smul, Representation.self_inv_apply]
  conv_lhs => rw [← M.titsRepresentation.self_inv_apply w v, cartanForm_titsRepresentation]
  simp

/-- The reflection of a root, as a group element (`1` off the roots). -/
noncomputable def reflectionOf (M : CoxeterMatrix B) (α : B → ℝ) : M.Group :=
  open Classical in
  if h : IsRoot M α then h.choose * M.simple h.choose_spec.choose * h.choose⁻¹ else 1

/-- The group element of a root acts by its reflection. -/
theorem titsRepresentation_reflectionOf (h : IsRoot M α) :
    M.titsRepresentation (reflectionOf M α) = rootReflection M α := by
  rw [reflectionOf, dif_pos h]
  conv_rhs => rw [← h.choose_spec.choose_spec, rootReflection_titsRepresentation]
  rw [map_mul, map_mul, titsRepresentation_simple]

/-- The canonical representation is faithful. -/
theorem titsRepresentation_injective (M : CoxeterMatrix B) :
    Function.Injective M.titsRepresentation := by
  refine (injective_iff_map_eq_one M.titsRepresentation).2 fun w hw => ?_
  by_contra hne
  obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hne
  have h := M.root_nonpos w s hs
  have hw' : M.titsRepresentation w⁻¹ = 1 := by
    simpa [hw] using (map_mul M.titsRepresentation w w⁻¹).symm
  have := h s
  simp [CoxeterMatrix.root, hw'] at this
  linarith

/-- The group element of a root is a reflection. -/
theorem isReflection_reflectionOf (h : IsRoot M α) :
    M.toCoxeterSystem.IsReflection (reflectionOf M α) := by
  rw [reflectionOf, dif_pos h]
  exact ⟨h.choose, h.choose_spec.choose, by simp⟩

/-- Conjugation moves the root of a reflection. -/
theorem reflectionOf_titsRepresentation (h : IsRoot M α) (w : M.Group) :
    reflectionOf M (M.titsRepresentation w α) = w * reflectionOf M α * w⁻¹ := by
  refine titsRepresentation_injective M ?_
  rw [titsRepresentation_reflectionOf (h.apply w), rootReflection_titsRepresentation, map_mul,
    map_mul, titsRepresentation_reflectionOf h]

/-- The reflection of a basis vector is the generator. -/
theorem reflectionOf_single (M : CoxeterMatrix B) (s : B) :
    reflectionOf M (Pi.single s 1) = M.simple s :=
  titsRepresentation_injective M <| by
    rw [titsRepresentation_reflectionOf (isRoot_single M s), titsRepresentation_simple]

/-- The reflection of a root is its own inverse. -/
theorem reflectionOf_mul_self (h : IsRoot M α) : reflectionOf M α * reflectionOf M α = 1 :=
  (isReflection_reflectionOf h).mul_self

/-- Opposite roots have the same reflection. -/
theorem reflectionOf_neg (h : IsRoot M α) : reflectionOf M (-α) = reflectionOf M α := by
  refine titsRepresentation_injective M ?_
  rw [titsRepresentation_reflectionOf h.neg, titsRepresentation_reflectionOf h]
  exact LinearMap.ext fun v => by simp [rootReflection_apply]

/-- Every reflection is the reflection of a positive root. -/
theorem isReflection_iff {t : M.Group} :
    M.toCoxeterSystem.IsReflection t ↔ ∃ α, IsRoot M α ∧ 0 ≤ α ∧ reflectionOf M α = t := by
  refine ⟨fun ⟨w, s, hws⟩ => ?_, fun ⟨α, hα, _, h⟩ => h ▸ isReflection_reflectionOf hα⟩
  have hr : IsRoot M (M.titsRepresentation w (Pi.single s 1)) := (isRoot_single M s).apply w
  have ht : reflectionOf M (M.titsRepresentation w (Pi.single s 1)) = t := by
    rw [reflectionOf_titsRepresentation (isRoot_single M s), reflectionOf_single, hws,
      M.toCoxeterSystem_simple]
  rcases hr.nonneg_or_nonpos with h | h
  · exact ⟨_, hr, h, ht⟩
  · exact ⟨_, hr.neg, neg_nonneg.2 h, by rw [reflectionOf_neg hr, ht]⟩

/-- Roots with the same reflection are equal or opposite. -/
theorem reflectionOf_eq_iff (hα : IsRoot M α) (hβ : IsRoot M β) :
    reflectionOf M α = reflectionOf M β ↔ β = α ∨ β = -α := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := LinearMap.congr_fun (congrArg M.titsRepresentation h) β
    rw [titsRepresentation_reflectionOf hα, titsRepresentation_reflectionOf hβ,
      rootReflection_self hβ, rootReflection_apply] at h1
    refine hα.eq_or_eq_neg_of_smul hβ (c := cartanForm M α β / 2) ?_
    linear_combination (norm := module) (1 / 2 : ℝ) • h1
  · rintro (rfl | rfl)
    · rfl
    · rw [reflectionOf_neg hα]

/-- Positive roots with the same reflection are equal. -/
theorem eq_of_reflectionOf_eq (hα : IsRoot M α) (hβ : IsRoot M β) (hα' : 0 ≤ α) (hβ' : 0 ≤ β)
    (h : reflectionOf M α = reflectionOf M β) : α = β := by
  rcases (reflectionOf_eq_iff hα hβ).1 h with h' | h'
  · exact h'.symm
  · exact absurd (by simpa [h'] using hβ') (hα.not_nonpos hα')

end GarsideBaxter
