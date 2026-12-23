/-
Self-linking numbers of integer matrices: the two forms agree.
-/
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Published3.LinearAlgebra.SelfLinkingNumbers

/-!
# Self-linking numbers of integer matrices

The values of the linking form of an integer matrix are given by rational numbers in
`Matrix.linkingFormValues`, and by their classes in `ℚ/ℤ` in `Published3.selfLinkingNumbers`.
-/

open scoped Matrix

namespace Published3.Links.SelfLinking

variable {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ)

/-- Two rational numbers with the same class modulo `1` differ by an integer. -/
private theorem coe_eq_coe_iff (r q : ℚ) :
    (r : AddCircle (1 : ℚ)) = q ↔ ∃ k : ℤ, q = r + k := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, eq_comm, sub_eq_iff_eq_add']

/-- **Values of the linking form.** A rational number is a value of the linking form of a matrix
exactly if its class modulo `1` is a self-linking number. -/
theorem mem_linkingFormValues_iff (r : ℚ) :
    r ∈ A.linkingFormValues ↔ (r : AddCircle (1 : ℚ)) ∈ selfLinkingNumbers A := by
  constructor
  · rintro ⟨y, hy, hk⟩
    choose x hx using hy
    have hxy : A.map (Int.cast : ℤ → ℚ) *ᵥ y = fun i => (x i : ℚ) := funext hx
    exact ⟨x, y, hxy, (coe_eq_coe_iff _ _).2 (hxy ▸ hk)⟩
  · rintro ⟨x, y, hxy, hq⟩
    exact ⟨y, fun i => ⟨x i, congrFun hxy i⟩, hxy ▸ (coe_eq_coe_iff _ _).1 hq⟩

/-- The classes modulo `1` of the values of the linking form are the self-linking numbers. -/
theorem image_linkingFormValues :
    ((↑) : ℚ → AddCircle (1 : ℚ)) '' A.linkingFormValues = selfLinkingNumbers A := by
  ext q
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  constructor
  · rintro ⟨r', hr', h⟩
    exact h ▸ (mem_linkingFormValues_iff A r').1 hr'
  · exact fun h => ⟨r, (mem_linkingFormValues_iff A r).2 h, rfl⟩

end Published3.Links.SelfLinking
