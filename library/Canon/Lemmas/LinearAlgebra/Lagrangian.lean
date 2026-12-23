/-
Lagrangian submodules for alternating forms: self-orthogonality and dimension.
-/
import Canon.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Lagrangian submodules for alternating forms

For an alternating form, a submodule is Lagrangian, that is maximal totally isotropic, exactly
when it is equal to its own orthogonal.  For a non-degenerate alternating form on a vector space
of finite dimension, the Lagrangian subspaces are the totally isotropic subspaces of half the
dimension.
-/

namespace LinearMap.BilinForm

section Semiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  {β : LinearMap.BilinForm R V} {L : Submodule R V}

/-- A Lagrangian submodule is totally isotropic. -/
theorem IsLagrangianB.apply_eq_zero (h : β.IsLagrangianB L) {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    β a b = 0 :=
  h.1 a ha b hb

/-- A submodule which consists of the vectors orthogonal to it is Lagrangian. -/
theorem isLagrangian_of_forall_mem_iff (h : ∀ a, a ∈ L ↔ ∀ b ∈ L, β a b = 0) :
    β.IsLagrangianB L :=
  ⟨fun a ha => (h a).1 ha, fun _ hL hL' a ha => (h a).2 fun b hb => hL' a ha b (hL hb)⟩

/-- A submodule equal to its orthogonal is Lagrangian. -/
theorem isLagrangian_of_orthogonal_eq (h : β.orthogonal L = L) : β.IsLagrangianB L := by
  refine ⟨fun a ha b hb => ?_, fun L' hL hL' a ha => ?_⟩
  · rw [← h] at hb
    exact hb a ha
  · rw [← h]
    exact fun b hb => hL' b (hL hb) a ha

end Semiring

section Ring

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {β : LinearMap.BilinForm R V} {L : Submodule R V}

/-- For an alternating form, a Lagrangian submodule contains every vector orthogonal to it. -/
theorem IsLagrangianB.mem_of_forall_apply_eq_zero (hβ : β.IsAlt) (h : β.IsLagrangianB L) {a : V}
    (ha : ∀ b ∈ L, β a b = 0) : a ∈ L := by
  have ha' : ∀ b ∈ L, β b a = 0 := fun b hb => by rw [← hβ.neg_eq, ha b hb, neg_zero]
  refine h.2 (L ⊔ Submodule.span R {a}) le_sup_left ?_
    (le_sup_right (a := L) (Submodule.mem_span_singleton_self a))
  intro x hx y hy
  obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨l', hl', u', hu', rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu'
  simp [h.1 l hl l' hl', ha l' hl', ha' l hl, hβ.self_eq_zero a]

/-- For an alternating form, a Lagrangian submodule consists of the vectors orthogonal to it. -/
theorem IsLagrangianB.mem_iff (hβ : β.IsAlt) (h : β.IsLagrangianB L) (a : V) :
    a ∈ L ↔ ∀ b ∈ L, β a b = 0 :=
  ⟨fun ha => h.1 a ha, h.mem_of_forall_apply_eq_zero hβ⟩

/-- For an alternating form, the Lagrangian submodules are the submodules which consist of the
vectors orthogonal to them. -/
theorem IsAlt.isLagrangian_iff (hβ : β.IsAlt) :
    β.IsLagrangianB L ↔ ∀ a, a ∈ L ↔ ∀ b ∈ L, β a b = 0 :=
  ⟨fun h => h.mem_iff hβ, isLagrangian_of_forall_mem_iff⟩

/-- For an alternating form, the Lagrangian submodules are the submodules equal to their
orthogonal. -/
theorem IsAlt.isLagrangian_iff_orthogonal_eq (hβ : β.IsAlt) :
    β.IsLagrangianB L ↔ β.orthogonal L = L := by
  refine ⟨fun h => ?_, isLagrangian_of_orthogonal_eq⟩
  ext a
  rw [h.mem_iff hβ a, mem_orthogonal_iff]
  refine forall₂_congr fun b _ => ?_
  rw [← hβ.neg_eq, neg_eq_zero]

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {β : LinearMap.BilinForm K V} {L : Submodule K V}

/-- A Lagrangian subspace for a non-degenerate alternating form has half the dimension of the
space. -/
theorem IsLagrangianB.two_mul_finrank (hβ : β.IsAlt) (hnd : β.Nondegenerate)
    (h : β.IsLagrangianB L) : 2 * Module.finrank K L = Module.finrank K V := by
  have h1 := finrank_orthogonal hnd L
  rw [(hβ.isLagrangian_iff_orthogonal_eq).1 h] at h1
  have h2 := Submodule.finrank_le L
  omega

/-- For a non-degenerate alternating form, a totally isotropic subspace of half the dimension of
the space is Lagrangian. -/
theorem isLagrangian_of_two_mul_finrank (hnd : β.Nondegenerate)
    (hL : ∀ a ∈ L, ∀ b ∈ L, β a b = 0) (hdim : 2 * Module.finrank K L = Module.finrank K V) :
    β.IsLagrangianB L := by
  refine isLagrangian_of_orthogonal_eq (Eq.symm ?_)
  refine Submodule.eq_of_le_of_finrank_le (fun a ha b hb => hL b hb a ha) ?_
  have h1 := finrank_orthogonal hnd L
  have h2 := Submodule.finrank_le L
  omega

end Field

end LinearMap.BilinForm
