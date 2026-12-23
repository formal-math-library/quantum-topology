/-
Gradings modulo two of the homology of an endomorphism.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.InstantonFloer.Admissible.SuturedHomology

/-!
# Gradings modulo two

Let the chains be the direct sum of two subspaces which the differential exchanges.  Then the
homology is the direct sum of the classes of the cycles in the one and in the other, and so is every
simultaneous generalised eigenspace of operators which preserve the two parts.

## Main results

* `FurtherProofs.AdmissibleFloer.isCompl_classesIn`: the homology splits.
* `FurtherProofs.AdmissibleFloer.sup_inf_doubledEigenPart`: the summands split.
-/

noncomputable section

open InstantonFloer.Admissible Module

namespace FurtherProofs.AdmissibleFloer

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {D T : V →ₗ[ℂ] V} {P Q : Submodule ℂ V}

/-- **The homology splits** along two subspaces which the differential exchanges. -/
theorem isCompl_classesIn (h : IsCompl P Q) (hP : ∀ x ∈ P, D x ∈ Q) (hQ : ∀ x ∈ Q, D x ∈ P) :
    IsCompl (classesIn D P) (classesIn D Q) := by
  have h₀ : ∀ {x y : V}, x ∈ P → y ∈ Q → x + y = 0 → x = 0 ∧ y = 0 := fun {x y} hx hy e => by
    have h₁ : x = 0 := Submodule.disjoint_def.1 h.disjoint x hx
      (eq_neg_of_add_eq_zero_left e ▸ Q.neg_mem hy)
    exact ⟨h₁, by rwa [h₁, zero_add] at e⟩
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun c _ => ?_)⟩
  · rintro _ ⟨⟨x, hx⟩, hxP, rfl⟩ ⟨⟨y, hy⟩, hyQ, e⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
    obtain ⟨z, hz⟩ : ∃ z, D z = y - x := e
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : z ∈ P ⊔ Q)
    have h₁ := h₀ (x := D q + x) (y := D p - y) (P.add_mem (hQ q hq) hxP)
      (Q.sub_mem (hP p hp) hyQ) (by
        rw [map_add] at hz
        rw [show D q + x + (D p - y) = D p + D q - (y - x) by abel, hz, sub_self])
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨-q, by
      change D (-q) = x
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact h₁.1⟩
  · obtain ⟨⟨z, hz⟩, rfl⟩ := (boundariesIn D).mkQ_surjective c
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : z ∈ P ⊔ Q)
    have h₁ := h₀ (hQ q hq) (hP p hp) (by rwa [add_comm, ← map_add])
    exact Submodule.mem_sup.2 ⟨_, ⟨⟨p, h₁.2⟩, hp, rfl⟩, _, ⟨⟨q, h₁.1⟩, hq, rfl⟩, rfl⟩

/-- An operator that preserves a subspace of the chains preserves its classes. -/
theorem inducedEndomorphism_mem_classesIn (hT : D ∘ₗ T = T ∘ₗ D) (h : ∀ x ∈ P, T x ∈ P)
    {c : CyclesModBoundaries D} (hc : c ∈ classesIn D P) :
    inducedEndomorphism D T c ∈ classesIn D P := by
  obtain ⟨⟨x, hx⟩, hxP, rfl⟩ := hc
  rw [inducedEndomorphism_eq hT, homologyMap_mk]
  exact ⟨_, h x hxP, rfl⟩

section Split

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {R S T : A →ₗ[ℂ] A} {P Q : Submodule ℂ A}

/-- The parts of a generalised eigenvector of an operator that preserves two independent
subspaces are generalised eigenvectors. -/
theorem mem_maxGenEigenspace_of_add (h : Disjoint P Q) (hP : ∀ x ∈ P, R x ∈ P)
    (hQ : ∀ x ∈ Q, R x ∈ Q) {x y : A} (hx : x ∈ P) (hy : y ∈ Q) {z : ℂ}
    (hxy : x + y ∈ End.maxGenEigenspace R z) : x ∈ End.maxGenEigenspace R z := by
  rw [End.mem_maxGenEigenspace] at hxy ⊢
  obtain ⟨k, hk⟩ := hxy
  have h₁ {S : Submodule ℂ A} (hS : ∀ x ∈ S, R x ∈ S) (k : ℕ) :
      ∀ x ∈ S, ((R - z • (1 : End ℂ A)) ^ k) x ∈ S := by
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (S.sub_mem (hS x hx) (S.smul_mem z hx))
  rw [map_add] at hk
  exact ⟨k, Submodule.disjoint_def.1 h _ (h₁ hP k x hx)
    (eq_neg_of_add_eq_zero_left hk ▸ Q.neg_mem (h₁ hQ k y hy))⟩

/-- **The summands split** into their parts along two complementary subspaces which all three
operators preserve. -/
theorem sup_inf_doubledEigenPart (h : IsCompl P Q)
    (hR : (∀ x ∈ P, R x ∈ P) ∧ ∀ x ∈ Q, R x ∈ Q) (hS : (∀ x ∈ P, S x ∈ P) ∧ ∀ x ∈ Q, S x ∈ Q)
    (hT : (∀ x ∈ P, T x ∈ P) ∧ ∀ x ∈ Q, T x ∈ Q) (g i : ℤ) :
    doubledEigenPart (topEigenspace R S g) T i ⊓ P ⊔
        doubledEigenPart (topEigenspace R S g) T i ⊓ Q =
      doubledEigenPart (topEigenspace R S g) T i := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun z hz => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : z ∈ P ⊔ Q)
  have hz' : y + x ∈ doubledEigenPart (topEigenspace R S g) T i := by rwa [add_comm]
  exact Submodule.mem_sup.2 ⟨x, ⟨⟨⟨mem_maxGenEigenspace_of_add h.disjoint hR.1 hR.2 hx hy hz.1.1,
      mem_maxGenEigenspace_of_add h.disjoint hS.1 hS.2 hx hy hz.1.2⟩,
      mem_maxGenEigenspace_of_add h.disjoint hT.1 hT.2 hx hy hz.2⟩, hx⟩, y,
    ⟨⟨⟨mem_maxGenEigenspace_of_add h.disjoint.symm hR.2 hR.1 hy hx hz'.1.1,
      mem_maxGenEigenspace_of_add h.disjoint.symm hS.2 hS.1 hy hx hz'.1.2⟩,
      mem_maxGenEigenspace_of_add h.disjoint.symm hT.2 hT.1 hy hx hz'.2⟩, hy⟩, rfl⟩

end Split

/-- The finite combinations of the generators of one parity are complementary to those of the
other. -/
theorem isCompl_supported {α : Type*} (ε : α → ZMod 2) :
    IsCompl (Finsupp.supported ℂ ℂ {x | ε x = 0}) (Finsupp.supported ℂ ℂ {x | ε x = 1}) := by
  have h : {x | ε x = 1} = {x | ε x = 0}ᶜ := by
    ext x
    have : ∀ p : ZMod 2, p = 1 ↔ ¬p = 0 := by decide
    exact this (ε x)
  rw [h]
  exact ⟨Finsupp.disjoint_supported_supported disjoint_compl_right,
    Finsupp.codisjoint_supported_supported (codisjoint_iff.2 (Set.union_compl_self _))⟩

end FurtherProofs.AdmissibleFloer
