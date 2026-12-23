/-
Composites of signed counts of orbits.
-/
import Canon.Lemmas.FurtherProofs.Excision.Entries
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitProducts

/-!
# Composites of signed counts

Let the entries of two homomorphisms of signed counts be matrices between chains of orbits, and let
these matrices be inverse to each other up to a boundary.  Then the composite of the homomorphisms
is the identity on cycles, up to boundaries.

## Main result

* `FarTopology.Excision.exists_countHom_eq_add`
-/

open FurtherProofs.Orbifold

noncomputable section

namespace FarTopology.Excision

variable {α β : Type*} {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop} {ι κ : Type} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ] {M : ι → FloerSlice} {M' : κ → FloerSlice}
  {S : ∀ i, (M i).Symmetry} {S' : ∀ k, (M' k).Symmetry} {r : ι → ℕ} {cls : α → ∀ i, (S i).Orbit}
  {σ : α → ℤ} {cls' : β → ∀ k, (S' k).Orbit} {σ' : β → ℤ}

/-- **Composites of signed counts** are the identity on cycles up to boundaries if the matrices are
inverse to each other up to boundaries. -/
theorem exists_countHom_eq_add (h : IsSignedBy R cls σ) (h' : IsSignedBy R' cls' σ')
    {X₀ X₁ X₂ : Type*} {N₀ : α → X₀ → α → ℤ → Prop} {N₁ : α → X₁ → β → ℤ → Prop}
    {N₂ : β → X₂ → α → ℤ → Prop} {n : OrbitEntries S S'} {n' : OrbitEntries S' S} {ε : ℤ}
    (hε : ε * ε = 1) (h₀ : HasEntries R R cls σ cls σ N₀ fun s t => ε *
      OrbitEntries.differentialRight (S := S) (S' := S) r (fun s t => if s = t then 1 else 0) s t)
    (h₁ : HasEntries R R' cls σ cls' σ' N₁ n) (h₂ : HasEntries R' R cls' σ' cls σ N₂ n')
    (hn : (fun s t => ∑ x, n s x * n' x t) - (fun s t => if s = t then 1 else 0) ∈
      (OrbitEntries.boundary (S := S) (S' := S) r r).range) {x : SignedQuotient R}
    (hx : countHom R R N₀ x = 0) :
    ∃ y, countHom R' R N₂ (countHom R R' N₁ x) = x + countHom R R N₀ y := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := h'.exists_equiv
  obtain ⟨b, hb⟩ := hn
  set d : OrbitEntries S S := OrbitEntries.differentialRight r fun s t => if s = t then 1 else 0
    with hd
  have h3 (t) : ∑ s, e x s * d s t = 0 := by
    have h4 := h₀.countHom_apply he he x t
    rw [hx, map_zero, Finsupp.zero_apply] at h4
    have h5 : ε * ∑ s, e x s * d s t = 0 := by
      rw [Finset.mul_sum, h4]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h6 : ε ≠ 0 := fun h => by simp [h] at hε
    exact (mul_eq_zero.1 h5).resolve_left h6
  refine ⟨e.symm (Finsupp.equivFunOnFinite.symm fun t => ε * ∑ s, e x s * b s t), e.injective
    (Finsupp.ext fun t => ?_)⟩
  rw [h₂.countHom_apply he' he, map_add, Finsupp.add_apply, h₀.countHom_apply he he]
  simp only [h₁.countHom_apply he he', AddEquiv.apply_symm_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  have h4 (s t) : ∑ x, n s x * n' x t - (if s = t then 1 else 0) =
      ∑ x, d s x * b x t + ∑ x, b s x * d x t := by
    refine (congrFun₂ hb s t).symm.trans ?_
    rw [hd, ← OrbitEntries.differentialRight_eq_sum, ← OrbitEntries.differentialLeft_eq_sum]
    rfl
  have h5 {Y Z : Type} [Fintype Y] [Fintype Z] (f : Y → ℤ) (u : Y → Z → ℤ) (v : Z → ℤ) :
      ∑ s, f s * ∑ x, u s x * v x = ∑ x, (∑ s, f s * u s x) * v x := Matrix.dotProduct_mulVec f u v
  rw [← h5, Finset.sum_congr rfl fun s _ => congrArg (e x s * ·) (eq_add_of_sub_eq' (h4 s t))]
  simp only [mul_add, Finset.sum_add_distrib, h5, h3, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun s _ => by
      linear_combination -((∑ s', e x s' * b s' s) * d s t) * hε

end FarTopology.Excision
