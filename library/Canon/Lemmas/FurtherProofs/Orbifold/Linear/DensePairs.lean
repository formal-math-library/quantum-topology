/-
Fredholm operators which correspond on dense sets.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Fredholm operators which correspond on dense sets

Two Fredholm operators act on different spaces, and their values correspond.  Both spaces are mapped
to a third one, and for dense sets of arguments there are arguments of the other operator with the
same value, whose images agree up to a closed subspace.  Then the operators have the same index.

## Main results

* `FurtherProofs.Orbifold.exists_eq_of_dense`: equations which can be solved on a dense set.
* `FurtherProofs.Orbifold.index_eq_of_dense`: **the index is the same**.
-/

open Set Function Module

namespace FurtherProofs.Orbifold

variable {X X' Y Y' Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A Fredholm operator has a continuous right inverse on its range. -/
private theorem exists_apply_eq {L : X →L[ℝ] Y} (hL : L.IsFredholm) :
    ∃ R : Y →L[ℝ] X, ∀ x, L (R (L x)) = L x := by
  obtain ⟨p⟩ := hL.nonempty_fredholmPackage
  refine ⟨p.quasiInverse, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : p.decCodom.X₁, y = L x := ⟨⟨L x, p.range_eq ▸ ⟨x, rfl⟩⟩, rfl⟩
  rw [← hy]
  exact (DFunLike.congr_fun p.eq_equiv _).trans
    (by simp [ContinuousLinearMap.FredholmPackage.quasiInverse])

/-- If an equation for a Fredholm operator with one further condition can be solved for a dense set
of right sides, then it can be solved for all. -/
theorem exists_eq_of_dense {L : X →L[ℝ] Y} (hL : L.IsFredholm) {a : X →L[ℝ] Q} {b : X' →L[ℝ] Y}
    {c : X' →L[ℝ] Q} (h : Dense {z | ∃ x, L x = b z ∧ a x = c z}) (z : X') :
    ∃ x, L x = b z ∧ a x = c z := by
  obtain ⟨R, hR⟩ := exists_apply_eq hL
  have h1 : FiniteDimensional ℝ L.ker := hL.finite_ker
  have h2 : IsClosed {z | b z ∈ L.range ∧ c z - a (R (b z)) ∈ L.ker.map (a : X →ₗ[ℝ] Q)} :=
    (hL.isClosed_range.preimage b.continuous).inter
      ((Submodule.closed_of_finiteDimensional _).preimage (by fun_prop))
  obtain ⟨⟨x, hx⟩, k, hk, h3⟩ := closure_minimal (fun z hz => by
    obtain ⟨x, hx, hx'⟩ := hz
    refine ⟨⟨x, hx⟩, x - R (b z), ?_, by simp [hx']⟩
    show L _ = 0
    rw [map_sub, ← hx, hR, sub_self]) h2 (h z)
  have h4 : L (R (b z)) = b z := (congrArg (fun y => L (R y)) hx).symm.trans ((hR x).trans hx)
  refine ⟨R (b z) + k, by rw [map_add, h4, show L k = 0 from hk, add_zero], ?_⟩
  rw [map_add, show a k = c z - a (R (b z)) from h3, add_sub_cancel]

private theorem finrank_map_ker {L : X →L[ℝ] Y} {a : X →L[ℝ] Q}
    (ha : ∀ x, L x = 0 → a x = 0 → x = 0) :
    finrank ℝ (L.toLinearMap.ker.map (a : X →ₗ[ℝ] Q)) = finrank ℝ L.toLinearMap.ker := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (ha x x.2 hx))

private theorem index_eq_aux {L : X →L[ℝ] Y} {L' : X' →L[ℝ] Y'} (hL : L.IsFredholm)
    (hL' : L'.IsFredholm) {V : Y ≃L[ℝ] Y'} {a : X →L[ℝ] Q} {a' : X' →L[ℝ] Q}
    (h : Dense {x' | ∃ x, V (L x) = L' x' ∧ a x = a' x'})
    (h' : Dense {x | ∃ x', L' x' = V (L x) ∧ a' x' = a x})
    (ha : ∀ x, L x = 0 → a x = 0 → x = 0) (ha' : ∀ x, L' x = 0 → a' x = 0 → x = 0) :
    (Surjective L' ↔ Surjective L) ∧ L'.toLinearMap.index = L.toLinearMap.index := by
  have h0 (x' : X') : ∃ x, L x = V.symm (L' x') ∧ a x = a' x' :=
    exists_eq_of_dense hL (b := (V.symm : Y' →L[ℝ] Y) ∘L L') (h.mono fun x' hx' => by
      obtain ⟨x, hx, h1⟩ := hx'
      exact ⟨x, (V.symm_apply_apply _).symm.trans (congrArg V.symm hx), h1⟩) x'
  have h0' (x : X) : ∃ x', L' x' = V (L x) ∧ a' x' = a x :=
    exists_eq_of_dense hL' (b := (V : Y →L[ℝ] Y') ∘L L) h' x
  have h1 : L.range.map (V : Y →ₗ[ℝ] Y') = L'.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨x', hx', -⟩ := h0' x
      exact ⟨x', hx'⟩
    · rintro _ ⟨x', rfl⟩
      obtain ⟨x, hx, -⟩ := h0 x'
      exact ⟨V.symm (L' x'), ⟨x, hx⟩, V.apply_symm_apply _⟩
  have h2 : L.toLinearMap.ker.map (a : X →ₗ[ℝ] Q) = L'.toLinearMap.ker.map (a' : X' →ₗ[ℝ] Q) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', h3⟩ := h0' x
      exact ⟨x', hx'.trans ((congrArg V hx).trans V.map_zero), h3⟩
    · rintro _ ⟨x', hx', rfl⟩
      obtain ⟨x, hx, h3⟩ := h0 x'
      exact ⟨x, hx.trans ((congrArg V.symm hx').trans V.symm.map_zero), h3⟩
  have h3 : (Y ⧸ L.toLinearMap.range) ≃ₗ[ℝ] Y' ⧸ L'.toLinearMap.range :=
    Submodule.Quotient.equiv _ _ V.toLinearEquiv h1
  refine ⟨?_, ?_⟩
  · rw [← L.coe_coe, ← L'.coe_coe, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
      ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
    exact h3.toEquiv.subsingleton_congr.symm
  · rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, ← finrank_map_ker ha,
      ← finrank_map_ker ha', h2, h3.finrank_eq]

/-- **Operators which correspond on dense sets** up to a closed subspace of a third space have the
same index, if no elements of the kernels lie in this subspace. -/
theorem index_eq_of_dense {L : X →L[ℝ] Y} {L' : X' →L[ℝ] Y'} (hL : L.IsFredholm)
    (hL' : L'.IsFredholm) {V : Y ≃L[ℝ] Y'} {a : X →L[ℝ] Q} {a' : X' →L[ℝ] Q} {S : Submodule ℝ Q}
    (hS : IsClosed (S : Set Q)) (h : Dense {x' | ∃ x, V (L x) = L' x' ∧ a x - a' x' ∈ S})
    (h' : Dense {x | ∃ x', L' x' = V (L x) ∧ a' x' - a x ∈ S})
    (ha : ∀ x, L x = 0 → a x ∈ S → x = 0) (ha' : ∀ x, L' x = 0 → a' x ∈ S → x = 0) :
    (Surjective L' ↔ Surjective L) ∧ L'.toLinearMap.index = L.toLinearMap.index := by
  have := hS
  refine index_eq_aux hL hL' (Q := Q ⧸ S) (V := V) (a := S.mkQL ∘L a) (a' := S.mkQL ∘L a')
    (h.mono ?_) (h'.mono ?_) ?_ ?_
  · rintro x' ⟨x, hx, h1⟩
    exact ⟨x, hx, (Submodule.Quotient.eq S).2 h1⟩
  · rintro x ⟨x', hx, h1⟩
    exact ⟨x', hx, (Submodule.Quotient.eq S).2 h1⟩
  · exact fun x hx h1 => ha x hx ((Submodule.Quotient.mk_eq_zero S).1 h1)
  · exact fun x hx h1 => ha' x hx ((Submodule.Quotient.mk_eq_zero S).1 h1)

end FurtherProofs.Orbifold
