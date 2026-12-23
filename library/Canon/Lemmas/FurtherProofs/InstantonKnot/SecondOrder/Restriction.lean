/-
Fredholm operators on smaller spaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# Fredholm operators on smaller spaces

An elliptic operator acts on sections of class `L²_1` and on those of class `L²_2`.  If solutions
of the equation are as regular as the right side allows, both operators are Fredholm, with the same
index, and one is onto if and only if the other is.

## Main definition

* `FurtherProofs.InstantonKnot.IsRegularRestriction i j D D'`: the operator `D'` is the
  restriction of the operator `D` to smaller spaces, and the equation is regular.

## Main results

* `FurtherProofs.InstantonKnot.IsRegularRestriction.isFredholm`,
  `FurtherProofs.InstantonKnot.IsRegularRestriction.index_eq`,
  `FurtherProofs.InstantonKnot.IsRegularRestriction.surjective_iff`: the comparison.
-/

open Function Module Set
open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.InstantonKnot

variable {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}

/-- The operator `D'` is the restriction of `D` along the injective maps `i` and `j`, and the
solutions of `D x = j y` are in the smaller space. -/
structure IsRegularRestriction (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (D : X →L[ℝ] Y)
    (D' : X' →L[ℝ] Y') : Prop where
  injective_left : Injective i
  injective_right : Injective j
  denseRange : DenseRange j
  apply_eq (x : X') : j (D' x) = D (i x)
  exists_eq {x : X} {y : Y'} : D x = j y → ∃ x', i x' = x

namespace IsRegularRestriction

variable (h : IsRegularRestriction i j D D')
include h

/-- The kernels agree. -/
noncomputable def kerEquiv : D'.ker ≃ₗ[ℝ] D.ker :=
  LinearEquiv.ofBijective (i.toLinearMap.restrict (p := D'.ker) (q := D.ker) fun x hx => by
      have hx : D' x = 0 := hx
      exact (h.apply_eq x).symm.trans (by rw [hx, map_zero]))
    ⟨fun x y hxy => Subtype.ext (h.injective_left (congrArg Subtype.val hxy)), fun x => by
      have hx : D x = 0 := x.2
      obtain ⟨x', hx'⟩ := h.exists_eq (x := x) (y := 0) (by rw [hx, map_zero])
      have h0 : j (D' x') = j 0 := by rw [h.apply_eq, hx', hx, map_zero]
      exact ⟨⟨x', h.injective_right h0⟩, Subtype.ext hx'⟩⟩

theorem range_eq : D'.range = D.range.comap j.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨i x, (h.apply_eq x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x', rfl⟩ := h.exists_eq (x := x) (y := y) hx
    exact ⟨x', h.injective_right ((h.apply_eq x').trans hx)⟩

/-- The restriction of an operator which is onto is onto. -/
theorem surjective (hs : Surjective D) : Surjective D' := fun y =>
  h.range_eq.ge (show j y ∈ D.range from hs (j y))

/-- The cokernels agree. -/
theorem nonempty_cokerEquiv (hD : D.IsFredholm) :
    Nonempty ((Y' ⧸ D'.range) ≃ₗ[ℝ] (Y ⧸ D.range)) := by
  have hc := hD.isClosed_range
  have : FiniteDimensional ℝ (Y ⧸ D.range) := hD.finite_coker
  let φ : (Y' ⧸ D'.range) →ₗ[ℝ] Y ⧸ D.range := D'.range.mapQ D.range j.toLinearMap h.range_eq.le
  refine ⟨LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.1 ?_, LinearMap.range_eq_top.1 ?_⟩⟩
  · refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    obtain ⟨y, rfl⟩ := D'.range.mkQ_surjective q
    have h1 : j y ∈ D.range := (Submodule.Quotient.mk_eq_zero _).1 hq
    exact (Submodule.Quotient.mk_eq_zero _).2 (h.range_eq.ge h1)
  · have h1 : DenseRange (D.range.mkQL ∘ j) :=
      D.range.mkQ_surjective.denseRange.comp h.denseRange D.range.mkQL.continuous
    have h2 : range (D.range.mkQL ∘ j) ⊆ φ.range := by
      rintro _ ⟨y, rfl⟩
      exact ⟨D'.range.mkQ y, rfl⟩
    have h3 : IsClosed (φ.range : Set (Y ⧸ D.range)) := φ.range.closed_of_finiteDimensional
    exact SetLike.coe_injective ((h1.closure_eq.symm.subset.trans
      (closure_minimal h2 h3)).antisymm' (subset_univ _))

/-- **The restriction is Fredholm.** -/
theorem isFredholm [CompleteSpace X'] [CompleteSpace Y'] (hD : D.IsFredholm) : D'.IsFredholm := by
  have := hD.finite_ker
  have : FiniteDimensional ℝ (Y ⧸ D.range) := hD.finite_coker
  obtain ⟨e⟩ := h.nonempty_cokerEquiv hD
  refine FloerAnalysis.isFredholm_of_semiFredholm h.kerEquiv.symm.finiteDimensional ?_
    e.symm.finiteDimensional
  rw [h.range_eq]
  exact hD.isClosed_range.preimage j.continuous

/-- **The index of the restriction.** -/
theorem index_eq (hD : D.IsFredholm) : D'.toLinearMap.index = D.toLinearMap.index := by
  obtain ⟨e⟩ := h.nonempty_cokerEquiv hD
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) h.kerEquiv.finrank_eq e.finrank_eq

/-- **The restriction is onto** if and only if the operator is. -/
theorem surjective_iff (hD : D.IsFredholm) : Surjective D' ↔ Surjective D := by
  obtain ⟨e⟩ := h.nonempty_cokerEquiv hD
  have h1 := e.toEquiv.subsingleton_congr
  rw [Submodule.Quotient.subsingleton_iff, Submodule.Quotient.subsingleton_iff] at h1
  exact LinearMap.range_eq_top.symm.trans (h1.trans LinearMap.range_eq_top)

end IsRegularRestriction

end FurtherProofs.InstantonKnot
