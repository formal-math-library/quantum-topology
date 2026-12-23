/-
Static operators on isomorphic spaces of values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns

/-!
# Limits which correspond to each other

An isomorphism of the spaces of values takes the operator `R⁻¹` to `R'⁻¹` up to a term.  Then static
operators for `R` correspond to such for `R'`, and so do the paths of them which lead to complex
linear ones.

## Main results

* `FurtherProofs.InstantonKnot.HasCommutator.isInvertible`: **static operators** which correspond
  to invertible ones.
* `FurtherProofs.InstantonKnot.IsLinearPath.of_hasCommutator`: **paths** of static operators which
  lead to complex linear ones.
-/

open Function MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}

private theorem zero_compLpL (f : SquarePaths H) : (0 : H →L[ℝ] H').compLpL 2 volume f = 0 := by
  simpa using add_compLpL_apply (0 : H →L[ℝ] H') 0 f

private theorem id_compLpL (f : SquarePaths H) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume f = f :=
  Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)

namespace HasCommutator

variable {Z Z' : H →L[ℝ] H'}

private theorem apply_add (h : HasCommutator R R' Z Z') (f : SquarePaths H) :
    R' (Z.compLpL 2 volume f + Z'.compLpL 2 volume (R f)) = Z.compLpL 2 volume (R f) := by
  rw [map_add, ← h f, add_sub_cancel]

/-- Isomorphisms of the unknowns. -/
private theorem apply_apply {Y Y' : H' →L[ℝ] H} (h : HasCommutator R R' Z Z')
    (h' : HasCommutator R' R Y Y') (hYZ : Y ∘L Z = .id ℝ H) (hR : Injective R) (hR' : DenseRange R)
    (f : SquarePaths H) :
    Y.compLpL 2 volume (Z.compLpL 2 volume f + Z'.compLpL 2 volume (R f)) +
      Y'.compLpL 2 volume (R' (Z.compLpL 2 volume f + Z'.compLpL 2 volume (R f))) = f := by
  have h1 : Y' ∘L Z + Y ∘L Z' = 0 := (hYZ ▸ h'.comp h).eq hR' hR fun f => by
    rw [id_compLpL, id_compLpL, zero_compLpL, map_zero, sub_self]
  have h2 := congrArg (fun T : H →L[ℝ] H => T.compLpL 2 volume (R f)) h1
  have h3 := congrArg (fun T : H →L[ℝ] H => T.compLpL 2 volume f) hYZ
  simp only [add_compLpL_apply, ← compLpL_compLpL, zero_compLpL, id_compLpL] at h2 h3
  rw [h.apply_add, map_add, h3, add_assoc, add_comm (Y.compLpL 2 volume _), h2, add_zero]

private theorem isInvertible_unknowns {Y Y' : H' →L[ℝ] H} (h : HasCommutator R R' Z Z')
    (h' : HasCommutator R' R Y Y') (hYZ : Y ∘L Z = .id ℝ H) (hZY : Z ∘L Y = .id ℝ H')
    (hR : Injective R) (hR' : Injective R') (hRd : DenseRange R) (hRd' : DenseRange R') :
    (Z.compLpL 2 volume + Z'.compLpL 2 volume ∘L R).IsInvertible := by
  have h1 := h.apply_apply h' hYZ hR hRd
  have h2 := h'.apply_apply h hZY hR' hRd'
  refine .of_inverse (g := Y.compLpL 2 volume + Y'.compLpL 2 volume ∘L R')
    (ContinuousLinearMap.ext fun g => ?_) (ContinuousLinearMap.ext fun f => ?_)
  · simp only [ContinuousLinearMap.comp_apply, add_apply]
    exact h2 g
  · simp only [ContinuousLinearMap.comp_apply, add_apply]
    exact h1 f

/-- **Static operators** with limits which correspond to each other. -/
theorem isInvertible {L : H ≃L[ℝ] H'} {X : H →L[ℝ] H'} {X' : H' →L[ℝ] H}
    (h : HasCommutator R R' L X) (h' : HasCommutator R' R L.symm X') (hR : Injective R)
    (hR' : Injective R') (hRd : DenseRange R) (hRd' : DenseRange R') {β : H →L[ℝ] H}
    {β' : H' →L[ℝ] H'} (hβ : β' ∘L L + X = L ∘L β)
    (hi : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator R' (.const ℝ β')).IsInvertible := by
  obtain ⟨U, hU⟩ := h.isInvertible_unknowns h' (ContinuousLinearMap.ext L.symm_apply_apply)
    (ContinuousLinearMap.ext L.apply_symm_apply) hR hR' hRd hRd'
  have h1 (f : SquarePaths H) : greenOperator R' (.const ℝ β') (U f) =
      pathEquiv L (greenOperator R (.const ℝ β) f) := by
    have h1 : U f = (L : H →L[ℝ] H').compLpL 2 volume f + X.compLpL 2 volume (R f) :=
      DFunLike.congr_fun hU f
    have h2 := h.apply_add f
    have h3 := congrArg (fun T : H →L[ℝ] H' => T.compLpL 2 volume (R f)) hβ
    simp only [add_compLpL_apply, ← compLpL_compLpL] at h3
    rw [← h1] at h2
    have h4 : greenOperator R' (.const ℝ β') (U f) = U f + β'.compLpL 2 volume (R' (U f)) :=
      congrArg (U f + ·) (fibreMul_const β' _)
    have h5 : greenOperator R (.const ℝ β) f = f + β.compLpL 2 volume (R f) :=
      congrArg (f + ·) (fibreMul_const β _)
    have h6 : pathEquiv L (f + β.compLpL 2 volume (R f)) = (L : H →L[ℝ] H').compLpL 2 volume f +
        (L : H →L[ℝ] H').compLpL 2 volume (β.compLpL 2 volume (R f)) := map_add _ _ _
    rw [h4, h5, h6, h2, h1, ← h3]
    abel
  obtain ⟨e, he⟩ := hi
  refine ⟨(U.symm.trans e).trans (pathEquiv L), ContinuousLinearMap.ext fun g => ?_⟩
  obtain ⟨f, rfl⟩ := U.surjective g
  refine Eq.trans ?_ (h1 f).symm
  rw [← he]
  exact congrArg (fun f => pathEquiv L (e f)) (U.symm_apply_apply f)

end HasCommutator

variable {J C : H →L[ℝ] H} {J' C' : H' →L[ℝ] H'}

/-- The conjugates of limits which correspond to each other. -/
private theorem conjugateTerm_comp_add {L : H ≃L[ℝ] H'} {X : H →L[ℝ] H'}
    (hJ : J' ∘L J' = -.id ℝ H') (hJL : J' ∘L L = L ∘L J)
    (hC : C' ∘L L + J' ∘L X = X ∘L J + L ∘L C) {β : H →L[ℝ] H} {β' : H' →L[ℝ] H'}
    (hβ : β' ∘L L + X = L ∘L β) :
    conjugateTerm J' C' β' ∘L L + X = L ∘L conjugateTerm J C β := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 (v : H') : J' (J' v) = -v := DFunLike.congr_fun hJ v
  have h2 (v : H) : J' (L v) = L (J v) := DFunLike.congr_fun hJL v
  have h3 (v : H) : C' (L v) + J' (X v) = X (J v) + L (C v) := DFunLike.congr_fun hC v
  have h4 (v : H) : β' (L v) + X v = L (β v) := DFunLike.congr_fun hβ v
  have h5 := congrArg J' (h3 v)
  have h6 := congrArg J' (h4 (J v))
  simp only [map_add, h1, h2] at h5 h6
  change -(J' (β' (J' (L v))) + J' (C' (L v))) + X v = L (-(J (β (J v)) + J (C v)))
  rw [h2, map_neg, map_add]
  linear_combination (norm := abel) -h5 - h6

/-- **Paths of limits** which correspond to each other.  The isomorphisms of the values may move. -/
theorem IsLinearPath.of_hasCommutator {p : unitInterval → H →L[ℝ] H}
    {p' : unitInterval → H' →L[ℝ] H'} (hp : IsLinearPath R J C p) (hJ : IsComplexFor R J C)
    (hJ' : IsComplexFor R' J' C') (hR : Injective R) (hR' : Injective R') (hRd : DenseRange R)
    (hRd' : DenseRange R') {L : unitInterval → H ≃L[ℝ] H'} {X : unitInterval → H →L[ℝ] H'}
    {X' : unitInterval → H' →L[ℝ] H} (h : ∀ z, HasCommutator R R' (L z) (X z))
    (h' : ∀ z, HasCommutator R' R (L z).symm (X' z)) (hJL : J' ∘L L 1 = L 1 ∘L J)
    (hc : Continuous p') (hp' : ∀ z, p' z ∘L L z + X z = L z ∘L p z) :
    IsLinearPath R' J' C' p' where
  continuous := hc
  isInvertible z := (h z).isInvertible (h' z) hR hR' hRd hRd' (hp' z) (hp.isInvertible z)
  conjugateTerm_one := by
    have hC : C' ∘L L 1 + J' ∘L X 1 = X 1 ∘L J + L 1 ∘L C :=
      (hJL ▸ HasCommutator.comp hJ'.comm (h 1)).eq hRd hR' ((h 1).comp hJ.comm)
    have h1 := conjugateTerm_comp_add hJ'.comp_self hJL hC (hp' 1)
    rw [hp.conjugateTerm_one, ← hp', add_left_inj] at h1
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (L 1).surjective v
    exact DFunLike.congr_fun h1 v

end FurtherProofs.InstantonKnot
