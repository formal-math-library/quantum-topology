/-
The sides of a based three-manifold upside down.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Opposite

/-!
# The other side

The upper side of a splitting of a Morse function on a three-manifold is the lower side of one of
the negative function: at a non-degenerate critical point the second derivative is positive on a
plane exactly when that of the negative function is not. So the complement of the closure of a side
of a based manifold is a side. A bend of a side in a chart is a bend of the other side in the chart
upside down.

## Main definitions

* `FurtherProofs.FloerNaturality.otherSide`: the other side.
* `FurtherProofs.FloerNaturality.turnedChart`: a chart upside down.

## Main results

* `FurtherProofs.FloerNaturality.isSplitting_neg`: splittings of the negative function.
* `FurtherProofs.FloerNaturality.isBendIn_turnedChart`: bends of the other side.
-/

noncomputable section

open Set Metric Filter FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon Canon.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Splittings of the negative function -/

section Splitting

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f h : M → ℝ} {X : M → E3}

/-- The low critical points of the negative of a Morse function are the others. -/
theorem isLowCritical_neg_iff (hf : IsMorseFunction (𝓡 3) f) {p : M}
    (hp : IsCriticalPoint (𝓡 3) f p) :
    IsLowCritical (fun x => -f x) p ↔ ¬IsLowCritical f p := by
  obtain ⟨i, e, hi, -, A, hA⟩ := hf.exists_isNormalChart hp
  have hneg : chartHessian (𝓡 3) (fun x => -f x) p = -chartHessian (𝓡 3) f p := by
    have h1 : fderiv ℝ ((fun x => -f x) ∘ (extChartAt (𝓡 3) p).symm) =
        -fderiv ℝ (f ∘ (extChartAt (𝓡 3) p).symm) := funext fun _ => fderiv_neg
    rw [chartHessian, chartHessian, h1, fderiv_neg]
  rw [isLowCritical_iff_le_one hp hi hA, isLowCritical_iff_le_one (isCriticalPoint_neg_iff.2 hp)
    (Nat.sub_le 3 i) (A := A.trans (revCoords 3)) fun v => ?_]
  · omega
  · rw [hneg, neg_apply, neg_apply, hA, ← mul_neg, morseForm, morseForm, ← Finset.sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
    simp [morseSign_sub, revCoords_apply]

/-- The negative of a splitting of a Morse function is one of the negative function. -/
theorem isSplitting_neg (hf : IsMorseFunction (𝓡 3) f) (hs : IsSplitting f X h) :
    IsSplitting (fun x => -f x) (fun x => -X x) fun x => -h x where
  pseudoGradient := hs.pseudoGradient.opposite
  cut := hs.cut.opposite
  neg_iff p hp := by
    have hp' := isCriticalPoint_neg_iff.1 hp
    have h0 := hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp')
    rw [isLowCritical_neg_iff hf hp', ← hs.neg_iff p hp', neg_lt_zero, not_lt,
      le_iff_lt_or_eq, or_iff_left h0.symm]

/-- The complement of the closure of the lower side of a cut is its upper side. -/
theorem compl_closure_of_isSplitting [T2Space M] [CompactSpace M] (hs : IsSplitting f X h) :
    (closure {x | h x < 0})ᶜ = {x | -h x < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  have hc : closure {x | h x < 0} = {x | h x ≤ 0} := Subset.antisymm
    (closure_minimal (fun x (hx : h x < 0) => hx.le)
      (isClosed_le hs.cut.contMDiff.continuous continuous_const))
    fun x hx => mem_closure_of_cut hs.cut hφ hx
  ext x
  simp [hc]

/-- The complement of the closure of a splitting set of a Morse function is one of the negative
function. -/
theorem isSplittingSet_compl_closure [T2Space M] [CompactSpace M] (hf : IsMorseFunction (𝓡 3) f)
    {U : Set M} (hU : IsSplittingSet f U) : IsSplittingSet (fun x => -f x) (closure U)ᶜ := by
  obtain ⟨X, h, hs, rfl⟩ := hU
  exact ⟨_, _, isSplitting_neg hf hs, (compl_closure_of_isSplitting hs).symm⟩

end Splitting

/-! ### The other side -/

section Side

variable {X : BasedThreeManifold} {U V : BasedSide X}

/-- A side is the complement of the closure of the other side. -/
theorem compl_closure_compl_closure (U : BasedSide X) :
    (closure (closure U.carrier)ᶜ)ᶜ = U.carrier := by
  obtain ⟨g, hg, Z, h, hs, hU⟩ := U.exists_isSplittingSet
  rw [← hU, compl_closure_of_isSplitting hs, compl_closure_of_isSplitting (isSplitting_neg hg hs)]
  simp

/-- **The other side** of the splitting surface. -/
def otherSide (U : BasedSide X) : BasedSide X where
  carrier := (closure U.carrier)ᶜ
  exists_isSplittingSet :=
    let ⟨_, hg, hs⟩ := U.exists_isSplittingSet
    ⟨_, hg.neg, isSplittingSet_compl_closure hg hs⟩
  mem_frontier := by
    have hU := compl_closure_compl_closure U
    have hw := U.mem_frontier
    rw [← hU, frontier_compl] at hw
    exact frontier_closure_subset hw

/-- Turning twice gives the side back. -/
@[simp]
theorem otherSide_otherSide (U : BasedSide X) : otherSide (otherSide U) = U :=
  BasedSide.ext (compl_closure_compl_closure U)

/-- A diffeomorphism carries the other side along. -/
theorem image_otherSide {d : BasedDiffeomorphism X X}
    (h : d.toDiffeomorph '' U.carrier = V.carrier) :
    d.toDiffeomorph '' (otherSide U).carrier = (otherSide V).carrier := by
  show d.toDiffeomorph '' (closure U.carrier)ᶜ = (closure V.carrier)ᶜ
  rw [← h]
  exact (image_compl_eq d.toDiffeomorph.bijective).trans
    (congrArg compl (d.toDiffeomorph.toHomeomorph.image_closure _))

end Side

/-! ### Bends upside down -/

section Bend

/-- The coordinates `(-x, z, y)`. -/
def turn : Space ≃ₗᵢ[ℝ] Space :=
  let L : Space ≃ₗ[ℝ] Space :=
    { toFun := fun p => !₂[-p 0, p 2, p 1]
      invFun := fun p => !₂[-p 0, p 2, p 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }
  { L with
    norm_map' := fun p => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [L, Fin.sum_univ_three]
      ring }

theorem turn_apply (p : Space) : turn p = !₂[-p 0, p 2, p 1] := rfl

/-- Turning twice changes nothing. -/
theorem turn_turn (p : Space) : turn (turn p) = p := turn.symm_apply_apply p

/-- The model without critical points upside down. -/
theorem flat_turn (p : Space) : flat 1 (-1) (turn p) = -flat 1 (-1) p := by
  simp [flat, turn_apply]
  ring

/-- The model of a birth upside down. -/
theorem height_turn (m : ℝ) (p : Space) : height 1 (-1) m (turn p) = -height 1 (-1) m p := by
  have hc : coeff m (turn p) = coeff m p := by simp only [coeff, cutoff, turn.norm_map]
  rw [height, height, hc]
  simp [turn_apply]
  ring

variable {M : Type*} [TopologicalSpace M]

/-- A chart upside down. -/
def turnedChart (ψ : OpenPartialHomeomorph M Space) : OpenPartialHomeomorph M Space :=
  ψ.transHomeomorph turn.toHomeomorph

variable {ψ : OpenPartialHomeomorph M Space} {U V : Set M}

theorem turnedChart_apply (x : M) : turnedChart ψ x = turn (ψ x) := rfl

/-- Turning twice gives the chart back. -/
theorem turnedChart_turnedChart : turnedChart (turnedChart ψ) = ψ := by
  refine OpenPartialHomeomorph.ext _ _ (fun x => turn_turn _) (fun p => ?_) rfl
  exact congrArg ψ.symm (turn.symm_apply_apply p)

/-- **A bend of a side is a bend of the other side**, in the chart upside down. -/
theorem isBendIn_turnedChart [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (h : IsBendIn ψ U V) :
    IsBendIn (turnedChart ψ) (closure U)ᶜ (closure V)ᶜ where
  mem_maximalAtlas := transHomeomorph_mem_maximalAtlas_of_contDiff h.mem_maximalAtlas _
    turn.contDiff turn.symm.contDiff
  closedBall_subset p hp := by
    show turn.symm p ∈ ψ.target
    exact h.closedBall_subset (by simpa [turn.symm.norm_map] using hp)
  mem_iff x hx := by
    have h1 := Bridge.Stable.mem_closure_iff_nonpos h.mem_maximalAtlas (contDiff_flat 1 (-1))
      (fun p _ => Bridge.Stable.fderiv_flat_ne_zero p) (fun y hy => (h.mem_iff y hy).1) hx
    have h2 := Bridge.Stable.mem_closure_iff_nonpos h.mem_maximalAtlas (contDiff_height 1 (-1) 0)
      (fun p hp => Bridge.Stable.fderiv_height_ne_zero hp) (fun y hy => (h.mem_iff y hy).2) hx
    rw [turnedChart_apply, flat_turn, height_turn, neg_lt_zero, neg_lt_zero, ← not_le, ← not_le]
    exact ⟨not_congr h1, not_congr h2⟩
  mem_iff_of_notMem x hx := by
    have hball : closedBall (0 : Space) 46 ⊆ ψ.target :=
      (closedBall_subset_closedBall (by norm_num)).trans h.closedBall_subset
    have hC : IsClosed (ψ.symm '' closedBall 0 46) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hball)).isClosed
    have hxC : x ∉ ψ.symm '' closedBall 0 46 := by
      rintro ⟨p, hp, rfl⟩
      exact hx (ψ.map_target (hball hp))
    refine not_congr ?_
    simp only [mem_closure_iff_frequently]
    refine frequently_congr ((hC.isOpen_compl.eventually_mem hxC).mono fun y hy => ?_)
    exact Bridge.Stable.mem_iff_of_notMem_core h.mem_iff h.mem_iff_of_notMem fun hys =>
      le_of_not_gt fun hlt => hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩

end Bend

end FurtherProofs.FloerNaturality

end
