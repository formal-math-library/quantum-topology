/-
The matrices of slices and bordisms have degrees modulo two.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MatrixDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.EndParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn

/-!
# Degrees of the matrices of slices and bordisms

The differential of the chains of a slice changes the degree modulo two, and the operators of points
and surfaces keep it.  The map of a bordism has a degree: the spectral flow between critical
connections of a slice is the difference of their degrees, and so the index on a model is the sum of
the degrees of the limits and of a constant.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.parity_of_differential_ne_zero`,
  `parity_of_surfaceMatrix_ne_zero`, `parity_of_pointMatrix_ne_zero`
* `FurtherProofs.InstantonKnot.FloerSlice.intCast_hessianFlow`
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.exists_degree`
-/

open Set InstantonFloer.Admissible GaugeAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace FloerSlice

variable {N : FloerSlice} {s t : N.Generator}

/-- An operator which counts trajectories of index `k` changes the degree by `k`. -/
private theorem parity_eq_add {n : N.Generator → N.Generator → ℂ} {k : ℤ}
    (hn : N.orientation.trajectories s t k = ∅ → n s t = 0)
    (h : N.matrix (operatorOfMatrix n) s t ≠ 0) : N.parity t = N.parity s + k :=
  OrientationData.IsParity.eq_add N.marked.isTransverseCurve N.isParity <|
    nonempty_iff_ne_empty.2 fun h1 => h <| by
      rw [matrix, AdmissibleFloer.operatorOfMatrix_single_apply, hn h1, mul_zero]

/-- **The differential** changes the degree. -/
theorem parity_of_differential_ne_zero (h : N.differential s t ≠ 0) :
    N.parity t = N.parity s + 1 :=
  (parity_eq_add (k := 1) (fun h1 => by
    simp [OrientationData.count, OrientationData.signedCount, InstantonFloer.Closed.signedSum, h1])
      h).trans (by simp)

/-- A form of even degree gives an operator which keeps the degree. -/
private theorem parity_eq {k : ℕ} (hk : Even k) {Ω}
    (h : N.matrix (N.orientation.capOperator (k := k) Ω) s t ≠ 0) : N.parity t = N.parity s := by
  have h1 := parity_eq_add (k := k) (fun h1 => ?_) h
  · rwa [Int.cast_natCast, hk.natCast_zmod_two, add_zero] at h1
  · split_ifs with h2
    · rw [OrientationData.eq_zero_of_isClassIntegral h1 h2.choose_spec, Complex.ofReal_zero]
    · rfl

/-- The operator of a surface keeps the degree. -/
theorem parity_of_surfaceMatrix_ne_zero {θ : N.Space → ℂ} (h : N.surfaceMatrix θ s t ≠ 0) :
    N.parity t = N.parity s :=
  parity_eq even_two h

/-- The operator of a point keeps the degree. -/
theorem parity_of_pointMatrix_ne_zero (h : N.pointMatrix s t ≠ 0) : N.parity t = N.parity s :=
  parity_eq (by decide) h

variable (N)

/-- The degrees are the canonical ones up to a constant. -/
private theorem exists_parity_eq : ∃ (ε : N.Generator → ZMod 2) (c : ZMod 2),
    IsCanonicalParity N.orientation ε ∧ ∀ x, N.parity x = ε x + c := by
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity N.orientation
  obtain ⟨c, hc⟩ := exists_eq_add_of_isParity
    (N.orientation.exists_hasParityDifference N.marked.isTransverseCurve)
    (isParity_of_isCanonicalParity hε) N.isParity
  exact ⟨ε, c, hε, hc⟩

/-- **The spectral flow** between critical connections is the difference of their degrees. -/
theorem intCast_hessianFlow (b b' : {b // N.datum.term.IsCritical b}) :
    (N.datum.term.hessianFlow b.2.1 b'.2.1 : ZMod 2) =
      N.parity (N.classEquiv ⟦b'⟧) - N.parity (N.classEquiv ⟦b⟧) := by
  obtain ⟨ε, c, hε, hc⟩ := N.exists_parity_eq
  rw [hc, hc, add_sub_add_right_eq_sub]
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  obtain ⟨s, hs⟩ := (N.isOfLine hP).exists_isUnitSection
  obtain ⟨a, ha, hs⟩ : ∃ a, N.datum.bundle.IsConnection a ∧ N.datum.bundle.IsParallelUnit a s :=
    hs.exists_isParallelUnit
  obtain ⟨γ, h1, h2⟩ := ((N.eventually_intCast_eq_add_one hε b ha hs).and
    (N.eventually_intCast_eq_add_one hε b' ha hs)).exists
  have h3 : IsSliceFlow pairSymbol (N.datum.term.hessian b.2.1) (N.datum.term.hessian b'.2.1)
      (N.datum.term.hessianFlow b.2.1 b'.2.1) :=
    ⟨_, _, (N.datum.term.exists_isExtension_hessian b.2.1).choose_spec,
      (N.datum.term.exists_isExtension_hessian b'.2.1).choose_spec, rfl⟩
  obtain ⟨K, hK⟩ := (0 : SliceTerm N.datum.bundle).exists_isExtension_hessian ha
  have h4 : (0 : SliceTerm N.datum.bundle).hessian ha = N.datum.bundle.hessian ha.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  obtain ⟨L, hL⟩ := N.datum.term.exists_isExtension_hessian b.2.1
  have h5 : IsSliceFlow pairSymbol (N.datum.bundle.hessian ha.1 - γ • LinearMap.id)
    (N.datum.term.hessian b.2.1) _ := ⟨_, L, (h4 ▸ hK).sub_smul γ, hL, rfl⟩
  have h6 := h5.add N.datum.bundle.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol ((QuaternionBundle.isSymmetric_hessian _).sub (.smul (by simp) .id))
      (SliceTerm.isSymmetric_hessian _) (SliceTerm.isSymmetric_hessian _) h3
  have h7 := h1 _ h5
  have h8 := h2 _ h6
  rw [Int.cast_add, h7] at h8
  linear_combination h8

end FloerSlice

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'}

/-- **The map of a bordism has a degree.** -/
theorem IsMatrix.exists_degree {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' c}
    (h : IsMatrix o₀ X r r' c) :
    ∃ s : ZMod 2, ∀ x y, c x y ≠ 0 → ∑ k, degrees y k = ∑ i, degrees x i + s := by
  obtain ⟨m, P, R, hP, h⟩ := h.exists_model
  obtain ⟨s, hs⟩ := m.ends.exists_index_eq_add_sum (fun e => (Sum.elim N N' e).isRegular)
    (d := endParity N N') (fun e => (Sum.elim N N' e).intCast_hessianFlow) ⟨R, hP⟩
  exact ⟨s, fun x y hxy => sum_degrees_eq <| h x y hxy _ fun A C R' hA hb hC hR =>
    (hs (limits x y) hA hb hC hR).trans (add_comm _ _)⟩

end Bordism

end FurtherProofs.InstantonKnot
