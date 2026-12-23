/-
The index of the deformation operator on real one-forms of a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedIndex

/-!
# The index of real one-forms

On a four-manifold with cylindrical ends the operator `(d*, d⁺)` on real one-forms has an index for
the weights which fall slowly in the direction of the time.  The degree of the map of a bordism for
the canonical gradings is this index modulo two, up to the number of the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.HasSlope Φ φ c`: functions which are multiples of the time far out.
* `FurtherProofs.InstantonKnot.HasFormIndex Φ k`: the index is `k`.
* `FurtherProofs.InstantonKnot.MetricFrame.harmonicRank T`: the number of harmonic functions and
  one-forms on a closed three-manifold.

## Main results

* `FurtherProofs.InstantonKnot.HasFormIndex.eq_zero`: the index is zero if the outgoing end detects
  closed one-forms and the incoming one closed two-forms.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The number of independent harmonic functions and one-forms. -/
def MetricFrame.harmonicRank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    (T : MetricFrame I N 3) : ℕ :=
  finrank ℝ (LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*}

/-- Far out on the ends the derivative of `φ` in the direction of the time is `c`, and those along the
slices are zero. -/
def HasSlope (Φ : κ → T.End J) (φ : M → ℝ) (c : ℝ) : Prop :=
  ∃ R, ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 → ∀ i,
    frameDeriv T.frame i φ ((Φ k).map p) = (Pi.single 0 c : Fin 4 → ℝ) i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **The index of real one-forms** is `k`: the operator `(d*, d⁺)` has this index for all functions
`φ` which fall slowly in the direction of the time, on the one-forms whose products with the
exponential of `-φ` are of class `L²_1`. -/
def HasFormIndex (Φ : κ → T.End J) (k : ℤ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ φ (hφ : T.IsExponent φ), HasSlope Φ φ (-δ) →
    IsFredholm ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)) ∧
    ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index = k

/-- **The index is zero** if the outgoing end `p` detects closed one-forms and the incoming end `q`
closed two-forms. -/
theorem HasFormIndex.eq_zero [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
    [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J} {i : ℤ} (hi : HasFormIndex Φ i) (h : IsEndSystem τ Φ)
    {p q : κ} (hpq : p ≠ q) (hk : ∀ k, k = p ∨ k = q) (hc : ∀ k, ConnectedSpace (Φ k).Slice)
    (hp : (Φ p).sign = 1) (hq : (Φ q).sign = -1) (h1 : (Φ p).DetectsOneForms)
    (h2 : (Φ q).DetectsTwoForms) : i = 0 := by
  obtain ⟨δ₀, hδ₀, h3⟩ := hi
  obtain ⟨δ₁, hδ₁, h4⟩ := h.exists_bijective_weightTerm hpq hk hc h1 h2 ℝ
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ hδ₁)
  have h5 : HasSlope Φ (fun x => -δ * timeDifference τ Φ p q x) (-δ) := ⟨3, fun k P hP j => by
    rw [(h.isExponent_timeDifference p q).frameDeriv_const_mul, h.frameDeriv_timeDifference p q k hP]
    have h6 : (({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k) * (Φ k).sign = 1 := by
      obtain rfl | rfl := hk k
      · simp [hpq, hp]
      · simp [hpq.symm, hq]
    rw [h6, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp⟩
  obtain ⟨-, h6⟩ := h3 δ hδ (hδ'.trans_le (min_le_left _ _)) _
    ((h.isExponent_timeDifference p q).const_mul (-δ)) h5
  have h7 := h4 δ hδ (hδ'.trans_le (min_le_right _ _))
  rw [← h6]
  exact LinearEquiv.index_eq_zero (e := LinearEquiv.ofBijective _ h7)

end FurtherProofs.InstantonKnot
