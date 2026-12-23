/-
Detection of the cokernel on manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap

/-!
# Detection on manifolds with ends

Let further perturbations detect the coclosed forms on some slices of each end.  Then a form
orthogonal to them and to the range of the linearised equation at a solution is zero on the ends.
So it is zero if the equation has unique continuation from the ends.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eq_zero_of_detects`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **Detection on a manifold with ends.** -/
theorem QuaternionBundle.Ends.eq_zero_of_detects (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Z : M → Set M} (hZ : ∀ k x, ∀ y ∈ Z x,
      x ∈ (W.endAt k).map.target ∨ y ∈ (W.endAt k).map.target →
      x ∈ (W.endAt k).map.target ∧ y ∈ (W.endAt k).map.target ∧
        ((W.endAt k).map.symm y).1 = ((W.endAt k).map.symm x).1)
    (hc : F.HasContinuation Z {x | 0 < W.time x})
    {P : Perturbation F} (hP : F.DependsOn Z P.toFun) (hA : F.IsSolution P.toFun A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0)
    (h : ∀ k, ∃ a b, a < b ∧ (∀ t ∈ Ioo a b, 0 < ε k * t) ∧
      P.IsSymmetricOn ((W.endAt k).map '' (Prod.fst ⁻¹' Ioo a b)) ∧
      ∃ (𝓣 : Set (SliceTerm (N k).bundle)) (β : ℕ → ℝ → ℝ), DeterminesOn β (Ioo a b) ∧
        (∀ t ∈ Ioo a b, ∀ c, (N k).bundle.IsConnection c →
          (∀ y, (N k).bundle.divergence c y + ∑ i, ⁅(W.toEnd k).slice A t y i, c y i⁆ = 0) →
          (∀ S ∈ 𝓣, ∫ y, ⟪S.toFun ((W.toEnd k).slice A t) y, c y⟫ ∂(N k).frame.volume = 0) →
            c = 0) ∧
        ∀ S ∈ 𝓣, ∀ j, ∃ Q : Perturbation F,
          (W.toEnd k).IsWeightedTerm S (β j) {t | 0 < ε k * t} Q.toFun ∧
            (∃ K, IsCompact K ∧ ∀ x ∉ K ∩ (W.endAt k).map.target, Q.toFun A x = 0) ∧
              ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂T.volume = 0) : p = 0 := by
  have hτ := W.isEndSystem
  obtain ⟨R, hR⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryValues
  have h1 (k : κ) : ∀ᵐ x ∂T.volume, x ∈ (W.endAt k).map.target → p x = 0 := by
    obtain ⟨a, b, hab, hab0, hs, 𝓣, β, hβ, h𝓣, h0⟩ := h k
    exact (W.toEnd k).ae_eq_zero_of_detects (hZ k) hP hτ.isExhaustion hR (fun U hU hne =>
      hτ.volume_eq_top hU (hM U hU hne)) hA hb hC hp hab hab0 hs h𝓣 hβ h0
  obtain ⟨g, hg⟩ := hP.exists_isSolutionAlong hA.isConnection hC hτ.isExhaustion hR hb hp
  refine Lp.eq_zero_iff_ae_eq_zero.2 (hc _ _ hg ?_)
  filter_upwards [ae_all_iff.2 h1] with x hx hx0
  obtain ⟨k, q, hq, rfl⟩ := hτ.exists_map_eq hx0
  exact hx k ((W.endAt k).map.map_source hq)

end FurtherProofs.InstantonKnot
