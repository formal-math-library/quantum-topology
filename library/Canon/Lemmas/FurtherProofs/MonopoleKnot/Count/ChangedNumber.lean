/-
The numbers of monopoles in other coordinates of the parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem

/-!
# Numbers of monopoles in other coordinates

The signs of a sign system depend only on the metric and on the perturbation.  So the numbers of
monopoles of a family do not depend on the coordinates of its parameters, up to their signs.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_change`
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem r d o₀) {Λ Λ' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] {Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : S.Family Λ}

/-- **The number of monopoles** with limits `x` in other coordinates. -/
theorem number_change (hP : P.IsCylindrical W) (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')
    (hP' : (P.comp e.contDiff).IsCylindrical W) {C : Λ → (M → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) {x : ∀ k, (N k).CriticalClass} {K : Set (Λ × (M → PairSpace))}
    (hK : ∀ z ∈ K, z.2 ∈ withLimits W.toEnd x) :
    ((P.comp e.contDiff).problem fun l v => f (C (e l) v)).number {z | (e z.1, z.2) ∈ K}
      (σ.signs hP' x).sgn =
        basisSign e * basisSign f * (P.problem C).number K (σ.signs hP x).sgn := by
  have hs {z} (hz : z ∈ (P.problem C).solutions K) : z ∈ P.solutions (withLimits W.toEnd x) :=
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hK z hz.2⟩
  refine Problem.number_change (P := P.problem C) e f (fun z hz w hw =>
    ((σ.isCoherent hP).isInvariant x).sgn_eq hC (hs hz) (hs hw)) fun z hz L hL hi => ?_
  have h1 : z ∈ (P.comp e.contDiff).solutions (withLimits W.toEnd x) :=
    ⟨(Problem.isSolution_change_iff e (.refl ℝ Unit)).2 (hs hz).1, hK _ hz.2⟩
  refine Eq.trans ?_ (Problem.Signs.sgn_change e (.refl ℝ Unit) (σ.signs hP x) f (hs hz)
    (Family.fst_comp_eq_fieldOperator hL hz.1.isField) hi)
  refine (dif_pos h1).trans (Eq.trans ?_ (dif_pos (hs hz)).symm)
  exact σ.sign_eq hP' hP ⟨rfl, rfl⟩ x h1 (hs hz) _

end FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem
