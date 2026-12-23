/-
Positive parametrisations of the solutions near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsSmoothChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Positive parametrisations of the solutions near a given one

The signs of the solutions give an orientation of their space.  After a reflection of the parameters
a smooth parametrisation of the solutions near a given one fits to it.

## Main results

* `Problem.IsSmoothChart.mono`, `Problem.IsSmoothChart.det_transition_ne_zero`: smaller sets of
  parameters and derivatives.
* `QuaternionBundle.Ends.IsRegularUpTo.exists_isPositiveChart_of_isZeroChart`: positive
  parametrisations.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Function Module Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {C : ℝ≥0}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

namespace Problem.IsSmoothChart

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {V V' : Set (EuclideanSpace ℝ (Fin k))}
  {γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K} (h : IsSmoothChart V γ)
include h

omit [SigmaCompactSpace M] in
/-- Smooth parametrisations by smaller sets. -/
theorem mono (hV' : IsOpen V') (hV : V' ⊆ V) : IsSmoothChart V' γ :=
  ⟨h.toIsOrbitChart.mono hV' hV, h.isSmoothFamily.mono hV, h.contDiffOn_parameter.mono hV,
    fun s hs => h.exists_gaugePart s (hV hs)⟩

omit [SigmaCompactSpace M] in
/-- The derivatives of a smooth parametrisation are invertible in coordinates. -/
theorem det_transition_ne_zero {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) :
    (transition γ s).det ≠ 0 := by
  obtain ⟨L, hL⟩ := h.velocity s hs
  rw [show transition γ s = L from hL.fderiv]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

end Problem.IsSmoothChart

/-- **Positive parametrisations of the solutions** near a given one, from a parametrisation of the
small solutions with gauge fixing. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isPositiveChart_of_isZeroChart [I.Boundaryless]
    (hW : W.IsRegularUpTo P k) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (o : (P.family Unit).Signs (W.withLimits x)) (hk : k ≠ 0)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    (hC : F.imaginaryForms.IsEmbedded C) {r : ℝ} (hr : 0 < r) {U : Set F.imaginaryForms.jets}
    {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
    (hj : IsZeroChart (fun J => P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hC J = 0)
      U r j) :
    ∃ r' > 0, ∃ j', IsZeroChart (fun J => P.sliceMap z.isSolution.isField.1
        z.isSolution.isField.2 hC J = 0) U r' j' ∧ ∃ γ : EuclideanSpace ℝ (Fin k) →
      P.problem.SolutionSpace (W.ofDimension P.problem x k), γ 0 = z ∧
        Problem.IsPositiveChart (P := P.problem) (k := k) o.sgn (ball 0 r') γ ∧
        ∀ s ∈ ball 0 r', F.theory.IsTranslate (z.parameter, z.field) ((), j' s)
          ((γ s).parameter, (γ s).field) := by
  have key {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets} (hj : IsZeroChart
      (fun J => P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hC J = 0) U r j) :
      ∃ r' > 0, r' ≤ r ∧
        ∃ γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace (W.ofDimension P.problem x k),
          γ 0 = z ∧ Problem.IsSmoothChart (P := P.problem) (k := k) (ball 0 r') γ ∧
            (∀ s ∈ ball 0 r', F.theory.IsTranslate (z.parameter, z.field) ((), j s)
              ((γ s).parameter, (γ s).field)) ∧
            (∀ v, Problem.transition γ 0 v = innerCoordinates (P.frameValue k z.field)
              (F.imaginaryForms.jetValue (fderiv ℝ j 0 v))) ∧ (Problem.transition γ 0).det ≠ 0 ∧
            ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ ball 0 r', o.sgn ((), (γ s).field)
              (P.problem.framedLinearization ((), (γ s).field) k) *
                |(Problem.transition γ s).det| = ε * (Problem.transition γ s).det := by
    obtain ⟨r', hr', hr'r, γ, hγ0, hγ, ht⟩ :=
      hW.exists_isSmoothChart_of_isZeroChart hE hM z hC hr hj
    have hjs {s} (hs : s ∈ ball 0 r') : ContDiffAt ℝ ∞ j s :=
      hj.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr'r hs))
    have h1 (s) (hs : s ∈ ball 0 r') (v) := Perturbation.transition_apply isOpen_ball hC ht hs
      ((hjs hs).differentiableAt (by simp)) (v := v)
    have h0 (s) (hs : s ∈ ball 0 r') := hγ.det_transition_ne_zero hs
    refine ⟨r', hr', hr'r, γ, hγ0, hγ, ht, fun v => hγ0 ▸ h1 0 (mem_ball_self hr') v,
      h0 0 (mem_ball_self hr'), Perturbation.exists_sgn_mul_abs_det_eq
        (fun z => hW.isRegularPoint le_rfl z) hC hγ.continuousOn
        (d := fun s => F.imaginaryForms.jetValue ∘L fderiv ℝ j s) (fun s hs => ?_) h1
        (convex_ball 0 r').isPreconnected h0 (fun z hz => hz.1) o⟩
    exact (continuousAt_const.clm_comp
      ((hjs hs).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨r₁, hr₁, hr₁r, γ, hγ0, hγ, ht, h1, h0, ε, hε, h⟩ := key hj
  rcases hε with rfl | rfl
  · exact ⟨r₁, hr₁, j, hj.mono hr₁r, γ, hγ0,
      ⟨hγ, fun s hs => (h s hs).trans (by rw [Int.cast_one, one_mul])⟩, ht⟩
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin k))
  let ρ := (ℝ ∙ v)ᗮ.reflection
  obtain ⟨r₂, hr₂, hr₂r, γ', hγ'0, hγ', ht', h1', h0', ε', hε', h'⟩ := key (hj.comp_isometry ρ)
  have hρ : (Problem.transition γ' 0).det = -(Problem.transition γ 0).det := by
    have h2 : (Problem.transition γ' 0).toLinearMap =
        (Problem.transition γ 0).toLinearMap ∘ₗ ρ.toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun u => (h1' u).trans (Eq.trans ?_ (h1 (ρ u)).symm)
      have h3 : fderiv ℝ (j ∘ ρ) 0 = fderiv ℝ j (ρ 0) ∘L _ :=
        ρ.toContinuousLinearEquiv.comp_right_fderiv
      rw [h3, map_zero]
      rfl
    have h3 : LinearMap.det ρ.toLinearEquiv.toLinearMap = -1 := by
      refine (ℝ ∙ v)ᗮ.det_reflection.trans ?_
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
    refine (congrArg LinearMap.det h2).trans ((LinearMap.det_comp _ _).trans ?_)
    rw [h3, mul_neg_one]
  have h2 := (h' 0 (mem_ball_self hr₂)).symm.trans <|
    Eq.trans (by rw [hρ, abs_neg, hγ'0, hγ0]) (h 0 (mem_ball_self hr₁))
  rcases hε' with rfl | rfl
  · exact ⟨r₂, hr₂, _, (hj.comp_isometry ρ).mono hr₂r, γ', hγ'0,
      ⟨hγ', fun s hs => (h' s hs).trans (by rw [Int.cast_one, one_mul])⟩, ht'⟩
  · rw [hρ] at h2
    exact (h0 (by push_cast at h2; linarith)).elim

end FurtherProofs.InstantonKnot
