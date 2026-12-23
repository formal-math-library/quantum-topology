/-
The dimensions at connections which are constant far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions

/-!
# Dimensions at constant ends

On a four-manifold with ends a connection which is constant far out solves the equation there.  So
the linearised problem is a Fredholm operator at this connection, too, and its index is given by the
charge and by the limits.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsAdapted.memLp_equation`: the equation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndices.exists_hasDimension_of_constant`:
  the dimension.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : Family F Λ} {f : Λ → (M → FormSpace) → Φ} {A : M → FormSpace} {R : ℝ}

/-- **A connection which is constant far out** solves the equation up to a square integrable
error. -/
theorem Family.IsAdapted.memLp_equation (hP : P.IsAdapted W) (hA : F.IsConnection A)
    (h : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) (l : Λ) :
    MemLp ((P.problem f).equation (l, A)) 2 T.volume := by
  obtain ⟨R', hR', hc, ht⟩ := hP.exists_isSliceTermAfter
  have h0 (y : M) (hy : y ∉ {y | W.time y ≤ max R R'}) : (P.problem f).equation (l, A) y = 0 := by
    have hy' : max R R' < W.time y := not_le.1 hy
    obtain ⟨hyR, hyR'⟩ := max_lt_iff.1 hy'
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR'.trans_lt hyR')
    have h1 := W.isEndSystem.apply_map k p hp
    rw [h1] at hyR hyR'
    have h2 := (h k).isSolutionAfter hA p.1 p.2 (max_lt hyR (hR'.trans_lt hyR'))
    refine (congrArg₂ (· + ·) ((F.equation_congr (G' := 1) (hA.1.isSmoothAt _)
      (P.metric_eq_one l (hc _ (hyR'.trans_eq h1.symm)))).trans (equation_of_eq_one (fun _ => rfl)
        (hA.1.isSmoothAt _))) (ht l k A hA p.1 p.2 hyR')).trans (PiLp.ext ?_)
    exact Fin.cases (add_zero _) h2
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have h1 : (F.stretch (P.metric l)).values.IsSmooth ((P.problem f).equation (l, A)) := by
    have hA' := (F.isConnection_components (P.metric l)).2 hA
    have h2 := MetricBundle.IsSmooth.add
      ((F.stretch (P.metric l)).isSmooth_selfDualCurvature hA'.1)
      ((Q.stretch P.isCompact_core fun y hy => P.metric_eq_one l hy).isSmooth hA')
    rwa [Q.stretch_toFun, hQ] at h2
  have h2 : MemLp (fun y => ‖(P.problem f).equation (l, A) y‖) 2 T.volume :=
    h1.continuous_norm.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (W.isEndSystem.isCompact_le _) fun y hy => by
        rw [h0 y hy, norm_zero])
  exact (memLp_norm_iff h1.stronglyMeasurable.aestronglyMeasurable).1 h2

variable [Finite κ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] {c₀ : (∀ k, (N k).CriticalClass) → ℝ}

/-- **The dimension at a connection which is constant far out** is given by its charge and its
limits. -/
theorem QuaternionBundle.Ends.HasIndices.exists_hasDimension_of_constant
    (h₀ : W.HasIndices P.fixedTerm c₀) (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W)
    (hf : F.theory.IsCondition f) {l : Λ} (hl : ∀ y, ((P.metric l).toFun y).PosDef)
    (hA : F.IsConnection A) (h : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) :
    ∃ d : ℤ, (P.problem f).HasDimension (l, A) d ∧
      (d : ℝ) = 8 * F.charge A + c₀ x + finrank ℝ Λ - finrank ℝ Φ := by
  obtain ⟨K, hK⟩ := W.exists_norm_le hA h
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  refine ⟨_, W.hasDimension_of_memLp hP hN hA h ⟨K, hK⟩ hC ⟨hA, K, hK⟩ (.of_isNear (.refl T A)) hl
    hf (hP.memLp_equation hA h l), ?_⟩
  push_cast
  rw [h₀ hA ⟨K, hK⟩ hC h]

end FurtherProofs.InstantonKnot
