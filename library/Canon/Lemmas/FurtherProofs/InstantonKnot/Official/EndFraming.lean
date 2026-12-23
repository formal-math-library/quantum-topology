/-
Framings of the operators of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator

/-!
# Framings of the operators of connections

The operator that orients a critical connection has a framing, if the perturbation is a slice term
of the quaternion bundle.  The connection need not be critical, and its Hessian may have a kernel.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_isFraming_of_isTermOf`: the framing.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open SingularInstanton (Border)
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply)
open InstantonFloer.Admissible (UnitField endOperator weightedSections evalForms FramePairPath)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A}

/-- The evaluations of paths of pairs are linear. -/
theorem isLinearMap_evalForms {q : FramePairPath A → ℝ} (hq : q ∈ evalForms A) :
    IsLinearMap ℝ q := by
  obtain ⟨t, i, x, a, b, -, rfl⟩ := hq
  refine ⟨fun u v => ?_, fun c u => ?_⟩
  · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, innerEnd_add_left, Finset.sum_add_distrib]
    ring
  · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, innerEnd_smul_left, smul_eq_mul,
      Finset.mul_sum, mul_add]

/-- The evaluations separate the paths of pairs of forms. -/
theorem eq_zero_of_evalForms {u : FramePairPath A} (hu : ∀ t, u t ∈ pairForms P)
    (h : ∀ q ∈ evalForms A, q u = 0) : u = 0 := by
  have key (t : ℝ) (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) :
      (u t).1 i x = 0 ∧ ∀ μ, (u t).2 i x μ = 0 := by
    have h1 := h _ ⟨t, i, x, (u t).1 i x, (u t).2 i x, hx, rfl⟩
    have h2 := Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => innerEnd_self_nonneg ((u t).2 i x μ)
    have h3 := innerEnd_self_nonneg ((u t).1 i x)
    exact ⟨innerEnd_self_eq_zero (by linarith), fun μ => innerEnd_self_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun μ _ => innerEnd_self_nonneg _).1 (by linarith) μ
        (Finset.mem_univ μ))⟩
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ A.domain i
    exacts [(key t i x hx).1, (hu t).1.2.1 i x hx]
  · by_cases hx : x ∈ A.domain i
    exacts [(key t i x hx).2 μ, congrFun ((hu t).2.2.1 i x hx) μ]

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {B α : FrameOneForm A}
  (hB : P.IsConnection B) [MeasurableSpace M] [BorelSpace M] {w : Set M} (π : Perturbation A univ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}

/-- **The operator of a connection has a framing.** -/
theorem exists_isFraming_of_isTermOf (hS : IsTermOf g ho hA π L hB S) (hα : P.IsConnection α) :
    ∃ b : Border (FramePairPath A) (FramePairPath A), b.IsFraming (endOperator ξ π L α)
      (weightedSections P) (weightedSections P) (evalForms A) := by
  have hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (α - B)) :=
    isConnection_toForm g ho hA hB (isOneForm_sub hα hB)
  obtain ⟨a, b, h₀⟩ := QuaternionBundle.exists_isDirac_hessian hc.1
  have h := isDirac_neg h₀
  set J := fieldEnd ho hA ξ hB
  set T := -(quaternionBundle (I := I) g ho hA hB).hessian hc.1
  have hQ : IsBoundedTerm h.solvableOperator (S.hessianTerm hc) :=
    (SliceTerm.isBoundedTerm_hessianTerm hc hc).of_isDirac h₀ h
  have hJ : IsBoundedTerm h.solvableOperator J :=
    (isFunctionLinear_of_field (fieldEnd_apply ho hA ξ hB)).isBoundedTerm h
  have hR : IsBoundedTerm h.solvableOperator (T - complexPart J T) := by
    have h1 := ((QuaternionBundle.hasSymbol_hessian hc.1).isFunctionLinear_commutator
      (fieldEnd_apply ho hA ξ hB) fun i x p =>
        Subtype.ext (hessianMap_fieldMap _ i p.1).symm).isBoundedTerm h
    refine (congrArg (IsBoundedTerm h.solvableOperator) (LinearMap.ext fun u => ?_)).mp
      ((hJ.comp h1).smul (-1 / 2))
    simp only [T, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, complexPart_apply, map_sub, map_neg]
    rw [fieldEnd_fieldEnd]
    module
  have hv (v x) : ((S.hessianTerm hc - T) v x).1 = ((quaternionBundle (I := I) g ho hA hB).hessian
      hc.1 v x).1 + WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (α - B))
        (fun y => (v y).1.snd) x) := by
    rw [sub_neg_eq_add, add_comm]
    rfl
  exact (isPathSpace_weightedSections g ho hA hB h).exists_isFraming_end
    (hasSmoothCore_of_isDirac h) hQ (SliceTerm.isSymmetric_hessianTerm hc) hJ
    (fieldEnd_fieldEnd ho hA ξ hB) (inner_fieldEnd ho hA ξ hB) hR
    (isPathOperator_endOperator ho hA ξ hB π hS hα hv h)
    (fun q hq => ⟨fun u v => (isLinearMap_evalForms hq).map_add u v,
      fun c u => (isLinearMap_evalForms hq).map_smul c u⟩) fun u hu => eq_zero_of_evalForms hu.1

end FurtherProofs.InstantonKnot.Official
