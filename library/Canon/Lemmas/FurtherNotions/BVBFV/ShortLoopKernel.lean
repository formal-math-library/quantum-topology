/-
The kernel of the residual fields on the diagonal, for a suitable gauge fixing.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.InteriorForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.SplitNotUnimodular
import Canon.Lemmas.StatementNotions.BVBFV.PulledRepresentatives

/-!
# Short loops that contribute

On a closed manifold the representatives of the top cohomology may be changed by any exact form, so
for some gauge fixing the kernel of the residual fields does not vanish at some point of the
diagonal.  Hence short loops contribute zero for all gauge fixings only if the interaction is
unimodular.

## Main results

* `FurtherNotions.BVBFV.exists_shortLoopDifferential_ne_zero`
* `FurtherNotions.BVBFV.isUnimodular_splitChernSimons_of_shortLoopsContributeZero`
-/

open Manifold Manifold.LocalCohomology QuantisationTheory.BVBFV
open QuantisationTheory.BVBFV.AcyclicPair
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

section Kernel

variable {m : ℕ} {Q : PolarisedManifold (m + 1)}

/-- A function times a form on the diagonal. -/
theorem crossValue_function_left {n q : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 0]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (u i, u i)) = a ![] * b u := by
  refine (wedgeValue_cons_scalar _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg a (Subsingleton.elim _ _)
  · exact wedgeValue_singleton_apply _ _

/-- On a manifold without boundary some representative of degree zero does not vanish at a given
point. -/
theorem exists_chi_ne_zero [IsEmpty Q.N] {g : GaugeFixing Q} (c : ResidualBases g) (x : Q.M) :
    ∃ i : Fin (c.rank 0), (g.repA _ (c.basisA 0 i)).1.1 x ![] ≠ 0 := by
  by_contra! h
  let one : Q.closedA ((0 : Fin (m + 1 + 2)) : ℕ) :=
    ⟨⟨constantForm 1, isSmoothForm_constantForm 1, fun z => isEmptyElim z⟩,
      extDeriv_constantForm 1⟩
  have h1 : (one.1.1 - (g.repA _ (Q.classA _ one)).1.1) ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M
      (𝓡 (m + 1)) Q.incl Q.aPart _ :=
    StatementNotions.BVBFV.sub_mem_relativeExactForms (hs := Q.isClopen_aPart.isOpen)
      (g.classA_repA _ (Q.classA _ one)).symm
  have h2 : one.1.1 = (g.repA _ (Q.classA _ one)).1.1 := sub_eq_zero.1 h1
  have h3 : ∀ y, (g.repA _ y).1.1 x ![] = 0 := fun y => by
    induction (c.basisA 0).mem_span y using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => rw [map_zero]; rfl
    | add a b _ _ ha hb => rw [map_add]; exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
    | smul r a _ ha => rw [map_smul]; exact (congrArg (r * ·) ha).trans (mul_zero r)
  have h4 : one.1.1 x ![] = 0 := (congrArg (fun φ => φ x ![]) h2).trans (h3 _)
  exact one_ne_zero (α := ℝ) h4

/-- On a non-empty closed manifold **the kernel of the residual fields does not vanish on the
diagonal** for a suitable gauge fixing. -/
theorem exists_shortLoopDifferential_ne_zero (Q : PolarisedManifold (m + 1)) [IsEmpty Q.N]
    [Nonempty Q.M] :
    ∃ (g : GaugeFixing Q) (c : ResidualBases g) (x : Q.M)
      (u : Fin (m + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      shortLoopDifferential c.gaugeData x u ≠ 0 := by
  obtain ⟨g⟩ := nonempty_gaugeFixing Q
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨y⟩ := ‹Nonempty Q.M›
  have hy : (𝓡∂ (m + 1 + 1)).IsInteriorPoint y := by
    by_contra hy
    have h := (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).2 hy
    obtain ⟨z, -⟩ := Q.incl_spec.2.1.symm.subset h
    exact isEmptyElim z
  obtain ⟨α, β, hαβ⟩ := exists_wedgeIntegral_extDeriv_ne_zero Q hy (p := m + 1) le_rfl
  obtain ⟨x, u, hxu⟩ : ∃ x u, Manifold.extDeriv (𝓡∂ (m + 1 + 1)) α.1 x u ≠ 0 := by
    by_contra! h
    exact hαβ (Q.wedgeIntegral_eq_zero_right _ (funext fun x => ContinuousAlternatingMap.ext (h x)))
  obtain ⟨i, hi⟩ := exists_chi_ne_zero c x
  -- the dual representative changed by the exact form
  classical
  let δ : ∀ t : c.gaugeData.Res, relativeForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl Q.bPart
      (m + 1) := fun t => if t = ⟨0, i⟩ then ⟨α.1, α.2.1, fun z => isEmptyElim z⟩ else 0
  obtain ⟨g', h1, h2⟩ := StatementNotions.BVBFV.exists_gaugeFixing_exactChange c (fun _ => 0)
    (fun t => degreeCast _ (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (δ t).1))
    (fun _ => Submodule.zero_mem _) (fun t => degreeCast_extDeriv_mem_relativeExactForms (δ t) _)
  by_contra! h
  have h3 := h g c x u
  have h4 := h g' (transportedBases c g') x u
  have h5 : ∀ t : c.gaugeData.Res, crossValue ((transportedBases c g').gaugeData.chi t x)
      ((transportedBases c g').gaugeData.chiDual t x) (fun i => (u i, u i)) =
      crossValue (c.gaugeData.chi t x) (c.gaugeData.chiDual t x) (fun i => (u i, u i)) +
        crossValue (c.gaugeData.chi t x)
          (degreeCast (m + 1 + 1 - c.gaugeData.deg t)
            (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (δ t).1) x) (fun i => (u i, u i)) := fun t =>
    (congrArg₂ (fun (a : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ)
      (b : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ) =>
        crossValue (a x) (b x) fun i => (u i, u i)) ((h1 t).trans (add_zero _)) (h2 t)).trans
      (crossValue_add_right _ _ _ _ _)
  have h6 : ∑ t : c.gaugeData.Res, (-1) ^ (m + 1 + (m + 1 + 1) * c.gaugeData.deg t) *
      crossValue (c.gaugeData.chi t x) (degreeCast (m + 1 + 1 - c.gaugeData.deg t)
        (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (δ t).1) x) (fun i => (u i, u i)) = 0 := by
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h4 h3).trans (sub_zero 0))
    refine Eq.trans ?_ (Finset.sum_sub_distrib _ _)
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Eq.trans ?_ (mul_sub _ _ _)
    exact congrArg _ (eq_sub_of_add_eq' (h5 t).symm)
  have h7 := (Finset.sum_eq_single_of_mem (⟨0, i⟩ : c.gaugeData.Res) (Finset.mem_univ _)
    fun t _ ht => ?_).symm.trans h6
  · have hδ : δ ⟨0, i⟩ = ⟨α.1, α.2.1, fun z => isEmptyElim z⟩ := if_pos rfl
    rw [hδ] at h7
    have h8 := (mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ (by norm_num))
    have h9 := (congrArg (fun b : (x : Q.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1)]→L[ℝ] ℝ =>
        crossValue (c.gaugeData.chi ⟨0, i⟩ x) (b x) fun i => (u i, u i))
      (degreeCast_self (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) α.1))).symm.trans h8
    exact mul_ne_zero hi hxu ((crossValue_function_left _ _ _).symm.trans h9)
  · have hδ : Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (δ t).1 =
        (0 : ℝ) • Manifold.extDeriv (𝓡∂ (m + 1 + 1)) α.1 := by
      rw [show δ t = 0 from if_neg ht, zero_smul]
      exact map_zero (extDerivLinear (𝓡∂ (m + 1 + 1)) Q.M (m + 1))
    rw [hδ, degreeCast_smul]
    exact mul_eq_zero_of_right _ ((crossValue_smul_right _ _ _ _ _).trans (zero_mul _))

end Kernel

section Unimodular

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M']

/-- The loop coefficients of split Chern-Simons theory are constants that do not depend on the
manifold. -/
theorem loopCoefficient_splitChernSimons (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (w : List (ι ⊕ ι)) (x : M) (x' : M') {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (2 + 1))) :
    (Interaction.splitChernSimons M B e).loopCoefficient w x v =
      if q = 0 then (Interaction.splitChernSimons M' B e).loopCoefficient w x'
        (![] : Fin 0 → EuclideanSpace ℝ (Fin (2 + 1))) else 0 := by
  have hw : ∀ (r : ℝ) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (2 + 1))),
      wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
        (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0) r⟩ : HomForm (EuclideanSpace ℝ (Fin (2 + 1))))] v =
      if q = 0 then r else 0 := fun r q v => by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact wedgeValue_singleton_apply _ _
    · rw [if_neg hq.ne', wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega)]
  simp only [Interaction.loopCoefficient, Interaction.coeffAt, Interaction.splitChernSimons,
    constantForm, hw]
  split_ifs
  · rfl
  · simp

/-- If **short loops contribute zero for all gauge fixings** of closed manifolds, then split
Chern-Simons theory is unimodular. -/
theorem isUnimodular_splitChernSimons_of_shortLoopsContributeZero (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (h : ∀ (P : PolarisedManifold 2) (g : GaugeFixing P) (c : ResidualBases g),
      ShortLoopsContributeZero (Interaction.splitChernSimons P.M B e) c.gaugeData) :
    (Interaction.splitChernSimons M B e).IsUnimodular := by
  have : Nonempty threeSphere.M := BordismB.nonempty_sphere_carrier 2
  have : IsEmpty threeSphere.N := inferInstanceAs
    (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨g, c, x, u, hu⟩ := exists_shortLoopDifferential_ne_zero threeSphere
  intro w y q v
  rw [loopCoefficient_splitChernSimons B e w y x v,
    (mul_eq_zero.1 (h threeSphere g c w x u)).resolve_right hu, ite_self]

end Unimodular

end FurtherNotions.BVBFV
