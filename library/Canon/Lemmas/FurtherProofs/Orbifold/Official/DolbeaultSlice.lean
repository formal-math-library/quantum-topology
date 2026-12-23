/-
The operators `∂̄ + ∂̄*` of the cylinder over a bifold on smooth pairs.
-/
import Canon.Lemmas.InstantonFloer.Admissible.CylinderOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingField
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultHessians

/-!
# The operators `∂̄ + ∂̄*` over a bifold

The operator `∂̄_B + ∂̄_B*` of the cylinder over a closed three-dimensional bifold, with the almost
complex structure of a unit vector field, is the derivative in time and an operator on pairs of a
section and a one-form.  On the smooth pairs over the orbifold that operator is the one of a smooth
one-form of length one.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldSlice.dolbeaultHessian`: the operator on smooth pairs.

## Main results

* `FurtherProofs.Orbifold.Official.restrictToCharts_sliceOperator_eq`,
  `FurtherProofs.Orbifold.Official.BifoldSlice.restrictToCharts_sliceOperator`: it is the operator
  of a slice.
* `FurtherProofs.Orbifold.Official.BifoldSlice.isPathOperator_cylinderOperator`: **the operator of
  the cylinder** on slow paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb GaugeAnalysis
open FarTopology.Excision (OrbifoldField PairPaths orientingSections restrictToCharts
  timeDerivative)
open GaugeAnalysis.TwistedOrientation (pairI_restrictToCharts restrictToCharts_sub smul_zero_end)
open InstantonFloer.Admissible (isDifferentiableAt_of_contDiffOn)
open FurtherProofs.InstantonKnot (IsPathOperator)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Hessian

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {P : BifoldBundle A} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B B' : FrameOneForm A}
  (hB : P.IsConnection B) (hB' : P.IsConnection B')

/-- The extended Hessian without perturbation on smooth pairs. -/
private theorem restrictToCharts_hessian
    (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    restrictToCharts (Dolbeault.hessian g B' ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm ((quaternionBundle g ho hA hB).hessian
        (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) v)).1 := by
  obtain ⟨u, rfl⟩ := (pairEquiv g ho hA hB).surjective v
  rw [LinearEquiv.symm_apply_apply]
  set r : pairForms P := ⟨_, freePart_mem g ho hB' u.2⟩
  have h0 : ∀ i x μ ν, covCurl B' u.1.2 i x ν μ = -covCurl B' u.1.2 i x μ ν := fun i x μ ν => by
    simp only [covCurl]
    abel
  have h1 : pairEquiv g ho hA hB r = (quaternionBundle g ho hA hB).hessian
      (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) (pairEquiv g ho hA hB u) := by
    refine DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext ?_ (PiLp.ext fun i => ?_)
    · refine Eq.trans ?_ (QuaternionBundle.hessian_fst _ _ _).symm
      refine Eq.trans ?_ (divergence_toForm_add g ho hA hB hB' u.2.2 x).symm
      exact (congrArg spinValue (indicator_of_mem (Over.coord_mem _) _)).trans
        (congrFun (toSection_neg _) x)
    · refine Eq.trans ?_ (QuaternionBundle.hessian_snd _ _ _ i).symm
      have h2 : toForm g hA r.1.2 x i = toForm g hA (starTwo g (covCurl B' u.1.2)) x i -
          toForm g hA (covDeriv B' u.1.1) x i := by
        refine (congrFun (congrArg WithLp.ofLp (congrFun (toForm_indicator g hA
          (starTwo g (covCurl B' u.1.2) - covDeriv B' u.1.1)) x)) i).trans ?_
        rw [toForm_sub]
        rfl
      refine h2.trans ?_
      rw [toForm_starTwo g hA h0, ← covExtDeriv_toForm g ho hA hB hB' u.2.2,
        ← covForm_toSection g ho hA hB hB' u.2.1]
      rfl
  rw [← h1, LinearEquiv.symm_apply_apply]
  exact restrictToCharts_eq_indicator _

/-- The pair of forms of a smooth pair. -/
private def pair : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs →ₗ[ℝ] FramePair A :=
  (pairForms P).subtype ∘ₗ (pairEquiv g ho hA hB).symm.toLinearMap

variable {g} (ξ : OrbifoldField g)

omit [CompactSpace M] [T2Space M] in
private theorem halfNormal_eq (u : FramePair A) : Dolbeault.halfNormal g ξ.toFun u =
    (2 : ℝ)⁻¹ • (u + (u.1, 0) + ξ.pairI ((ξ.pairI u).1, 0)) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [Dolbeault.halfNormal, OrbifoldField.pairI, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero_end, Finset.sum_const_zero, neg_zero,
      add_zero]
    module
  · simp only [Dolbeault.halfNormal, OrbifoldField.pairI, OrbifoldField.flat, Prod.snd_add,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero_end, sub_zero, starTwo,
      Finset.sum_const_zero, add_zero, smul_neg]
    module

omit [CompactSpace M] [T2Space M] in
private theorem halfNormal_restrictToCharts (u : FramePair A) :
    restrictToCharts (Dolbeault.halfNormal g ξ.toFun u) =
      Dolbeault.halfNormal g ξ.toFun (restrictToCharts u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp [Dolbeault.halfNormal, restrictToCharts]
  · simp only [Dolbeault.halfNormal, restrictToCharts]
    split_ifs <;> simp [smul_zero_end]

/-- Operators of the form `h D - I h D I` which are read in another space. -/
private theorem slice_eq {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    (φ : V →ₗ[ℝ] X) {J p D : Module.End ℝ V} (hJ : ∀ v, J (J v) = -v) {r h I P D' : X → X}
    (hr : ∀ x y, r (x - y) = r x - r y) (hI : ∀ x, r (I x) = I (r x))
    (hh : ∀ x, r (h x) = h (r x)) (hD : ∀ v, r (D' (φ v)) = φ (D v)) (h1 : ∀ v, φ (J v) = I (φ v))
    (h2 : ∀ v, φ (p v) = P (φ v)) (h3 : ∀ x, h x = (2 : ℝ)⁻¹ • (x + P x + I (P (I x)))) (v : V) :
    r (h (D' (φ v)) - I (h (D' (I (φ v))))) = φ (dolbeaultPart J p D v) := by
  have h4 (v : V) : h (φ v) = φ ((2 : ℝ)⁻¹ • (v + p v + J (p (J v)))) := by
    rw [h3, map_smul, map_add, map_add, h1, h2, h2, h1]
  rw [hr, hI, hh, hh, ← h1, hD, hD, h4, h4, ← h1, ← map_sub, dolbeaultPart_apply _ _ hJ]

/-- The function part of a smooth pair. -/
private theorem pair_functionPart
    (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    pair g ho hA hB ((quaternionBundle g ho hA hB).functionPart v) =
      ((pair g ho hA hB v).1, 0) := by
  obtain ⟨u, rfl⟩ := (pairEquiv g ho hA hB).surjective v
  have h1 : toForm g hA 0 = 0 := by simpa using toForm_add g hA 0 0
  have h2 : (quaternionBundle g ho hA hB).functionPart (pairEquiv g ho hA hB u) =
      pairEquiv g ho hA hB ⟨(u.1.1, 0), u.2.1, (pairForms P).zero_mem.2⟩ :=
    DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl
      (congrFun h1 x).symm
  have h3 (u : pairForms P) : pair g ho hA hB (pairEquiv g ho hA hB u) = u.1 :=
    congrArg Subtype.val (LinearEquiv.symm_apply_apply _ u)
  rw [h2, h3, h3]

/-- **The operator of a slice** on smooth pairs, with the complex structure `J` of the field. -/
theorem restrictToCharts_sliceOperator_eq
    {J : Module.End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
    (hJ : ∀ v, J (J v) = -v) (hξ : ∀ v, ((pairEquiv g ho hA hB).symm (J v)).1 =
      ξ.pairI ((pairEquiv g ho hA hB).symm v).1)
    (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    restrictToCharts (Dolbeault.sliceOperator g ξ.toFun B' ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm (dolbeaultPart J (quaternionBundle g ho hA hB).functionPart
        ((quaternionBundle g ho hA hB).hessian
          (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB))) v)).1 := by
  have h1 (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
      ((pairEquiv g ho hA hB).symm v).1 = pair g ho hA hB v := rfl
  have h2 (u : FramePair A) : Dolbeault.fieldI g ξ.toFun u = ξ.pairI u := rfl
  have h3 := slice_eq (pair g ho hA hB) hJ restrictToCharts_sub
    (fun u => (pairI_restrictToCharts ξ u).symm) (halfNormal_restrictToCharts ξ)
    (restrictToCharts_hessian g ho hA hB hB') hξ (pair_functionPart ho hA hB) (halfNormal_eq ξ) v
  rw [h1, h1, Dolbeault.sliceOperator, h2, h2, h3]

end Hessian

namespace BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) (S : SliceTerm N.quaternions)
  {C : FrameOneForm N.atlas} (hC : N.bundle.IsConnection C)

/-- The operator `∂̄ + ∂̄*` of a connection on smooth pairs, without the derivative in time. -/
def dolbeaultHessian : Module.End ℝ (SmoothSection N.quaternions.imaginaryPairs) :=
  (isSmooth_unitForm ξ S).dolbeaultHessian (isSmooth_toForm N.metric N.isOriented N.convex_domain
    N.isConnection (isOneForm_sub hC N.isConnection))

/-- **The operator of a slice** on smooth pairs. -/
theorem restrictToCharts_sliceOperator (v : SmoothSection N.quaternions.imaginaryPairs) :
    restrictToCharts (Dolbeault.sliceOperator N.metric ξ.toFun C
      ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm v).1) =
        ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm
          (dolbeaultHessian ξ S hC v)).1 :=
  restrictToCharts_sliceOperator_eq N.isOriented N.convex_domain N.isConnection hC ξ
    (isSmooth_unitForm ξ S).sections_sections (symm_fieldStructure ξ S) v

/-- The operator `∂̄ + ∂̄*` of the cylinder is the derivative in time and the operators of the
slices. -/
theorem restrictToCharts_cylinderOperator {u : PairPaths N.atlas}
    (hu : u ∈ orientingSections N.bundle) (B : ℝ → FrameOneForm N.atlas) (t : ℝ) :
    restrictToCharts (Dolbeault.cylinderOperator N.metric ξ.toFun B u t) = restrictToCharts
      (timeDerivative u t + Dolbeault.sliceOperator N.metric ξ.toFun (B t) (u t)) := by
  have h {i : N.atlas.Index} {x : Coord 3} (hx : x ∈ N.atlas.domain i) :=
    Dolbeault.cylinderOperator_apply hx (((ξ.contDiffOn_toFun i).contDiffAt
      ((N.atlas.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)) (ξ.unit i x hx)
        (isDifferentiableAt_of_contDiffOn hx (hu.2.1 i) t) B
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ N.atlas.domain i
    · simpa [restrictToCharts, hx, timeDerivative] using (h hx).1
    · simp [restrictToCharts, hx]
  · by_cases hx : x ∈ N.atlas.domain i
    · simpa [restrictToCharts, hx, timeDerivative] using (h hx).2 μ
    · simp [restrictToCharts, hx]

/-- **The operator `∂̄ + ∂̄*` of the cylinder** on slow paths of smooth pairs. -/
theorem isPathOperator_cylinderOperator {C : ℝ → FrameOneForm N.atlas}
    (hC : ∀ t, N.bundle.IsConnection (C t))
    (T : Module.End ℝ (SmoothSection N.quaternions.imaginaryPairs)) :
    IsPathOperator T (fun t => dolbeaultHessian ξ S (hC t) + T)
      (orientingPath N.metric N.isOriented N.convex_domain N.isConnection)
      fun u t => restrictToCharts (Dolbeault.cylinderOperator N.metric ξ.toFun C u t) := by
  intro u v hs
  rw [← isPathOperator_timeDerivative_add (fun t => restrictToCharts_sliceOperator ξ S (hC t)) T
    u v hs]
  exact funext fun t => restrictToCharts_cylinderOperator ξ u.2 C t

end BifoldSlice

end FurtherProofs.Orbifold.Official
