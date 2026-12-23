/-
Sections over the cylinder are paths of fields, on which a linearised equation is an evolution
equation.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces

/-!
# Sections over the cylinder as paths of fields

A smooth section over the cylinder is a path of smooth pairs.  The decaying sections and the
sections on which orientations are taken are the paths with exponential weights.  A linearised
equation on them is the equation with the extended Hessian and a term of order zero.

## Main definition

* `FarTopology.InstantonClosed.Cylinder.pathField e hU`: the paths of the sections in a space `U`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isPathSpace_sections`,
  `FarTopology.InstantonClosed.Cylinder.isSlowSpace_orientation`: the spaces of paths.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.isPathOperator`: the equation.
-/

open Set Module UniformSpace InstantonFloer.Closed
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {U : Submodule ℝ (PairPath M)}
  {hU : U ≤ smoothPaths M}

variable (e hU) in
/-- The fields of the sections in a space of smooth sections. -/
def pathField : U →ₗ[ℝ] ℝ → PairFields e := smoothField e ∘ₗ Submodule.inclusion hU

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pairs of the path. -/
theorem toPair_pathField (u : U) (t : ℝ) : toPair (pathField e hU u t) = (u : PairPath M) t :=
  toPair_smoothField _ t

variable [CompactSpace M] [T2Space M] {A₀ : Form M} (hA₀ : IsConnection A₀) {ι κ : Type*}
  {lo hi : ι → κ → ℝ} (h : ∀ u, u ∈ U ↔ ∃ i, ∀ j, IsBddPairPath e fun t =>
    Real.exp (weightExponent (lo i j) (hi i j) t) • u t)

/-- The fields of a path with a weight have this weight in every order. -/
theorem smoothField_mem_weightedPaths {u : smoothPaths M} {a b : ℝ}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) :
    smoothField e u ∈ weightedPaths (solvableOperator_extendedHessianEnd hA₀) a b := by
  have h := hu.isBddFieldPath_fieldPath hA₀
  rw [show hu.fieldPath = _ from funext (fieldPath_exp_smul hu)] at h
  exact mem_weightedPaths.2 h

variable [ConnectedSpace M]

include h in
/-- Sections with weights are paths of fields with these weights. -/
theorem isPathSpace_pathField :
    IsPathSpace (solvableOperator_extendedHessianEnd hA₀) (pathField e hU) lo hi where
  injective u v huv := Subtype.ext <| funext fun t => by
    rw [← toPair_pathField (e := e) (hU := hU) u t, huv, toPair_pathField]
  mem_range_iff p := by
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨i, hi⟩ := (h u).1 u.2
      exact ⟨i, fun j => smoothField_mem_weightedPaths hA₀ (u := Submodule.inclusion hU u) (hi j)⟩
    · rintro ⟨i, hi⟩
      refine ⟨⟨fun t => toPair (p t), (h _).2 ⟨i, fun j => ?_⟩⟩, funext fun t =>
        toPair_injective (toPair_pathField _ t)⟩
      simpa only [← map_smul] using isBddPairPath_toPair hA₀ (mem_weightedPaths.1 (hi j))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The decaying sections in exponential weights. -/
theorem mem_sectionsSubmodule_iff (u : PairPath M) : u ∈ sectionsSubmodule e ↔
    ∃ i : Ioi (0 : ℝ), ∀ _ : Unit, IsBddPairPath e fun t =>
      Real.exp (weightExponent (-(i : ℝ)) i t) • u t := by
  rw [← SetLike.mem_coe, coe_sectionsSubmodule, mem_sections_iff]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, fun _ => h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h ()⟩⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The sections on which orientations are taken in exponential weights. -/
theorem mem_orientationSubmodule_iff (u : PairPath M) : u ∈ orientationSubmodule e ↔
    ∃ i : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ), IsBddPairPath e fun t =>
      Real.exp (weightExponent j i t) • u t := by
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, fun j => h _ j.2⟩,
    fun ⟨i, h⟩ => ⟨i, i.2, fun η hη => h ⟨η, hη⟩⟩⟩

/-- The decaying sections. -/
theorem isPathSpace_sections : IsPathSpace (solvableOperator_extendedHessianEnd hA₀)
    (pathField e (sectionsSubmodule_le_smoothPaths (e := e)))
    (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ) :=
  isPathSpace_pathField hA₀ mem_sectionsSubmodule_iff

/-- The sections on which orientations are taken decay late and grow slowly early. -/
theorem isSlowSpace_orientation : IsSlowSpace (solvableOperator_extendedHessianEnd hA₀)
    (pathField e (orientationSubmodule_le_smoothPaths (e := e))) 0 :=
  isPathSpace_pathField hA₀ mem_orientationSubmodule_iff

omit [ConnectedSpace M] in
/-- Vectors of every order are smooth pairs. -/
theorem hasSmoothCore_extendedHessianEnd :
    HasSmoothCore (solvableOperator_extendedHessianEnd (e := e) hA₀) := fun _ hx =>
  exists_coe_eq _ (exists_jetNorm_le_extendedHessian hA₀) hx

namespace IsZeroOrderPath

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M}

omit [ConnectedSpace M] in
/-- The term of order zero. -/
theorem isOrderZero (hK : IsZeroOrderPath hA₀ K B) :
    IsOrderZero (solvableOperator_extendedHessianEnd hA₀) K B :=
  have ⟨_, hL, hLB⟩ := hK.exists_lifts
  isOrderZero_of_isBddSmooth hK.apply_coe hL hLB

include h in
/-- **The equation** on the sections of the space. -/
theorem isPathOperator [Nonempty κ] (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t))) :
    IsPathOperator (extendedHessianEnd hA₀) K (pathField e hU) D := fun u w hw => by
  obtain ⟨i, hi⟩ := (h u).1 u.2
  have hu := hi (Classical.arbitrary κ)
  let v : smoothPaths M := Submodule.inclusion hU u
  let f : smoothPaths M := ⟨D u, mem_smoothPaths_of_exp_smul (hK.isBddPairPath_apply hA₀ hD
    (u := v) hu)⟩
  have h1 := hK.isOrderZero.solvesPath_of_isWeak (hasSmoothCore_extendedHessianEnd hA₀)
    (smoothField_mem_weightedPaths hA₀ (u := v) hu)
    (hK.isWeak_smoothField hA₀ hD (u := v) (f := f) hu rfl)
  exact funext fun t => (toPair_smoothField (e := e) f t).symm.trans
    ((congrArg toPair (congrFun (h1.unique hw) t)).trans (toPair_pathField w t))

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder
