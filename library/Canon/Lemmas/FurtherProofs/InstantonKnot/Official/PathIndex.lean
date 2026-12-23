/-
The index of the linearised flow equation along a path of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.DecayIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DecayingSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FramingIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathBound

/-!
# The index along a path of connections

The index of the linearised flow equation along a path of connections, constant at both ends, is the
spectral flow between the perturbed Hessians at the ends.

## Main results

* `FurtherProofs.InstantonKnot.IsPathSpace.isSliceFlow_index`: operators of a slice.
* `FurtherProofs.InstantonKnot.Official.isSliceFlow_of_hasIndex`: the theorem.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal RealInnerProductSpace
open scoped BoundedContinuousFunction
open Set Filter Manifold Module MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.InstantonClosed (boundedFlow perturbed_apply)
open FarTopology.InstantonClosed.Cylinder (restrictMap)
open InstantonFloer.Admissible (IsConstantAtEnds restrictPair)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {D D' P : Module.End ℝ (SmoothSection F)}
  {hP : SpectralFlow.SolvableOperator P} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {R : X → X}
  {K : ℝ → Module.End ℝ (SmoothSection F)}
  {B : ℝ →ᵇ (UniformSpace.Completion (SmoothSection F) →L[ℝ]
    UniformSpace.Completion (SmoothSection F))}

/-- **The index on decaying paths** of an operator which is `d/dt + D` early and `d/dt + D'` late is
the spectral flow from `D` to `D'`. -/
theorem IsPathSpace.isSliceFlow_index (hβ : IsParallelSymbol F F β)
    (hβ' : PropertyP.IsDiracSymbol β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (h : IsPathSpace hP Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hc : HasSmoothCore hP) (hK : IsOrderZero hP K B) (hR : IsPathOperator P K Φ R)
    (hmaps : ∀ u ∈ U₀, R u ∈ U₀) (hD : SpectralFlow.SolvableOperator (-D))
    (hD0 : Function.Injective D) (hD' : SpectralFlow.SolvableOperator (-D'))
    (hD0' : Function.Injective D') {τ : ℝ} (hm : ∀ t, t ≤ -τ → K t = P + D)
    (hp : ∀ t, τ ≤ t → K t = P + D') {C C' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
    (hC : IsExtension β C D) (hC' : IsExtension β C' D') :
    IsSliceFlow β D D' (restrictMap (h.isLinearMap hc hK hR) hmaps).index := by
  have hF := hβ.compactResolvent_zero hβ' hs
  have hsym {D : Module.End ℝ (SmoothSection F)} (hD : SpectralFlow.SolvableOperator (-D)) :
      D.IsSymmetric := fun u v => by
    have h1 := hD.isSymmetric u v
    simpa only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_inj] using h1
  exact ⟨C, C', hC, hC', (h.index_eq_flow hc hK hR hmaps hD (neg_injective.comp hD0) hD'
    (neg_injective.comp hD0') (by simpa only [sub_neg_eq_add] using hm)
    (by simpa only [sub_neg_eq_add] using hp) hF SmoothSection.denseRange_toLp
    SmoothSection.jetValue_jet (hC.mem_symmOps hF (hsym hD)) (hC'.mem_symmOps hF (hsym hD'))
    (fun u => by rw [hC.perturbed_jet, LinearMap.neg_apply, neg_neg])
    fun u => by rw [hC'.perturbed_jet, LinearMap.neg_apply, neg_neg]).symm⟩

end Slice

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {C : ℝ → FrameOneForm A}

/-- Paths of pairs which agree on the charts. -/
theorem agreeOnCharts_iff {u v : ℝ → FramePair A} :
    AgreeOnCharts u v ↔ ∀ t, restrictPair (u t) = restrictPair (v t) := by
  refine forall_congr' fun t => ⟨fun h => ?_, fun h i x hx => ?_⟩
  · refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictPair, hx, h i x]
  · have h1 := congrFun (congrFun (congrArg Prod.fst h) i) x
    have h2 := congrFun (congrFun (congrArg Prod.snd h) i) x
    refine ⟨by simpa [restrictPair, hx] using h1, ?_⟩
    exact funext fun μ => by simpa [restrictPair, hx] using congrFun h2 μ

/-- The linearised equation on decaying sections which vanish outside the charts. -/
theorem restrictPair_add_eq_iff {u r y : ℝ → FramePair A} (hr : r ∈ cylinderSections P)
    (hy : y ∈ cylinderSections P) : (fun t => restrictPair (u t)) + r = y ↔
      AgreeOnCharts (u + r) y := by
  rw [agreeOnCharts_iff, funext_iff]
  refine forall_congr' fun t => ?_
  rw [restrictPair_eq_self (P := P) (hy.1 t), Pi.add_apply, Pi.add_apply,
    isLinearMap_restrictPair.map_add, restrictPair_eq_self (P := P) (hr.1 t)]

/-- **The index of the linearised equation** as that of a linear map of the decaying sections. -/
theorem index_eq_of_hasIndex {n : ℤ} (hn : HasIndex g π L C n)
    (hlin : IsLinearMap ℝ fun u : decayingSections P =>
      fun t => restrictPair (linearizedOperator g π L C u t))
    (hmaps : ∀ u ∈ decayingSections P,
      (fun t => restrictPair (linearizedOperator g π L C u t)) ∈ decayingSections P) :
    (restrictMap (D := fun u t => restrictPair (linearizedOperator g π L C u t)) hlin hmaps).index =
      n := by
  obtain ⟨k, m, v, z, rfl, hv, hk, hs, hz, hc⟩ := hn
  have h1 {u : ℝ → FramePair A} : (fun t => restrictPair (linearizedOperator g π L C u t)) = 0 ↔
      AgreeOnCharts (linearizedOperator g π L C u) 0 := by
    have h2 := restrictPair_add_eq_iff (u := linearizedOperator g π L C u)
      (zero_mem_cylinderSections P) (zero_mem_cylinderSections P)
    rwa [add_zero, add_zero] at h2
  refine index_restrictMap_eq hlin hmaps hv (fun j => ⟨(hk j).1, h1.2 (hk j).2⟩)
    (fun u hu h => hs u hu (h1.1 h)) hz fun y hy => ?_
  refine (existsUnique_congr fun c => exists_congr fun u => and_congr_right fun _ =>
    (restrictPair_add_eq_iff ?_ hy).symm).1 (hc y hy)
  exact (decayingSections P).sum_mem fun j _ => (decayingSections P).smul_mem _ (hz j)

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {B α β : FrameOneForm A} {hB : P.IsConnection B}
  [MeasurableSpace M] [BorelSpace M] {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}

/-- The perturbed Hessian is solvable. -/
theorem solvableOperator_neg_hessian
    (hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (α - B))) :
    SpectralFlow.SolvableOperator (-S.hessian hc) := by
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian hc.1
  have h := isDirac_neg h₀
  have h1 := ((SliceTerm.isBoundedTerm_hessianTerm (S := S) hc hc).of_isDirac h₀ h)
    |>.solvableOperator_sub (hasSmoothCore_of_isDirac h) (SliceTerm.isSymmetric_hessianTerm hc)
  rwa [← neg_add'] at h1

/-- The perturbed Hessian at a non-degenerate connection is invertible. -/
theorem bijective_hessian (hS : IsTermOf g ho hA π L hB S) (hα : P.IsConnection α)
    (hn : IsNondegenerate g π L α) :
    Function.Bijective (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) := by
  have h1 : Function.Injective (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) :=
    (injective_iff_map_eq_zero _).2 fun v hv => (isNondegenerate_iff g ho hA hB hS hα).1 hn v
      fun p => congrArg
        (fun u : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs => (u p).1) hv
  exact ⟨h1, fun v => (surjective_of_injective (solvableOperator_neg_hessian _)
    (neg_injective.comp h1) v).elim fun u hu => ⟨-u, (map_neg _ u).trans hu⟩⟩

/-- **The index along a path of connections** which is constant early and late is the spectral flow
from the perturbed Hessian at the one end to that at the other. -/
theorem isSliceFlow_of_hasIndex (hS : IsTermOf g ho hA π L hB S) (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (h : IsConstantAtEnds C α β) (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β) {n : ℤ}
    (hn : HasIndex g π L C n) : IsSliceFlow pairSymbol
      (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)))
      (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hβ hB))) n := by
  have h0 : (quaternionBundle (I := I) g ho hA hB).IsConnection 0 :=
    ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd₀⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hd := isDirac_neg hd₀
  have ha := isConnectionPath_toForm (I := I) g ho hA hB hC hs
  obtain ⟨B', hB'⟩ := S.exists_isOrderZero_hessian h0 ha
    ((isPathBetween_of_isConstantAtEnds hC hs h).exists_orderSize_le g ho hA hB hα hβ) hd
  have hD := isPathOperator_linearizedOperator g ho hA hB π hS hd ha hC
  simp only [← sub_eq_add_neg] at hD
  have hU := isPathSpace_cylinderSections g ho hA hB hd
  have hc := hasSmoothCore_of_isDirac hd
  have hmaps : ∀ u ∈ decayingSections P, (fun t => restrictPair (linearizedOperator g π L C u t)) ∈
      decayingSections P := fun u hu => by
    obtain ⟨w, hw⟩ := hU.exists_solvesPath hc hB' ⟨u, hu⟩
    exact (congrArg (· ∈ decayingSections P) (hD ⟨u, hu⟩ w hw)).mpr w.2
  have hK {t : ℝ} {α : FrameOneForm A} (hα : P.IsConnection α) (ht : C t = α) :
      S.hessian (ha.isConnection t) - (quaternionBundle (I := I) g ho hA hB).hessian h0.1 =
        -(quaternionBundle (I := I) g ho hA hB).hessian h0.1 +
          S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)) := by
    subst ht
    exact sub_eq_neg_add _ _
  obtain ⟨_, hE⟩ := S.exists_isExtension_hessian
    (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))
  obtain ⟨_, hE'⟩ := S.exists_isExtension_hessian
    (isConnection_toForm g ho hA hB (isOneForm_sub hβ hB))
  rw [← index_eq_of_hasIndex hn (hU.isLinearMap hc hB' hD) hmaps]
  exact hU.isSliceFlow_index
    (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol hc hB' hD hmaps (solvableOperator_neg_hessian _)
    (bijective_hessian hS hα hnα).1 (solvableOperator_neg_hessian _)
    (bijective_hessian hS hβ hnβ).1 (τ := 1)
    (fun t ht => hK hα (h.1 t (ht.trans (by norm_num)))) (fun t ht => hK hβ (h.2 t ht)) hE hE'

end Official

end FurtherProofs.InstantonKnot
