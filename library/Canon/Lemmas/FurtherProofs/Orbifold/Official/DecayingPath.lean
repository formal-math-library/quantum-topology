/-
The linearised flow equation on decaying paths of smooth pairs over a bifold.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.PathSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairPath

/-!
# The linearised flow equation on paths of smooth pairs

The sections over the cylinder over a closed bifold which decay at both ends are the paths of smooth
pairs which decay with all derivatives.  On them the linearised flow equation along a path of
connections is the derivative in time and the perturbed Hessians.

## Main definition

* `FurtherProofs.Orbifold.Official.decayingPath`: decaying sections as paths.

## Main results

* `FurtherProofs.Orbifold.Official.isPathSpace_decayingSections`: the space of paths.
* `FurtherProofs.Orbifold.Official.isPathOperator_linearizedOperator`: the equation on it.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold InstantonWeb GaugeAnalysis
open FarTopology.Excision (restrictToCharts timeDerivative)
open FarTopology.InstantonClosed.Cylinder (weightExponent)
open FurtherProofs.InstantonKnot (IsPathOperator weightedPaths)
open FurtherProofs.InstantonKnot.Official (IsWeightedPair mem_cylinderSections_iff)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A}

/-- The restriction to the charts in terms of indicators. -/
theorem restrictToCharts_eq_indicator (u : FramePair A) : restrictToCharts u =
    (fun i => (A.domain i).indicator (u.1 i), fun i => (A.domain i).indicator (u.2 i)) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictToCharts, hx]

/-- The restriction to the charts is additive. -/
theorem restrictToCharts_add (u v : FramePair A) :
    restrictToCharts (u + v) = restrictToCharts u + restrictToCharts v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictToCharts, hx]

/-- Pairs of forms vanish outside the charts. -/
theorem restrictToCharts_eq_self {u : FramePair A} (hu : u ∈ pairForms P) :
    restrictToCharts u = u := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictToCharts, hx, hu.1.2.1 i x, hu.2.2.1 i x]

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B B' : FrameOneForm A} (hB : P.IsConnection B)

/-- A decaying section as a path of smooth sections. -/
def decayingPath : decayingSections P →ₗ[ℝ]
    ℝ → SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs :=
  LinearMap.pi fun t => (pairEquiv g ho hA hB).toLinearMap ∘ₗ
    (LinearMap.proj t ∘ₗ (decayingSections P).subtype).codRestrict (pairForms P) fun u => u.2.1 t

/-- The pair of forms at a time of a decaying section. -/
theorem symm_decayingPath (u : decayingSections P) (t : ℝ) :
    ((pairEquiv g ho hA hB).symm (decayingPath g ho hA hB u t)).1 = u.1 t :=
  congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)

/-- **The decaying sections are a space of weighted paths.** -/
theorem isPathSpace_decayingSections {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℝ (Coord 3)}
    {T : Module.End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
    {a b} (h : (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac v T a b) :
    IsPathSpace h.solvableOperator (decayingPath g ho hA hB)
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ) where
  injective u u' e := Subtype.ext <| funext fun t => by
    rw [← symm_decayingPath g ho hA hB u t, e, symm_decayingPath]
  mem_range_iff p := by
    have key (q : ℝ → pairForms P) {r s : ℝ} :
        (fun t => pairEquiv g ho hA hB (q t)) ∈ weightedPaths h.solvableOperator r s ↔
          IsWeightedPair (fun t => Real.exp (-weightExponent r s t)) fun t => (q t).1 :=
      (mem_weightedPaths_iff h).trans
        (isReadingPath_pairEquiv_iff g ho hA hB fun t => (Real.exp_pos _).le)
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨δ, hδ, hu⟩ := (mem_cylinderSections_iff u.2.1).1 u.2
      exact ⟨⟨δ, hδ⟩, fun _ => (key fun t => ⟨u.1 t, u.2.1 t⟩).2 hu⟩
    · rintro ⟨i, hi⟩
      let q : ℝ → pairForms P := fun t => (pairEquiv g ho hA hB).symm (p t)
      have hq : (fun t => pairEquiv g ho hA hB (q t)) = p :=
        funext fun t => (pairEquiv g ho hA hB).apply_symm_apply (p t)
      exact ⟨⟨fun t => (q t).1, (mem_cylinderSections_iff fun t => (q t).2).2
        ⟨i, i.2, (key q).1 (hq ▸ hi ())⟩⟩, hq⟩

omit [CompactSpace M] in
/-- The derivative of a path of sections. -/
theorem hasDerivAt_ofSection [LindelofSpace M] {f : ℝ → Bifold A → ℍ[ℝ]} {f' : Bifold A → ℍ[ℝ]}
    {t : ℝ} (h : ∀ x, HasDerivAt (fun s => f s x) (f' x) t) (i : A.Index) (x : Coord 3) :
    HasDerivAt (fun s => ofSection P (f s) i x) (ofSection P f' i x) t := by
  unfold ofSection
  split_ifs
  · exact ((skewOf.hasFDerivAt.comp_hasDerivAt t (h _)).const_mul _).mul_const _
  · exact hasDerivAt_const _ _

/-- **The derivative in time** of a path of pairs of forms. -/
theorem restrictToCharts_timeDerivative {u : ℝ → FramePair A} (hu : ∀ t, u t ∈ pairForms P) {t : ℝ}
    {q : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs}
    (h : ∀ x, HasDerivAt (fun s => pairEquiv g ho hA hB ⟨u s, hu s⟩ x) (q x) t) :
    restrictToCharts (timeDerivative u t) = ((pairEquiv g ho hA hB).symm q).1 := by
  have e (s : ℝ) : u s = ((pairEquiv g ho hA hB).symm (pairEquiv g ho hA hB ⟨u s, hu s⟩)).1 := by
    rw [LinearEquiv.symm_apply_apply]
  have h1 := hasDerivAt_ofSection (P := P) (f' := fun x => (q x).1.fst) (t := t)
    (f := fun s x => (pairEquiv g ho hA hB ⟨u s, hu s⟩ x).1.fst) fun x =>
      ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L
        Submodule.subtypeL _).hasFDerivAt.comp_hasDerivAt t (h x)
  have h2 := hasDerivAt_ofForm g hA (P := P) (a' := fun x => (q x).1.snd) (t := t)
    (a := fun s x => (pairEquiv g ho hA hB ⟨u s, hu s⟩ x).1.snd) fun x =>
      ((WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L
        Submodule.subtypeL _).hasFDerivAt.comp_hasDerivAt t (h x)
  refine Eq.trans ?_ (restrictToCharts_eq_self ((pairEquiv g ho hA hB).symm q).2)
  congr 1
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · refine Eq.trans ?_ (h1 i x).deriv
    exact congrArg (fun f => deriv f t)
      (funext fun s => congrArg (fun v : FramePair A => v.1 i x) (e s))
  · refine Eq.trans ?_ (h2 i x μ).deriv
    exact congrArg (fun f => deriv f t)
      (funext fun s => congrArg (fun v : FramePair A => v.2 i x μ) (e s))

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {U w : Set M}
  {π : Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))}
  {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)

include hS

/-- **The extended Hessian of smooth pairs** is that of pairs of forms. -/
theorem restrictToCharts_extendedHessian (hB' : P.IsConnection B')
    (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    restrictToCharts (extendedHessian g π L B' ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm (S.hessian
        (isConnection_toForm g ho hA hB (isOneForm_sub hB' hB)) v)).1 := by
  obtain ⟨u, rfl⟩ := (pairEquiv g ho hA hB).surjective v
  rw [LinearEquiv.symm_apply_apply]
  set r : pairForms P := ⟨_, indicator_extendedHessian_mem g ho hA hB hS hB' u⟩
  have h1 : pairEquiv g ho hA hB r = S.hessian
      (isConnection_toForm g ho hA hB (isOneForm_sub hB' hB)) (pairEquiv g ho hA hB u) :=
    DFunLike.ext _ _ fun x => Subtype.ext <| Eq.trans (WithLp.ofLp_injective 2 <| Prod.ext
      (congrArg spinValue (indicator_of_mem (Over.coord_mem _) _))
        (congrFun (toForm_indicator g hA (extendedHessian g π L B' u.1).2) x))
          (toPair_extendedHessian g ho hA hB hS hB' u x)
  rw [← h1, LinearEquiv.symm_apply_apply]
  exact restrictToCharts_eq_indicator _

/-- **The linearised equation** along a path of connections on paths of smooth pairs. -/
theorem isPathOperator_linearizedOperator {ι : Type*} [Fintype ι]
    {bas : Module.Basis ι ℝ (Coord 3)} {C : ℝ → FrameOneForm A}
    {T : Module.End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)} {a b}
    (h : (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac bas T a b)
    (hC : (quaternionBundle g ho hA hB).IsConnectionPath fun t => toForm g hA (C t - B))
    (hC' : ∀ t, P.IsConnection (C t)) :
    IsPathOperator T (fun t => S.hessian (hC.isConnection t) + T) (decayingPath g ho hA hB)
      fun u t => restrictToCharts (linearizedOperator g π L C u t) := fun u w hs => by
  funext t
  obtain ⟨i, hi⟩ := ((isPathSpace_decayingSections g ho hA hB h).mem_range_iff _).1 ⟨u, rfl⟩
  have h1 := restrictToCharts_timeDerivative g ho hA hB (u := u.1) (fun s => u.2.1 s) (t := t)
    fun x => hasDerivAt_apply h (hi ()) (hs t) x
  have h2 := restrictToCharts_extendedHessian g ho hA hB hS (hC' t) (decayingPath g ho hA hB u t)
  rw [symm_decayingPath] at h2
  refine (restrictToCharts_add _ _).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
  rw [← symm_decayingPath g ho hA hB w t]
  refine (congrArg Subtype.val (map_add (pairEquiv g ho hA hB).symm _ _)).symm.trans
    (congrArg (fun v => ((pairEquiv g ho hA hB).symm v).1) ?_)
  beta_reduce
  rw [LinearMap.add_apply]
  abel

end FurtherProofs.Orbifold.Official
