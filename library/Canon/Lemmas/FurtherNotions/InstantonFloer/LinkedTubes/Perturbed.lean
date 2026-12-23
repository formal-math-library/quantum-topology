/-
A good perturbation of the flat three-torus which changes the degree of a flat connection.
-/
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Flow
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Good
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.NoParallel
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.TubeLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Append
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FormSize

/-!
# A perturbation with spectral flow one

On the flat three-torus the functions of the two linked tubes, with large coefficients, and a small
perturbation away from the flat connection give a good perturbation.  The flat connection stays
critical, and the spectral flow from its extended Hessian to the perturbed one is one.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.hessianTerm_eq_zero`: perturbations away from a connection.
* `FurtherNotions.InstantonFloer.LinkedTubes.exists_isGoodUpTo_isSliceFlow`: the perturbation.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Quaternion
open Set Filter MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FurtherProofs.InstantonKnot.TorusClasses (quaternions)
open GaugeAnalysis.TwistedTorus (bundle isOriented_atlas isConnection_zero dualCircle circleLift
  circleConnection)
open InstantonFloer.Admissible.TorusModel (atlas metric Torus)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A} {L : SpinLift P (univ \ (∅ ∪ w))}
  {π : InstantonWeb.Perturbation A univ w} {B : FrameOneForm A} {hB : P.IsConnection B}
  {R : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}

/-- **A perturbation whose gradient vanishes near a connection** does not change the Hessian. -/
theorem hessianTerm_eq_zero (hR : IsTermOf g ho hA π L hB R) {r : ℝ} (hr : 0 < r)
    (h : ∀ B', P.IsConnection B' → IsWithin g r (B' - B) → π.gradient g L B' = 0) :
    R.toFun 0 = 0 ∧
      R.hessianTerm (quaternionBundle (I := 𝓡 3) g ho hA hB).isConnection_zero = 0 := by
  have h0 := (quaternionBundle (I := 𝓡 3) g ho hA hB).isConnection_zero
  have hz : toForm (I := 𝓡 3) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_add (I := 𝓡 3) g ho hA (0 : FrameOneForm A) 0
  have h1 {a} (ha : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsConnection a) :
      ∀ᶠ s : ℝ in 𝓝 0, R.toFun (s • a) = 0 := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
    have hb := isOneForm_ofForm (I := 𝓡 3) g ho hA hB ha.1
    have h2 : Tendsto (fun s : ℝ => 3 * ‖skewOf‖ * (|s| * C)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h2.eventually_le_const hr] with s hs
    have hsa : toForm (I := 𝓡 3) g ho hA (s • ofForm (I := 𝓡 3) g ho hA P a) = s • a := by
      rw [toForm_smul, toForm_ofForm g ho hA P ha.2]
    have h3 := hR _ (isConnection_add hB (isOneForm_smul s hb))
    rw [add_sub_cancel_left, hsa] at h3
    rw [h3, h _ (isConnection_add hB (isOneForm_smul s hb)) fun i x hx c hc => ?_, hz]
    rw [add_sub_cancel_left]
    refine (norm_sum_smul_le (I := 𝓡 3) g ho hA hB (isOneForm_smul s hb) hx hc).trans
      (le_trans ?_ hs)
    rw [hsa, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    push_cast
    gcongr
    simpa using hC _ (mem_univ _)
  refine ⟨?_, LinearMap.ext fun u => ?_⟩
  · simpa using (h1 h0).self_of_nhds
  · refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
    have h2 := R.hasDerivAt_line h0 (isConnection_snd u) x
    refine h2.unique ((hasDerivAt_const (0 : ℝ)
      (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).congr_of_eventuallyEq ?_)
    filter_upwards [h1 (isConnection_snd u)] with s hs
    rw [zero_add, hs]
    rfl

end General

variable (hA : ∀ i, Convex ℝ (atlas.domain i))

/-- **A good perturbation** of the flat three-torus for which the spectral flow to the flat
connection is one. -/
theorem exists_isGoodUpTo_isSliceFlow (k : ℤ) :
    ∃ (π : InstantonWeb.Perturbation atlas univ dualCircle) (S : SliceTerm (quaternions hA)),
      IsGoodUpTo metric π k ∧ IsTermOf metric isOriented_atlas hA π circleLift isConnection_zero S ∧
      (0 : FrameOneForm atlas) ∈ criticalForms metric π circleLift ∧
      ∀ m, IsSliceFlow FurtherProofs.InstantonKnot.pairSymbol
        ((quaternions hA).hessian (quaternions hA).isConnection_zero.1)
        (S.hessian (quaternions hA).isConnection_zero) m → m = 1 := by
  have := InstantonFloer.TorusAxis.connectedSpace
  obtain ⟨R, e, hR, hR0, hRp, hl⟩ := exists_isLinked hA
  have hz : toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  have hcomb (a : Fin 2 → ℝ) := isTermOf_combination metric isOriented_atlas hA circleLift
    (tube dualCircle) a isConnection_zero hR
  have hcomb0 (a : Fin 2 → ℝ) : (SliceTerm.combination R a).toFun 0 = 0 := by
    rw [SliceTerm.combination_toFun]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show (R k).toFun 0 = 0 from funext (hR0 k), smul_zero]
  have hcrit {π : InstantonWeb.Perturbation atlas univ dualCircle} {S : SliceTerm (quaternions hA)}
      (hS : IsTermOf metric isOriented_atlas hA π circleLift isConnection_zero S)
      (h0 : S.toFun 0 = 0) : (0 : FrameOneForm atlas) ∈ criticalForms metric π circleLift := by
    refine (isCritical_toForm_iff (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero hS
      isConnection_zero).1 ?_
    rw [hz]
    refine ⟨(quaternions hA).isConnection_zero, fun i x => ?_⟩
    rw [h0]
    exact (TorusClasses.isCritical_zero (hA := hA)).2 i x
  have hO : {a : Fin 2 → ℝ | (∀ k, 0 < a k) ∧ 1 < 2 ^ 2 * (a 0 * a 1)} ∈ 𝓝 (fun _ => 1) := by
    refine (eventually_all.2 fun k =>
      ((continuous_apply k).tendsto _).eventually_const_lt one_pos).and
        (((by fun_prop : Continuous fun a : Fin 2 → ℝ => 2 ^ 2 * (a 0 * a 1)).tendsto
          _).eventually_const_lt (by norm_num))
  have hnd : IsNondegenerate metric (combination (tube dualCircle) fun _ => 1) circleLift
      (0 : FrameOneForm atlas) := by
    refine (isNondegenerate_iff metric isOriented_atlas hA isConnection_zero (hcomb _)
      isConnection_zero).2 fun v hv => ?_
    have h1 : Function.Injective ((SliceTerm.combination R fun _ => 1).hessian
        (quaternions hA).isConnection_zero) := by
      rw [hessian_combination]
      exact hl.injective _ (by norm_num)
    refine h1 ((DFunLike.ext _ _ fun p => Subtype.ext ?_).trans (map_zero _).symm)
    simp only [hz] at hv
    exact hv p
  obtain ⟨a, ⟨ha, ha'⟩, π, hπ, r, hr, hπ0⟩ := exists_isGoodUpTo_near (g := metric)
    InstantonFloer.Closed.torusModel isOriented_atlas hA TwistedTorus.isTransverseCurve_dualCircle
    circleConnection (tube dualCircle) (fun _ => 1) (fun B hB => hasNoParallel_tubes _ hB)
    (.of_forall fun a => hcrit (hcomb a) (hcomb0 a)) hnd hO k
  obtain ⟨S, hS⟩ := exists_isTermOf (I := 𝓡 3) metric isOriented_atlas hA π circleLift
    isConnection_zero
  obtain ⟨hS0, hSh⟩ := hessianTerm_eq_zero hS hr hπ0
  have hS' := isTermOf_append metric isOriented_atlas hA isConnection_zero (hcomb a) hS
  refine ⟨_, _, hπ, hS', hcrit hS' ?_, fun m hm => ?_⟩
  · exact (congrArg₂ (· + ·) (hcomb0 a) hS0).trans (add_zero _)
  · refine hl.eq_one_of_isSliceFlow hRp ha ha' ?_
    have h1 : (SliceTerm.combination R a + S).hessianTerm (quaternions hA).isConnection_zero =
        (SliceTerm.combination R a).hessianTerm (quaternions hA).isConnection_zero +
          S.hessianTerm (quaternions hA).isConnection_zero := LinearMap.ext fun u =>
      DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2
        (Prod.ext (add_zero _).symm rfl))
    rwa [SliceTerm.hessian, h1, hSh, add_zero] at hm

end FurtherNotions.InstantonFloer.LinkedTubes
