/-
Low eigenpairs of the extended Hessian along the radial connections of quotients of the sphere.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.QuotientAdmissible
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialModes
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialPairs

/-!
# Low eigenpairs on quotients of the three-sphere

Let `G` be a finite group of unit quaternions that contains `i` and `j`.  On `S³ / G`, in the
descended quaternion frame, the eigenpairs of the extended Hessian at `s (i, j, k)`, `0 ≤ s ≤ 1`,
for a small eigenvalue are constant, as they are constant on the three-sphere.

## Main results

* `FurtherNotions.PoincareGrade.isEigenpair_iff`: the small eigenvalues.
-/

open Set Module InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis Manifold3
  GaugeAnalysis.SphereGrade FurtherNotions.InstantonFloer
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherNotions.PoincareGrade

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The pair of constant functions of a vector. -/
def constantPair (M : Type*) : PairSpace →ₗ[ℝ] Pair M where
  toFun p := (fun _ => p 0, fun a _ => p a.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))

/-- A pair on the orbit space, read on the three-sphere. -/
def liftPair (u : Pair (SphereQuotient G)) : Pair RoundThree :=
  (fun x => u.1 (sphereCover G x), liftForm u.2)

/-- A smooth pair is smooth on the three-sphere. -/
theorem isSmoothPair_liftPair {u : Pair (SphereQuotient G)} (hu : IsSmoothPair u) :
    IsSmoothPair (liftPair u) :=
  ⟨hu.1.comp (isLocalDiffeomorph_sphereCover G).contMDiff, fun _ => hu.2.1 _,
    isConnection_liftForm hu.2.2⟩

include he in
/-- The extended Hessian may be taken on the three-sphere. -/
theorem extendedHessian_liftPair {A : Form (SphereQuotient G)} {u : Pair (SphereQuotient G)}
    (hu : IsSmoothPair u) :
    extendedHessian sphereModel (liftForm A) (liftPair u) = liftPair (extendedHessian e A u) := by
  refine Prod.ext (funext fun x => covAdjoint_liftForm he hu.2.2 x)
    (funext fun a => funext fun x => ?_)
  have h : covDeriv sphereModel (liftForm A) (liftPair u).1 a x =
      covDeriv e A u.1 a (sphereCover G x) := by
    simp only [covDeriv, liftPair, liftForm,
      deriv_comp_sphereCover he a x ((hu.1 _).mdifferentiableAt (by simp))]
  exact congrArg₂ (· + ·) h (starCovCurl_liftForm he hu.2.2 a x)

omit [Finite G] in
/-- A pair is determined by its lift. -/
theorem liftPair_injective : Function.Injective (liftPair (G := G)) := fun u v h => by
  refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
  · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
    exact congrFun (congrArg Prod.fst h) x
  · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
    exact congrFun (congrFun (congrArg Prod.snd h) a) x

/-- The extended Hessian on constant pairs of the three-sphere. -/
theorem extendedHessian_constantPair (s : ℝ) (p : PairSpace) :
    extendedHessian sphereModel (radialForm s) (constantPair RoundThree p) =
      constantPair RoundThree (radialTerm s p) := by
  have hv : pairVec (constantPair RoundThree p) = fun _ => p := funext fun x => by
    ext k : 1
    fin_cases k <;> rfl
  have h : ∀ x, pairVec (extendedHessian sphereModel (radialForm s) (constantPair RoundThree p)) x =
      radialTerm s p := fun x => by
    rw [← fullHessian_pairVec sphereModel (radialForm s) contMDiff_const fun _ => contMDiff_const,
      fullHessian, hv, orderZeroAt_radialForm]
    simp [Manifold.frameDeriv_fun_const]
  refine Prod.ext (funext fun x => congrArg (fun v : PairSpace => v 0) (h x))
    (funext fun a => funext fun x => ?_)
  have h1 := congrArg (fun v : PairSpace => v a.succ) (h x)
  fin_cases a <;> exact h1

/-- A vector is determined by its constant pair. -/
theorem constantPair_injective (M : Type*) [Nonempty M] :
    Function.Injective (constantPair M) := fun p q h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k
  · exact congrFun (congrArg Prod.fst h) x
  · exact congrFun (congrFun (congrArg Prod.snd h) a) x

/-- Constant imaginary pairs are smooth. -/
theorem isSmoothPair_constantPair (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {p : PairSpace} (hp : p ∈ imaginaryValues) :
    IsSmoothPair (constantPair M p) :=
  ⟨contMDiff_const, fun _ => hp 0, fun a => ⟨contMDiff_const, fun _ => hp a.succ⟩⟩

include he in
/-- **The eigenpairs for small eigenvalues** are the constant ones, if the group contains the
quaternions `±1, ±i, ±j, ±k`. -/
theorem isEigenpair_iff (hG : ∀ k x, sphereCover G (leftPoint k x) = sphereCover G x ∧
      sphereCover G (-leftPoint k x) = sphereCover G x)
    {s ν : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hν : |ν| + 3 * s < 4) (u : Pair (SphereQuotient G)) :
    IsSmoothPair u ∧ extendedHessian e (s • unitForm (SphereQuotient G)) u = ν • u ↔
      ∃ p ∈ imaginaryValues, radialTerm s p = ν • p ∧ constantPair _ p = u := by
  have hform : liftForm (s • unitForm (SphereQuotient G)) = radialForm s := rfl
  have hconst : ∀ p, liftPair (constantPair (SphereQuotient G) p) = constantPair RoundThree p :=
    fun _ => rfl
  have hnon : Nonempty RoundThree := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  constructor
  · rintro ⟨hu, h⟩
    have hU := isSmoothPair_liftPair hu
    have hH : extendedHessian sphereModel (radialForm s) (liftPair u) = ν • liftPair u := by
      rw [← hform, extendedHessian_liftPair he hu, h]
      rfl
    obtain ⟨x₀⟩ := id hnon
    have hc : constantPair RoundThree (pairVec (liftPair u) x₀) = liftPair u := by
      have hx := fun x => eq_of_radial_eigenpair h0 h1 hν hU hH (fun k x => by
        simp only [pairVec, liftPair, liftForm, (hG k x).1, (hG k x).2, and_self]) x₀ x
      refine Prod.ext (funext fun x => congrArg (fun v : PairSpace => v 0) (hx x))
        (funext fun a => funext fun x => ?_)
      have h2 := congrArg (fun v : PairSpace => v a.succ) (hx x)
      fin_cases a <;> exact h2
    refine ⟨pairVec (liftPair u) x₀, pairVec_mem (hU.2.1 x₀) fun a => (hU.2.2 a).2 x₀, ?_,
      liftPair_injective ((hconst _).trans hc)⟩
    refine constantPair_injective RoundThree ?_
    rw [← extendedHessian_constantPair, hc, hH, map_smul, hc]
  · rintro ⟨p, hp, h, rfl⟩
    have hs := isSmoothPair_constantPair (SphereQuotient G) hp
    refine ⟨hs, liftPair_injective ?_⟩
    rw [← extendedHessian_liftPair he hs, hform, hconst, extendedHessian_constantPair, h, map_smul,
      ← hconst]
    rfl

end FurtherNotions.PoincareGrade
