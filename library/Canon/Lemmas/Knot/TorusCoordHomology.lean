/-
The degree around the component of a closed curve on a boundary torus of a tube is a homotopy
invariant of the curve in the complement of the component.
-/
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Knot.PeripheralLoops

/-!
# The degree around the component is a homotopy invariant

Let `T` be a tube around a link `L` of the 3-sphere.  A closed curve `γ` on the torus
`S¹ × S¹`, read in the angular coordinates `(u, w) ↦ T i (arg u, w)` of the `i`-th boundary torus
of `T`, has two degrees: the degree of its first coordinate, along the component, and the degree
of its second coordinate, around the component.

* `Knot.Tube.degree_snd_eq_of_homotopic`: for two zero-framed tubes that preserve the same
  orientation, two closed curves on their `i`-th boundary tori that are homotopic in the
  complement of the `i`-th component have the same degree around the component.

In the fundamental group of the complement of the component the curve is the product of a power
of the parallel and a power of the meridian of its tube.  The change of tube carries the
meridian and the parallel of one tube to those of the other along one path, so that the two
curves give two conjugate elements of one fundamental group.  Their classes in the first homology
agree, the parallel of a zero-framed tube is trivial there, and the meridian has infinite order.
-/

open scoped Manifold unitInterval
open Set Metric FundamentalGroup

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The degree around the component is a homotopy invariant.**  In the 3-sphere, let `T` and
`T'` be zero-framed tubes of a link that preserve the same orientation.  If two closed curves
`γ` and `γ'` of the torus, read in the angular coordinates of the `i`-th boundary tori of `T`
and of `T'`, are homotopic in the complement of the `i`-th component, then they have the same
degree around the component. -/
theorem degree_snd_eq_of_homotopic (T T' : Tube L)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (h0 : T.IsZeroFramed)
    (h0' : T'.IsZeroFramed) (i : Fin n) (γ γ' : C(Circle, Circle × Circle))
    (h : ((T'.torusCoord i).comp γ').Homotopic ((T.torusCoord i).comp γ)) :
    Circle.degree (ContinuousMap.snd.comp γ') = Circle.degree (ContinuousMap.snd.comp γ) := by
  -- both curves as products of powers of the parallel and of the meridian of their tubes
  have hrep := T.representsLoop_framingLoop i γ
  rw [T.fromPath_framingLoop i (T.coe_framingBase' i) (T.parallelLoop i) (T.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl)] at hrep
  have hrep' := (T'.representsLoop_framingLoop i γ').of_homotopic h
  rw [T'.fromPath_framingLoop i (T'.coe_framingBase' i) (T'.parallelLoop i) (T'.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl)] at hrep'
  -- the change of tube, pushed into the complement of the component
  obtain ⟨δ, hδ1, hδ2⟩ := T.exists_path_meridian_parallel_of_isZeroFramed T' hT hT' h0 h0' i
    (T.torusLoop i 1 0) (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1)
    (T.coe_torusLoop_one_zero i) (T.coe_torusLoop_zero_one i) (T'.coe_torusLoop_one_zero i)
    (T'.coe_torusLoop_zero_one i)
  let ι : C(L.complement, ↥(Set.range (L i))ᶜ) :=
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => (L.mem_complement x).1 x.2 i t ht⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have em : (T.torusLoop i 1 0).map ι.continuous = T.meridianLoop i :=
    Path.ext (funext fun s => Subtype.ext (T.coe_torusLoop_one_zero i s))
  have el : (T.torusLoop i 0 1).map ι.continuous = T.parallelLoop i :=
    Path.ext (funext fun s => Subtype.ext (T.coe_torusLoop_zero_one i s))
  have em' : (T'.torusLoop i 1 0).map ι.continuous = T'.meridianLoop i :=
    Path.ext (funext fun s => Subtype.ext (T'.coe_torusLoop_one_zero i s))
  have el' : (T'.torusLoop i 0 1).map ι.continuous = T'.parallelLoop i :=
    Path.ext (funext fun s => Subtype.ext (T'.coe_torusLoop_zero_one i s))
  let θ : FundamentalGroup ↥(Set.range (L i))ᶜ (T'.framingBase i) ≃*
      FundamentalGroup ↥(Set.range (L i))ᶜ (T.framingBase i) :=
    fundamentalGroupMulEquivOfPath (δ.map ι.continuous)
  have g1 : θ (fromPath (Path.Homotopic.Quotient.mk (T'.meridianLoop i))) =
      fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)) := by
    have h := congrArg (FundamentalGroup.map ι _) hδ1
    rw [map_fundamentalGroupMulEquivOfPath] at h
    rw [← em, ← em']
    exact h
  have g2 : θ (fromPath (Path.Homotopic.Quotient.mk (T'.parallelLoop i))) =
      fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)) := by
    have h := congrArg (FundamentalGroup.map ι _) hδ2
    rw [map_fundamentalGroupMulEquivOfPath] at h
    rw [← el, ← el']
    exact h
  -- the curve of `T'`, moved to the base point of `T`
  have hrep'' := (representsLoop_mulEquivOfPath_iff (δ.map ι.continuous)).2 hrep'
  change RepresentsLoop (θ _) _ at hrep''
  rw [map_mul, map_zpow, map_zpow, g1, g2] at hrep''
  -- conjugate elements have the same class in the first homology
  obtain ⟨c, hc⟩ := isConj_iff.1 (hrep.isConj hrep'')
  have hab := congrArg Abelianization.of hc
  rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left, map_mul, map_zpow, map_zpow,
    map_mul, map_zpow, map_zpow] at hab
  change T.parallelHomology i ^ _ * T.meridianHomology i ^ _ =
    T.parallelHomology i ^ _ * T.meridianHomology i ^ _ at hab
  rw [h0 i, one_zpow, one_zpow, one_mul, one_mul] at hab
  exact (T.meridianHomology_zpow_injective_sphere i hab).symm

end Knot.Tube
