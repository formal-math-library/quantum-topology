/-
Fundamental groups of knot exteriors: the image of the boundary, the unknot and the trefoil.
-/
import Canon.Knot.Exterior
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.TopManifold.Boundary

/-!
# Fundamental groups of knot exteriors

For a subset `A` of a space `X` and a point `a` of `A`, the loops of `A` at `a` give the image of
`π₁(A, a)` in `π₁(X, a)`.  This file transports the statement that this image is the whole group
along a homeomorphism, and computes two examples in the 3-sphere, the unit sphere of
`EuclideanSpace ℝ (Fin 4)`.

* `FundamentalGroup.range_map_subtype_eq_top_of_homeomorph`: if the loops of `A` give the whole
  group of `X` at every point of `A`, and a homeomorphism of `X` onto `Y` carries `A` onto `B`,
  then the loops of `B` give the whole group of `Y` at every point of `B`.
* `Knot.IsExterior.nonempty_torus_homeomorph_boundary`: the boundary of an exterior of a knot is a
  torus.
* `Knot.Tube.isExterior_exterior`, `Surgery.Unknot.isExterior_exterior`: the exterior of a smooth
  tube of a knot is an exterior of the knot, and the set `x₂² + x₃² ≥ 1/2` is an exterior of the
  great circle.
* `Surgery.Unknot.range_map_boundary_eq_top`: in the exterior `x₂² + x₃² ≥ 1/2` of the great
  circle, a solid torus, every loop at a boundary point is homotopic to a loop on the boundary.
* `Surgery.Unknot.nonempty_mulEquiv_fundamentalGroup`: the group of that exterior is infinite
  cyclic.
* `Knot.Tube.boundaryTorusHomeomorph`: the boundary of the exterior of a tube `T` of a knot is the
  torus `S¹ × S¹`, through `(z, w) ↦ T 0 (arg z, w)`.
* `Knot.TorusKnotTube.exists_not_commute_exterior_two_three`: the group of the exterior of the
  zero-framed tube of the trefoil `T(2, 3)` is not abelian, at any base point.
* `Knot.TorusKnotTube.injective_map_boundary_exterior_two_three`: the boundary torus of a trefoil
  exterior is incompressible, its group injects into the group of the exterior.
* `Knot.TorusKnotTube.exists_not_commute_conj_boundary_exterior_two_three`: in the group of the
  trefoil exterior the meridian of the boundary torus does not commute with a conjugate of its
  parallel.
-/

open Set Metric Topology unitInterval
open scoped Manifold

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let a homeomorphism `G` of `X` onto `Y` carry the subset `A` onto `B`.  If at every point of
`A` the image of `π₁(A)` in `π₁(X)` is the whole group, then at every point of `B` the image of
`π₁(B)` in `π₁(Y)` is the whole group. -/
theorem range_map_subtype_eq_top_of_homeomorph (G : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : G '' A = B)
    (hA : ∀ a : A, (map (⟨((↑) : A → X), continuous_subtype_val⟩ : C(A, X)) a).range = ⊤)
    (b : B) : (map (⟨((↑) : B → Y), continuous_subtype_val⟩ : C(B, Y)) b).range = ⊤ := by
  subst hAB
  obtain ⟨_, a, ha, rfl⟩ := b
  have h1 := map_peripheralSubgroup_homeomorph G A ⟨a, ha⟩ (Path.refl a)
  rw [peripheralSubgroup_refl, hA,
    Subgroup.map_top_of_surjective _ (map_homeomorph_bijective G a).2] at h1
  rw [← peripheralSubgroup_refl]
  exact h1.symm

end FundamentalGroup

namespace Knot

variable {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The boundary of an exterior of a knot of the 3-sphere, the set of the boundary points of the
exterior as a `3`-manifold with boundary, is homeomorphic to the torus `S¹ × S¹`. -/
theorem IsExterior.nonempty_torus_homeomorph_boundary (h : IsExterior K E) :
    Nonempty (Circle × Circle ≃ₜ ↥(TopManifold.boundary 3 ↥E)) := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  have hν₂ : IsEmbedding fun p : Circle × closedBall (0 : ℂ) 2 => ν (p.1, (p.2 : ℂ)) :=
    hν.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have himage : ν '' {p | ‖p.2‖ < 1} =
      (fun p : Circle × closedBall (0 : ℂ) 2 => ν (p.1, (p.2 : ℂ))) ''
        {p | ‖(p.2 : ℂ)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖p.2‖ < 1 := hp
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (by linarith)⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
  rw [himage]
  obtain ⟨e, he, hr⟩ := Manifold3.TubeExterior.exists_isEmbedding_range_eq hν₂
  exact ⟨he.toHomeomorph.trans
    (Homeomorph.setCongr (hr.trans (Manifold3.TubeExterior.boundary_exterior hν₂).symm))⟩

/-- The boundary of an exterior of a knot of the 3-sphere is path connected. -/
theorem IsExterior.pathConnectedSpace_boundary (h : IsExterior K E) :
    PathConnectedSpace ↥(TopManifold.boundary 3 ↥E) := by
  obtain ⟨φ⟩ := h.nonempty_torus_homeomorph_boundary
  exact φ.surjective.pathConnectedSpace φ.continuous

/-- The fundamental group of the boundary torus of an exterior of a knot of the 3-sphere is `ℤ²`,
at every base point. -/
theorem IsExterior.nonempty_mulEquiv_fundamentalGroup_boundary (h : IsExterior K E)
    (x₀ : TopManifold.boundary 3 ↥E) :
    Nonempty (FundamentalGroup ↥(TopManifold.boundary 3 ↥E) x₀ ≃*
      Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨φ⟩ := h.nonempty_torus_homeomorph_boundary
  obtain ⟨p, rfl⟩ := φ.surjective x₀
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ p)).symm.trans
    (FundamentalGroup.torusEquiv p.1 p.2)⟩

/-- The exterior of a smooth tubular neighbourhood `T` of a smooth knot `L` of the 3-sphere is an
exterior of the image of `L`. -/
theorem Tube.isExterior_exterior
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube L) :
    IsExterior L.carrier T.exterior :=
  ⟨_, T.isOpenEmbedding_apply_arg, T.image_apply_arg_core, by
    rw [T.image_apply_arg_unitTube, Tube.exterior]⟩

end Knot

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- The parametrisation `(z, w) ↦ T 0 (arg z, w)` of the boundary of the exterior of a tube of a
knot by the torus `S¹ × S¹`: the first factor runs along the knot, the second around it. -/
noncomputable def boundaryTorusMap (T : Tube K) :
    C(Circle × Circle, ↥(TopManifold.boundary 3 ↥T.exterior)) where
  toFun x := ⟨⟨T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)),
      T.boundaryTorus_subset_exterior 0
        (T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩)⟩,
    T.mem_boundary_exterior (i := 0)
      (T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h := (T.continuous_apply_int_mul_arg 0 1).comp
      (show Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)) by fun_prop)
    simpa [Function.comp_def] using h

/-- The formula for the parametrisation of the boundary torus. -/
theorem coe_boundaryTorusMap (T : Tube K) (x : Circle × Circle) :
    ((T.boundaryTorusMap x : ↥T.exterior) : M) = T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) :=
  rfl

variable [T2Space M]

/-- The parametrisation of the boundary torus is a bijection. -/
theorem bijective_boundaryTorusMap (T : Tube K) : Function.Bijective T.boundaryTorusMap := by
  constructor
  · intro x y h
    have h' : T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) = T 0 (Complex.arg (y.1 : ℂ), (y.2 : ℂ)) :=
      congrArg (fun p : ↥(TopManifold.boundary 3 ↥T.exterior) => ((p : ↥T.exterior) : M)) h
    obtain ⟨-, h2, m, hm⟩ := T.injective h'
    refine Prod.ext ?_ (Circle.ext h2)
    rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · intro y
    have hy : ((y : ↥T.exterior) : M) ∈ T.boundaryTorus 0 :=
      (Set.ext_iff.1 T.boundary_exterior_knot y.1).1 y.2
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩ := hy
    have hw' : ‖w‖ = 1 := by simpa using hw
    refine ⟨(Circle.exp t, ⟨w, mem_sphere_zero_iff_norm.2 hw'⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_boundaryTorusMap, ← htw]
    exact T.apply_arg_exp 0 t w

/-- The boundary of the exterior of a tube of a knot is a torus: the parametrisation
`(z, w) ↦ T 0 (arg z, w)` is a homeomorphism of `S¹ × S¹` onto it. -/
noncomputable def boundaryTorusHomeomorph (T : Tube K) :
    Circle × Circle ≃ₜ ↥(TopManifold.boundary 3 ↥T.exterior) :=
  T.boundaryTorusMap.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ T.bijective_boundaryTorusMap)

/-- The formula for the homeomorphism of the torus onto the boundary of the exterior. -/
theorem coe_boundaryTorusHomeomorph (T : Tube K) (x : Circle × Circle) :
    ((T.boundaryTorusHomeomorph x : ↥T.exterior) : M) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) :=
  rfl

end Knot.Tube

namespace Surgery.Unknot

/-- The boundary of the solid torus `S¹ × D²` is the torus `S¹ × ∂D²`. -/
theorem boundary_circle_prod_complexClosedBall :
    TopManifold.boundary 3 (Circle × closedBall (0 : ℂ) 1) =
      Set.univ ×ˢ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} := by
  rw [← TopManifold.preimage_boundary (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)),
    TopManifold.boundary_solidTorus]
  ext ⟨z, w⟩
  simp

/-- The solid torus `S¹ × D²` as the exterior `x₂² + x₃² ≥ 1/2` of the great circle of the
3-sphere: the Clifford parametrisation, with the circle factor written first. -/
noncomputable def circleProdExterior :
    Circle × closedBall (0 : ℂ) 1 ≃ₜ
      ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).trans
    (exteriorHomeo.trans (Homeomorph.setCongr exterior_tube_zero))

/-- In the exterior `x₂² + x₃² ≥ 1/2` of the great circle of the 3-sphere, a solid torus, the
loops on the boundary torus give the whole fundamental group at every boundary point: each loop
is homotopic to a loop on the boundary. -/
theorem range_map_boundary_eq_top
    (b : TopManifold.boundary 3 ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(TopManifold.boundary 3 ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
          Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
            Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) b).range = ⊤ := by
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  refine FundamentalGroup.range_map_subtype_eq_top_of_homeomorph circleProdExterior
    (A := Set.univ ×ˢ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1}) ?_ (fun a => ?_) b
  · rw [← boundary_circle_prod_complexClosedBall, TopManifold.image_boundary]
  · rw [← FundamentalGroup.peripheralSubgroup_refl]
    exact FundamentalGroup.peripheralSubgroup_univ_prod _ a _

/-- The fundamental group of the exterior `x₂² + x₃² ≥ 1/2` of the great circle of the 3-sphere
is infinite cyclic, at every base point. -/
theorem nonempty_mulEquiv_fundamentalGroup
    (y : ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Nonempty (FundamentalGroup ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) y ≃* Multiplicative ℤ) := by
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  obtain ⟨a, rfl⟩ := circleProdExterior.surjective y
  exact ⟨(MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective circleProdExterior a)).symm.trans
      (FundamentalGroup.circleProdEquiv a.1 a.2)⟩

/-- In the 3-sphere, the set `x₂² + x₃² ≥ 1/2` is an exterior of the great circle `x₂ = x₃ = 0`:
it is the exterior of the Clifford tube of the great circle. -/
theorem isExterior_exterior :
    Knot.IsExterior ({x | x.1 2 = 0 ∧ x.1 3 = 0} :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      {x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} := by
  have h := Knot.Tube.isExterior_exterior (Knot.SphereTube.tube 0)
  rw [Knot.SphereTube.carrier_greatCircle, exterior_tube_zero] at h
  exact h

end Surgery.Unknot

/-- The group `ℤ` is not isomorphic to `ℤ²`: the latter is not cyclic. -/
theorem not_nonempty_mulEquiv_int_prod_int :
    ¬ Nonempty (Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  rintro ⟨e⟩
  obtain ⟨u, hu⟩ := e.surjective (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
  obtain ⟨v, hv⟩ := e.surjective (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  have hg : ∀ n : ℤ, e (Multiplicative.ofAdd n) = e (Multiplicative.ofAdd 1) ^ n := by
    intro n
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hu' := hg (Multiplicative.toAdd u)
  have hv' := hg (Multiplicative.toAdd v)
  rw [ofAdd_toAdd, hu] at hu'
  rw [ofAdd_toAdd, hv] at hv'
  set a := Multiplicative.toAdd (e (Multiplicative.ofAdd 1)).1 with ha
  set b := Multiplicative.toAdd (e (Multiplicative.ofAdd 1)).2 with hb
  have h1 : (1 : ℤ) = Multiplicative.toAdd u * a := by
    have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ => Multiplicative.toAdd p.1) hu'
    simpa [ha, mul_comm] using this
  have h2 : (0 : ℤ) = Multiplicative.toAdd u * b := by
    have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ => Multiplicative.toAdd p.2) hu'
    simpa [hb, mul_comm] using this
  have h3 : (1 : ℤ) = Multiplicative.toAdd v * b := by
    have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ => Multiplicative.toAdd p.2) hv'
    simpa [hb, mul_comm] using this
  have hu0 : Multiplicative.toAdd u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact one_ne_zero h1
  have hb0 : b = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h hu0
    · exact h
  rw [hb0, mul_zero] at h3
  exact one_ne_zero h3

namespace Knot.TorusKnotTube

/-- **The group of the trefoil exterior is not abelian.**  In the exterior of the zero-framed
tube of the trefoil `T(2, 3)` in the 3-sphere (the tube that twists `-6` times relative to the
Clifford torus), the fundamental group at any base point contains two elements that do not
commute: the exterior is a deformation retract of the complement of the knot, in whose group the
meridian does not commute with a conjugate of the parallel. -/
theorem exists_not_commute_exterior_two_three (h : Int.gcd 2 3 = 1)
    (x : ↥(tube 2 3 h (-6)).exterior) :
    ∃ a b : FundamentalGroup ↥(tube 2 3 h (-6)).exterior x, ¬ Commute a b := by
  have hC : ∃ a b : FundamentalGroup (torusKnot 2 3 h).complement
      ((tube 2 3 h (-6)).basePoint 0), ¬ Commute a b := by
    let hh : (torusKnot 2 3 h).complement ≃ₜ ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
      Homeomorph.setCongr (Tube.coe_complement_knot _)
    obtain ⟨g', hg'⟩ := exists_not_commute_conj_parallel_two_three h
      (((tube 2 3 h (-6)).torusLoop 0 1 0).map hh.continuous)
      (((tube 2 3 h (-6)).torusLoop 0 0 1).map hh.continuous)
      (fun s => by
        show (((tube 2 3 h (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = _
        rw [coe_tube]
        congr 2
        · simp
        · simp)
      (fun s => by
        show (((tube 2 3 h (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = _
        rw [coe_tube]
        congr 2
        · simp
        · simp)
    obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hh _).2 g'
    refine ⟨(tube 2 3 h (-6)).meridianClass 0,
      g * (tube 2 3 h (-6)).parallelClass 0 * g⁻¹, fun hc => hg' ?_⟩
    have hc' := hc.map (FundamentalGroup.map (hh : C((torusKnot 2 3 h).complement,
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ)) _)
    rw [map_mul, map_mul, map_inv] at hc'
    exact hc'
  have hpc : PathConnectedSpace ↥(torusKnot 2 3 h).complement :=
    Link.pathConnectedSpace_complement_knot _
  obtain ⟨a, b, hab⟩ := hC
  let φ := FundamentalGroup.mulEquivOfHomotopyEquiv (tube 2 3 h (-6)).exteriorHomotopyEquiv x
  let ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath ((tube 2 3 h (-6)).exteriorHomotopyEquiv x)
      ((tube 2 3 h (-6)).basePoint 0))
  refine ⟨φ.symm (ψ.symm a), φ.symm (ψ.symm b), fun hc => hab ?_⟩
  have h1 := (hc.map φ.toMonoidHom).map ψ.toMonoidHom
  simpa using h1

open FundamentalGroup in
/-- **The boundary torus of a trefoil exterior is incompressible.**  For the exterior of the tube
of the trefoil `T(2, 3)` in the 3-sphere that twists `k` times relative to the Clifford torus,
the homomorphism from the fundamental group of the boundary torus to the group of the exterior
that the inclusion induces is injective, at the base point `T (0, 1)`. -/
theorem injective_map_boundary_exterior_two_three (h : Int.gcd 2 3 = 1) (k : ℤ) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(TopManifold.boundary 3 ↥(tube 2 3 h k).exterior, ↥(tube 2 3 h k).exterior))
      ((tube 2 3 h k).boundaryTorusHomeomorph (Circle.exp 0, Circle.exp 0))) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  obtain ⟨β, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective
    (tube 2 3 h k).boundaryTorusHomeomorph (Circle.exp 0, Circle.exp 0)).2 α
  obtain ⟨q, p, rfl⟩ : ∃ q p : ℤ,
      β = fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 q p)) := by
    refine ⟨Multiplicative.toAdd (torusEquiv _ _ β).1,
      Multiplicative.toAdd (torusEquiv _ _ β).2, ?_⟩
    apply (torusEquiv (Circle.exp 0) (Circle.exp 0)).injective
    rw [torusEquiv_torusLoop]
    rfl
  let hh : (torusKnot 2 3 h).complement ≃ₜ ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  have hc := congrArg (FundamentalGroup.map (hh : C((torusKnot 2 3 h).complement,
    ↥(Set.range (torusKnot 2 3 h 0))ᶜ)) _)
      (congrArg (FundamentalGroup.map (tube 2 3 h k).exteriorInclusion _) hα)
  rw [map_one, map_one] at hc
  obtain ⟨rfl, rfl⟩ := (fromPath_torusLoop_eq_one_iff_two_three h k p q
    (((((FundamentalGroup.torusLoop 0 0 q p).map
      (tube 2 3 h k).boundaryTorusHomeomorph.continuous).map continuous_subtype_val).map
        (tube 2 3 h k).exteriorInclusion.continuous).map hh.continuous) (fun s => by
      show (((tube 2 3 h k) 0 (Complex.arg ((Circle.exp (0 + q * s * (2 * Real.pi)) : Circle) : ℂ),
        ((Circle.exp (0 + p * s * (2 * Real.pi)) : Circle) : ℂ)) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [Tube.apply_arg_exp, coe_tube, Circle.coe_exp]
      congr 2
      · ring
      · push_cast
        ring_nf)).1 hc
  have h1 : fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 0 0)) = 1 := by
    apply (torusEquiv (Circle.exp 0) (Circle.exp 0)).injective
    rw [torusEquiv_torusLoop, map_one]
    rfl
  rw [h1, map_one]

open FundamentalGroup in
/-- **On the boundary of the trefoil exterior the longitude must move with the meridian.**  In the
group of the exterior of the zero-framed tube of the trefoil `T(2, 3)` of the 3-sphere, at the
base point `T (0, 1)` of the boundary torus, the class of the meridian of the boundary torus does
not commute with some conjugate of the class of the parallel of the boundary torus. -/
theorem exists_not_commute_conj_boundary_exterior_two_three (h : Int.gcd 2 3 = 1) :
    ∃ (a c : FundamentalGroup ↥(TopManifold.boundary 3 ↥(tube 2 3 h (-6)).exterior)
        ((tube 2 3 h (-6)).boundaryTorusHomeomorph (Circle.exp 0, Circle.exp 0)))
      (g : FundamentalGroup ↥(tube 2 3 h (-6)).exterior
        ((tube 2 3 h (-6)).boundaryTorusHomeomorph (Circle.exp 0, Circle.exp 0) :
          ↥(tube 2 3 h (-6)).exterior)),
      ¬ Commute
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(TopManifold.boundary 3 ↥(tube 2 3 h (-6)).exterior, ↥(tube 2 3 h (-6)).exterior)) _ a)
        (g * FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(TopManifold.boundary 3 ↥(tube 2 3 h (-6)).exterior, ↥(tube 2 3 h (-6)).exterior)) _ c
          * g⁻¹) := by
  let hh : (torusKnot 2 3 h).complement ≃ₜ ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  obtain ⟨g'', hg''⟩ := exists_not_commute_conj_parallel_two_three h
    (((((FundamentalGroup.torusLoop 0 0 0 1).map
      (tube 2 3 h (-6)).boundaryTorusHomeomorph.continuous).map continuous_subtype_val).map
        (tube 2 3 h (-6)).exteriorInclusion.continuous).map hh.continuous)
    (((((FundamentalGroup.torusLoop 0 0 1 0).map
      (tube 2 3 h (-6)).boundaryTorusHomeomorph.continuous).map continuous_subtype_val).map
        (tube 2 3 h (-6)).exteriorInclusion.continuous).map hh.continuous)
    (fun s => by
      show (((tube 2 3 h (-6)) 0 (Complex.arg ((Circle.exp (0 + ((0 : ℤ) : ℝ) * s *
        (2 * Real.pi)) : Circle) : ℂ), ((Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)) :
          Circle) : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [Tube.apply_arg_exp, coe_tube, Circle.coe_exp]
      congr 2
      · simp
      · push_cast
        ring_nf)
    (fun s => by
      show (((tube 2 3 h (-6)) 0 (Complex.arg ((Circle.exp (0 + ((1 : ℤ) : ℝ) * s *
        (2 * Real.pi)) : Circle) : ℂ), ((Circle.exp (0 + ((0 : ℤ) : ℝ) * s * (2 * Real.pi)) :
          Circle) : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [Tube.apply_arg_exp, coe_tube, Circle.coe_exp]
      congr 2
      · simp
        ring
      · simp)
  obtain ⟨g', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hh _).2 g''
  have hsurj : Function.Surjective (FundamentalGroup.map (tube 2 3 h (-6)).exteriorInclusion
      ((tube 2 3 h (-6)).boundaryTorusHomeomorph (Circle.exp 0, Circle.exp 0) :
        ↥(tube 2 3 h (-6)).exterior)) := by
    intro y
    obtain ⟨x, hx⟩ := (mulEquivOfHomotopyEquiv (tube 2 3 h (-6)).exteriorHomotopyEquiv _).surjective y
    refine ⟨x, ?_⟩
    rw [← hx]
    induction x using Quotient.inductionOn with
    | _ γ => rfl
  obtain ⟨g, rfl⟩ := hsurj g'
  refine ⟨FundamentalGroup.map ((tube 2 3 h (-6)).boundaryTorusHomeomorph :
        C(Circle × Circle, ↥(TopManifold.boundary 3 ↥(tube 2 3 h (-6)).exterior))) _
      (fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 0 1))),
    FundamentalGroup.map ((tube 2 3 h (-6)).boundaryTorusHomeomorph :
        C(Circle × Circle, ↥(TopManifold.boundary 3 ↥(tube 2 3 h (-6)).exterior))) _
      (fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 1 0))),
    g, fun hc => hg'' ?_⟩
  have hc' := (hc.map (FundamentalGroup.map (tube 2 3 h (-6)).exteriorInclusion _)).map
    (FundamentalGroup.map (hh : C((torusKnot 2 3 h).complement,
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ)) _)
  simp only [map_mul, map_inv] at hc'
  exact hc'

end Knot.TorusKnotTube
