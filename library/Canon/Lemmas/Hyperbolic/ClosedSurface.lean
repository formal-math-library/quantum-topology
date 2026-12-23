/-
A closed hyperbolic surface: the quotient of the hyperbolic plane by a cocompact arithmetic group
acting freely.
-/
import Canon.Lemmas.Geometry.Hyperbolic.PlaneIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.QuaternionOrder
import Canon.Lemmas.Hyperbolic.QuotientManifoldCovering
import Canon.Lemmas.Teichmuller.Fuchsian

/-!
# A closed hyperbolic surface

The Möbius transformations of the matrices of the group `Hyperbolic.QuaternionOrder.gamma`, the
congruence group of level 3 of the units of norm 1 of an order of a rational quaternion division
algebra, are a group of isometries of the upper half-space model `U²` of the hyperbolic plane.
This file shows that the group acts freely, since the trace of an element other than 1 has
absolute value at least 2, that every closed ball meets only finitely many of its translates,
and that a closed ball meets every orbit. So the quotient of the hyperbolic plane by the group is
a compact connected Hausdorff space with a hyperbolic structure of dimension 2: a closed
hyperbolic surface.

## Main definitions and results

* `Hyperbolic.ClosedSurface.slIsometry`: the isometry of `U²` of a matrix of `SL(2, ℝ)`.
* `Hyperbolic.ClosedSurface.group`: the group of isometries.
* `Hyperbolic.ClosedSurface.eq_one_of_apply_eq`: the group acts freely.
* `Hyperbolic.ClosedSurface.finite_setOf_image_closedBall`: a closed ball meets finitely many of
  its translates.
* `Hyperbolic.ClosedSurface.exists_forall_exists_mem_group_dist_le`: the group is cocompact.
* `Hyperbolic.ClosedSurface.manifoldStructure`: the hyperbolic structure of the quotient, which
  is compact, Hausdorff and connected.
-/

open Metric Set UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.ClosedSurface

/-- The isometry of the upper half-space model `U²` of the hyperbolic plane defined by a matrix
of `SL(2, ℝ)`: the Möbius transformation of the matrix, carried from the upper half-plane to
`U²` by `z ↦ (re z, im z)`. -/
def slIsometry : SL(2, ℝ) →* (HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1) where
  toFun g := upperHalfPlaneIsometryEquiv.symm.trans
    ((IsometryEquiv.constSMul g).trans upperHalfPlaneIsometryEquiv)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [mul_smul]

/-- The isometry of a matrix is its Möbius transformation, read in the upper half-plane. -/
theorem slIsometry_apply (g : SL(2, ℝ)) (z : ℍ) :
    slIsometry g (upperHalfPlaneIsometryEquiv z) = upperHalfPlaneIsometryEquiv (g • z) := by
  simp [slIsometry]

/-- The distance by which a matrix of `SL(2, ℝ)` moves the point `i` of the upper half-plane. -/
theorem cosh_dist_I_smul (g : SL(2, ℝ)) :
    Real.cosh (dist I (g • I)) = 1 + ((g 0 1 + g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2) / 2 := by
  rw [UpperHalfPlane.cosh_dist_smul]
  have h : Complex.normSq (fixQuadratic g I) = (g 0 1 + g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2 := by
    simp [fixQuadratic, Complex.normSq_apply]
    ring
  rw [h]
  simp


/-- The group of isometries of the hyperbolic plane `U²` of the Möbius transformations of the
group `QuaternionOrder.gamma`. -/
def group : Subgroup (HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1) :=
  QuaternionOrder.gamma.map slIsometry

/-- The group acts freely on the hyperbolic plane. -/
theorem eq_one_of_apply_eq : ∀ γ ∈ group, ∀ x : HalfSpaceModel 1, γ x = x → γ = 1 := by
  rintro _ ⟨g, hg, rfl⟩ x hx
  obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
  rw [slIsometry_apply] at hx
  have hz : g • z = z := upperHalfPlaneIsometryEquiv.injective hx
  rcases Teichmuller.sl2_trace_sq_lt_of_fix g z hz with h | h | h
  · rw [h, map_one]
  · exact absurd (h ▸ hg) QuaternionOrder.neg_one_notMem_gamma
  · exact absurd h (not_lt.2 (QuaternionOrder.four_le_trace_sq_of_mem_gamma hg))

/-- Every closed ball of the hyperbolic plane meets only finitely many of its translates by the
group. -/
theorem finite_setOf_image_closedBall (c : HalfSpaceModel 1) (r : ℝ) :
    {γ : HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1 |
      γ ∈ group ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  obtain ⟨z₀, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective c
  set B : ℝ := 2 * (Real.cosh (2 * dist I z₀ + 2 * r) - 1) with hB
  refine ((QuaternionOrder.finite_setOf_mem_gamma B).image slIsometry).subset ?_
  rintro _ ⟨⟨g, hg, rfl⟩, _, ⟨p, hp, rfl⟩, hgp⟩
  refine ⟨g, ⟨hg, ?_⟩, rfl⟩
  have h1 : dist (g • z₀) z₀ ≤ 2 * r := by
    rw [← upperHalfPlaneIsometryEquiv.dist_eq, ← slIsometry_apply]
    calc dist (slIsometry g (upperHalfPlaneIsometryEquiv z₀)) (upperHalfPlaneIsometryEquiv z₀)
        ≤ dist (slIsometry g (upperHalfPlaneIsometryEquiv z₀)) (slIsometry g p) +
          dist (slIsometry g p) (upperHalfPlaneIsometryEquiv z₀) := dist_triangle _ _ _
      _ ≤ r + r := by
        refine add_le_add ?_ (mem_closedBall.1 hgp)
        rw [(slIsometry g).dist_eq, dist_comm]
        exact mem_closedBall.1 hp
      _ = 2 * r := by ring
  have h2 : dist I (g • I) ≤ 2 * dist I z₀ + 2 * r := by
    calc dist I (g • I) ≤ dist I z₀ + dist z₀ (g • z₀) + dist (g • z₀) (g • I) :=
          dist_triangle4 _ _ _ _
      _ ≤ dist I z₀ + 2 * r + dist I z₀ := by
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · rw [dist_comm]
          exact h1
        · rw [dist_smul, dist_comm]
      _ = 2 * dist I z₀ + 2 * r := by ring
  have h3 : Real.cosh (dist I (g • I)) ≤ Real.cosh (2 * dist I z₀ + 2 * r) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact h2.trans (le_abs_self _)
  rw [cosh_dist_I_smul] at h3
  rw [hB]
  linarith

/-- The group is cocompact: a closed ball of the hyperbolic plane meets every orbit. -/
theorem exists_forall_exists_mem_group_dist_le :
    ∃ R : ℝ, ∀ x : HalfSpaceModel 1, ∃ γ ∈ group,
      dist (γ x) (upperHalfPlaneIsometryEquiv I) ≤ R := by
  obtain ⟨C, hC⟩ := QuaternionOrder.exists_forall_exists_mem_gamma_abs_le
  refine ⟨2 * (1 + 4 * C ^ 2), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
  obtain ⟨g, hg, hgC⟩ := hC z.toSL2R
  refine ⟨slIsometry g, ⟨g, hg, rfl⟩, ?_⟩
  rw [slIsometry_apply, upperHalfPlaneIsometryEquiv.dist_eq]
  have hz : g • z = (g * z.toSL2R) • I := by rw [mul_smul, toSL2R_smul_I]
  rw [hz, dist_comm]
  set k : SL(2, ℝ) := g * z.toSL2R with hk
  have h1 := cosh_dist_I_smul k
  have b00 := abs_le.1 (hgC 0 0)
  have b01 := abs_le.1 (hgC 0 1)
  have b10 := abs_le.1 (hgC 1 0)
  have b11 := abs_le.1 (hgC 1 1)
  have h2 : Real.cosh (dist I (k • I)) ≤ 1 + 4 * C ^ 2 := by
    rw [h1]
    have e1 : (k 0 1 + k 1 0) ^ 2 ≤ 4 * C ^ 2 := by
      have h4 : |k 0 1 + k 1 0| ≤ 2 * C :=
        abs_le.2 ⟨by linarith [b01.1, b10.1], by linarith [b01.2, b10.2]⟩
      calc (k 0 1 + k 1 0) ^ 2 = |k 0 1 + k 1 0| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = 4 * C ^ 2 := by ring
    have e2 : (k 1 1 - k 0 0) ^ 2 ≤ 4 * C ^ 2 := by
      have h4 : |k 1 1 - k 0 0| ≤ 2 * C :=
        abs_le.2 ⟨by linarith [b11.1, b00.2], by linarith [b11.2, b00.1]⟩
      calc (k 1 1 - k 0 0) ^ 2 = |k 1 1 - k 0 0| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = 4 * C ^ 2 := by ring
    linarith
  have h3 : dist I (k • I) + 1 ≤ 2 * Real.cosh (dist I (k • I)) := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (dist I (k • I))
    have := (Real.exp_pos (-dist I (k • I))).le
    linarith
  linarith


/-- The hyperbolic structure of dimension 2 of the quotient of the hyperbolic plane by the
group: its charts are the charts compatible with the local inverses of the projection. -/
def manifoldStructure : ManifoldStructure 2 (QuotientManifold group) :=
  QuotientManifold.manifoldStructure eq_one_of_apply_eq finite_setOf_image_closedBall

/-- The quotient of the hyperbolic plane by the group is compact. -/
instance instCompactSpace : CompactSpace (QuotientManifold group) := by
  obtain ⟨R, hR⟩ := exists_forall_exists_mem_group_dist_le
  have hcont : Continuous (QuotientManifold.mk group) := continuous_quotient_mk'
  have hK := (isCompact_closedBall (upperHalfPlaneIsometryEquiv I) R).image hcont
  have huniv : QuotientManifold.mk group '' closedBall (upperHalfPlaneIsometryEquiv I) R =
      univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨γ, hγ, hγx⟩ := hR x
    exact ⟨γ x, mem_closedBall.2 hγx, Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩⟩
  rw [huniv] at hK
  exact ⟨hK⟩

/-- The quotient of the hyperbolic plane by the group is a Hausdorff space. -/
instance instT2Space : T2Space (QuotientManifold group) := by
  have : IsIsometricSMul group (HalfSpaceModel 1) := ⟨fun g => g.1.isometry⟩
  have hfin : ∀ (c : HalfSpaceModel 1) (r : ℝ),
      {g : group | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((finite_setOf_image_closedBall c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have : ProperlyDiscontinuousSMul group (HalfSpaceModel 1) :=
    properlyDiscontinuousSMul_of_finite_closedBall hfin
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The quotient of the hyperbolic plane by the group is connected. -/
instance instConnectedSpace : ConnectedSpace (QuotientManifold group) :=
  inferInstanceAs (ConnectedSpace (Quotient (MulAction.orbitRel group (HalfSpaceModel 1))))

end Hyperbolic.ClosedSurface
