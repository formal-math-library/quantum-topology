/-
Closed oriented surfaces as quotients of the upper half-plane.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Covering.Quotient

/-!
# Uniformised surfaces

A discrete group of real matrices which acts freely and cocompactly on the upper half-plane has for
quotient a closed oriented smooth surface, whose orientation is that of the half-plane.

## Main definitions

* `LaszloRoute.IsSmoothUniformisation`: the quotient map onto a closed oriented surface.

## Main results

* `LaszloRoute.exists_smoothUniformisation`: the quotient.
-/

noncomputable section

open FarTopology.ConformalBlocks Filter Set StableMappingClass.Moduli UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

/-- On the upper half-plane `P` is the quotient map of the group `Γ`, which acts freely, onto the
closed oriented surface `S`; it is a local diffeomorphism and preserves the orientation. -/
structure IsSmoothUniformisation (S : BordismB.ClosedOrientedManifold 2) (Γ : Subgroup SL(2, ℝ))
    (P : ℂ → S.carrier) : Prop where
  isQuotientCoveringMap : IsQuotientCoveringMap (fun z : ℍ => P z) Γ
  isLocalDiffeomorphAt : ∀ z : ℍ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P z
  preservesAt : ∀ z : ℍ, planeOrientation.PreservesAt S.orientation P z

/-- A matrix of determinant one acts smoothly on the upper half-plane, over the reals. -/
theorem contMDiff_real_smul (a : SL(2, ℝ)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℍ => a • z := by
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun z : ℍ => a • z :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.toGL a) (by simp)
  rw [contMDiff_iff] at h ⊢
  exact ⟨h.1, fun x y => ((h.2 x y).restrict_scalars ℝ).of_le le_top⟩

/-- The reading of a complex number as a point of the half-plane is smooth over the reals. -/
theorem contMDiffAt_real_ofComplex {z : ℂ} (hz : 0 < z.im) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex z := by
  rw [_root_.contMDiffAt_iff]
  constructor
  · rw [ContinuousAt, nhds_induced, tendsto_comap_iff]
    refine Tendsto.congr' (eventuallyEq_coe_comp_ofComplex hz).symm ?_
    simpa [ofComplex_apply_of_im_pos hz] using! tendsto_id
  · simpa using! contDiffAt_id.congr_of_eventuallyEq (eventuallyEq_coe_comp_ofComplex hz)

/-- The inclusion of the half-plane in the plane is smooth over the reals. -/
theorem contMDiff_real_coe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) :=
  fun _ => contMDiffAt_extChartAt

/-- The upper half-plane is an open part of the plane, as real surfaces. -/
theorem isLocalDiffeomorphAt_ofComplex (z : ℍ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex (z : ℂ) := by
  let e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℍ ∞ :=
    { toFun := ofComplex
      invFun := (↑)
      source := {w | 0 < w.im}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun w _ => w.im_pos
      left_inv' := fun w hw => by rw [ofComplex_apply_of_im_pos hw]
      right_inv' := fun w _ => ofComplex_apply w
      open_source := isOpen_upperHalfPlaneSet
      open_target := isOpen_univ
      contMDiffOn_toFun := fun w hw => (contMDiffAt_real_ofComplex hw).contMDiffWithinAt
      contMDiffOn_invFun := contMDiff_real_coe.contMDiffOn }
  exact ⟨e, z.im_pos, fun w _ => rfl⟩

/-- **The surface of a Fuchsian group.**  The quotient of the upper half-plane by a discrete group
that acts freely and cocompactly is a closed oriented surface. -/
theorem exists_smoothUniformisation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (hfree : ∀ a ∈ Γ, ∀ z : ℍ, a • z = z → a = 1)
    {K : Set ℍ} (hK : IsCompact K) (hcov : ∀ z, ∃ a ∈ Γ, a • z ∈ K) :
    ∃ (S : BordismB.ClosedOrientedManifold 2) (P : ℂ → S.carrier),
      IsSmoothUniformisation S Γ P := by
  have : IsCancelSMul Γ ℍ := ⟨fun a b z h => by
    have hz : (b⁻¹ * a) • z = z := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (Subtype.ext (hfree _ (b⁻¹ * a).2 z hz))).symm⟩
  let q₀ : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
  have hq : IsQuotientCoveringMap q₀ Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hl := hq.isCoveringMap.isLocalHomeomorph
  have : CompactSpace (MulAction.orbitRel.Quotient Γ ℍ) := ⟨by
    refine (congrArg IsCompact (Set.eq_univ_iff_forall.2 fun y => ?_)).mp (hK.image hq.continuous)
    obtain ⟨z, rfl⟩ := hq.surjective y
    obtain ⟨a, ha, hz⟩ := hcov z
    exact ⟨a • z, hz, hq.map_smul ⟨a, ha⟩⟩⟩
  let : ChartedSpace ℂ (MulAction.orbitRel.Quotient Γ ℍ) := hl.chartedSpace hq.surjective
  have htr : ∀ (x y : ℍ), q₀ x = q₀ y → ∃ a : Γ, (a : SL(2, ℝ)) • x = y := fun x y h =>
    MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 h.symm)
  have hC : Manifold.HasContMDiffTransitions 𝓘(ℂ) ω q₀ := fun x y h => by
    obtain ⟨a, ha⟩ := htr x y h
    exact ⟨fun z => (a : SL(2, ℝ)) • z, (UpperHalfPlane.contMDiff_smul
      (g := Matrix.SpecialLinearGroup.toGL (a : SL(2, ℝ))) (by simp)).contMDiffAt, ha,
      Eventually.of_forall fun z => hq.map_smul a⟩
  have hR : Manifold.HasContMDiffTransitions 𝓘(ℝ, ℂ) ∞ q₀ := fun x y h => by
    obtain ⟨a, ha⟩ := htr x y h
    exact ⟨fun z => (a : SL(2, ℝ)) • z, (contMDiff_real_smul a).contMDiffAt, ha,
      Eventually.of_forall fun z => hq.map_smul a⟩
  have : IsManifold 𝓘(ℂ) ω (MulAction.orbitRel.Quotient Γ ℍ) :=
    Manifold.isManifold_chartedSpace hl hq.surjective hC
  have : RiemannSurface (MulAction.orbitRel.Quotient Γ ℍ) :=
    { toIsManifold := inferInstance, toT2Space := inferInstance }
  have hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q₀ :=
    Manifold.isLocalDiffeomorph_chartedSpace hl hq.surjective hR
  obtain ⟨o⟩ := exists_orientation_real (MulAction.orbitRel.Quotient Γ ℍ)
  have hmem : ∀ x : MulAction.orbitRel.Quotient Γ ℍ, chartAt ℂ x x ∈ planeCoords.source :=
    fun _ => Set.mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 _ hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 _ hmem
  obtain ⟨oQ, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  have := Φ.toHomeomorph.t2Space
  have := Φ.toHomeomorph.compactSpace
  let p : ℂ → Manifold.ModelChange planeCoords _ hmem := fun z => Φ (q₀ (ofComplex z))
  have hp : ∀ z : ℍ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ p z := fun z =>
    (isLocalDiffeomorphAt_ofComplex z).comp (𝓡 2) _
      ((hd (ofComplex z)).comp (𝓡 2) _ (Φ.isLocalDiffeomorph (q₀ (ofComplex z))))
  have hcon : IsPreconnected (range ((↑) : ℍ → ℂ)) := by
    rw [UpperHalfPlane.range_coe]
    exact (convex_halfSpace_im_gt 0).isPreconnected
  have hex : ∃ oS : Manifold.Orientation (𝓡 2) (Manifold.ModelChange planeCoords _ hmem),
      ∀ z : ℍ, planeOrientation.PreservesAt oS p z := by
    have h := Manifold.Orientation.preservesAt_or_neg planeOrientation oQ
      ((hp UpperHalfPlane.I).mfderivToContinuousLinearEquiv (by simp)).bijective
    rcases h with h | h
    · exact ⟨oQ, fun z => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) hcon (forall_mem_range.2 hp) (mem_range_self _) h (mem_range_self z)⟩
    · exact ⟨-oQ, fun z =>
        Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
          (n := ∞) (by simp) hcon (forall_mem_range.2 hp) (mem_range_self _) h (mem_range_self z)⟩
  obtain ⟨oS, hoS⟩ := hex
  refine ⟨{ carrier := Manifold.ModelChange planeCoords _ hmem, orientation := oS }, p,
    ?_, hp, hoS⟩
  rw [show (fun z : ℍ => p z) = Φ.toHomeomorph ∘ q₀ from funext fun z => by
    simp only [p, ofComplex_apply]; rfl]
  exact hq.homeomorph_comp Φ.toHomeomorph

end LaszloRoute

end
