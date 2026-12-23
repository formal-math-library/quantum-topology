/-
The complex structure on a surface that a covering by the upper half-plane gives.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.MovingSurface
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# The complex structure of a uniformised surface

A covering of a closed oriented surface by the upper half-plane, with a group of Moebius
transformations, has smooth local inverses.  Two of them differ by a transformation of the group,
so they are the coordinates of a complex structure on the surface.

## Main definitions

* `LaszloRoute.IsBranch`: the local inverses of a covering.

## Main results

* `LaszloRoute.IsSmoothUniformisation.exists_isBranch`: they exist.
* `LaszloRoute.IsBranch.exists_eventually_eq`: two of them differ by a transformation.
* `LaszloRoute.IsSmoothUniformisation.exists_complexStructure`: the complex structure.
-/

noncomputable section

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set UpperHalfPlane
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

variable {S : BordismB.ClosedOrientedManifold 2} {Γ : Subgroup SL(2, ℝ)} {P : ℂ → S.carrier}

/-- On the open set `V` the smooth function `σ` is a branch of the inverse of `P`, with values in
the upper half-plane. -/
structure IsBranch (S : BordismB.ClosedOrientedManifold 2) (P : ℂ → S.carrier) (V : Set S.carrier)
    (σ : S.carrier → ℂ) : Prop where
  isOpen : IsOpen V
  contMDiffOn : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ σ V
  mapsTo : MapsTo σ V upperHalfPlaneSet
  apply_eq : ∀ y ∈ V, P (σ y) = y

/-- A uniformisation has a branch of its inverse through every point. -/
theorem IsSmoothUniformisation.exists_isBranch (hP : IsSmoothUniformisation S Γ P) (z : ℍ) :
    ∃ V σ, IsBranch S P V σ ∧ P z ∈ V ∧ σ (P z) = z := by
  obtain ⟨Φ, hz, hΦ⟩ := hP.isLocalDiffeomorphAt z
  have hPz : P z = Φ z := hΦ hz
  have hs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
  have hback : Φ.symm (P z) = z := hPz ▸ Φ.left_inv' hz
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' upperHalfPlaneSet, Φ.symm,
    ⟨hs.continuousOn.isOpen_inter_preimage Φ.open_target isOpen_upperHalfPlaneSet,
      hs.mono inter_subset_left, fun y hy => hy.2, fun y hy => ?_⟩, ⟨?_, ?_⟩, hback⟩
  · exact (hΦ (Φ.map_target' hy.1)).trans (Φ.right_inv' hy.1)
  · rw [hPz]
    exact Φ.map_source' hz
  · exact mem_preimage.2 (hback.symm ▸ z.im_pos)

/-- Near each point a uniformisation is one-to-one. -/
theorem IsSmoothUniformisation.exists_injOn (hP : IsSmoothUniformisation S Γ P) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∃ U ∈ 𝓝 z, InjOn P U := by
  obtain ⟨Φ, hz', hΦ⟩ := hP.isLocalDiffeomorphAt ⟨z, hz⟩
  exact ⟨Φ.source, Φ.open_source.mem_nhds hz', Φ.injOn.congr hΦ.symm⟩

/-- A uniformisation is continuous on the half-plane. -/
theorem IsSmoothUniformisation.continuousAt (hP : IsSmoothUniformisation S Γ P) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ContinuousAt P z :=
  (hP.isLocalDiffeomorphAt ⟨z, hz⟩).contMDiffAt.continuousAt

namespace IsBranch

variable {V V' : Set S.carrier} {σ σ' : S.carrier → ℂ}

/-- A branch is continuous. -/
theorem continuousAt (hσ : IsBranch S P V σ) {y : S.carrier} (hy : y ∈ V) : ContinuousAt σ y :=
  (hσ.contMDiffOn.contMDiffAt (hσ.isOpen.mem_nhds hy)).continuousAt

/-- A branch is a left inverse near its values. -/
theorem eventually_left_inv (hσ : IsBranch S P V σ) (hP : IsSmoothUniformisation S Γ P)
    {y : S.carrier} (hy : y ∈ V) : ∀ᶠ z in 𝓝 (σ y), σ (P z) = z := by
  obtain ⟨U, hU, hinj⟩ := hP.exists_injOn (hσ.mapsTo hy)
  have hc := hP.continuousAt (hσ.mapsTo hy)
  have hcσ : ContinuousAt σ (P (σ y)) := by
    rw [hσ.apply_eq y hy]
    exact hσ.continuousAt hy
  have h1 : ContinuousAt (fun z => σ (P z)) (σ y) := hcσ.comp hc
  have h2 : σ (P (σ y)) = σ y := congrArg σ (hσ.apply_eq y hy)
  filter_upwards [hU, h1.preimage_mem_nhds (h2.symm ▸ hU),
    hc.preimage_mem_nhds ((hσ.apply_eq y hy).symm ▸ hσ.isOpen.mem_nhds hy)] with z hz hz' hzV
  exact hinj hz' hz (hσ.apply_eq _ hzV)

/-- Two branches with one value agree near the point. -/
theorem eventually_eq (hσ : IsBranch S P V σ) (hσ' : IsBranch S P V' σ')
    (hP : IsSmoothUniformisation S Γ P) {y : S.carrier} (hy : y ∈ V) (hy' : y ∈ V')
    (h : σ y = σ' y) : ∀ᶠ x in 𝓝 y, σ x = σ' x := by
  obtain ⟨U, hU, hinj⟩ := hP.exists_injOn (hσ.mapsTo hy)
  filter_upwards [hσ.isOpen.mem_nhds hy, hσ'.isOpen.mem_nhds hy',
    (hσ.continuousAt hy).preimage_mem_nhds hU,
    (hσ'.continuousAt hy').preimage_mem_nhds (h ▸ hU)] with x hx hx' hxU hxU'
  exact hinj hxU hxU' ((hσ.apply_eq x hx).trans (hσ'.apply_eq x hx').symm)

/-- A branch followed by a transformation of the group is a branch. -/
theorem moebius_comp (hσ : IsBranch S P V σ) (hP : IsSmoothUniformisation S Γ P) {a : SL(2, ℝ)}
    (ha : a ∈ Γ) : IsBranch S P V fun y => moebius a (σ y) where
  isOpen := hσ.isOpen
  contMDiffOn := (contDiffOn_moebius a).contMDiffOn.comp hσ.contMDiffOn hσ.mapsTo
  mapsTo _ hy := moebius_mem a (hσ.mapsTo hy)
  apply_eq y hy := by
    rw [show moebius a (σ y) = _ from moebius_coe _ ⟨σ y, hσ.mapsTo hy⟩]
    exact (hP.isQuotientCoveringMap.map_smul ⟨a, ha⟩ (e := ⟨σ y, hσ.mapsTo hy⟩)).trans
      (hσ.apply_eq y hy)

/-- **Two branches differ by a transformation of the group.** -/
theorem exists_eventually_eq (hσ : IsBranch S P V σ) (hσ' : IsBranch S P V' σ')
    (hP : IsSmoothUniformisation S Γ P) {y : S.carrier} (hy : y ∈ V) (hy' : y ∈ V') :
    ∃ a ∈ Γ, ∀ᶠ x in 𝓝 y, σ' x = moebius a (σ x) := by
  have hPP : (fun z : ℍ => P z) ⟨σ' y, hσ'.mapsTo hy'⟩ =
      (fun z : ℍ => P z) ⟨σ y, hσ.mapsTo hy⟩ :=
    (hσ'.apply_eq y hy').trans (hσ.apply_eq y hy).symm
  obtain ⟨a, ha⟩ := hP.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hPP
  refine ⟨a, a.2, hσ'.eventually_eq (hσ.moebius_comp hP a.2) hP hy' hy ?_⟩
  exact ((moebius_coe _ (⟨σ y, hσ.mapsTo hy⟩ : ℍ)).trans (congrArg ((↑) : ℍ → ℂ) ha)).symm

/-- A branch as a homeomorphism onto an open part of the plane. -/
def toOpenPartialHomeomorph (hσ : IsBranch S P V σ) (hP : IsSmoothUniformisation S Γ P) :
    OpenPartialHomeomorph S.carrier ℂ where
  toFun := σ
  invFun := P
  source := V
  target := σ '' V
  map_source' _ hy := mem_image_of_mem σ hy
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hσ.apply_eq y hy).symm ▸ hy
  left_inv' := hσ.apply_eq
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg σ (hσ.apply_eq y hy)
  open_source := hσ.isOpen
  open_target := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    filter_upwards [hσ.eventually_left_inv hP hy, (hP.continuousAt (hσ.mapsTo hy)).preimage_mem_nhds
      ((hσ.apply_eq y hy).symm ▸ hσ.isOpen.mem_nhds hy)] with z hz hzV
    exact ⟨P z, hzV, hz⟩
  continuousOn_toFun := hσ.contMDiffOn.continuousOn
  continuousOn_invFun := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hP.continuousAt (hσ.mapsTo hy)).continuousWithinAt

/-- A branch preserves the orientation. -/
theorem preservesAt (hσ : IsBranch S P V σ) (hP : IsSmoothUniformisation S Γ P) {y : S.carrier}
    (hy : y ∈ V) : S.orientation.PreservesAt planeOrientation σ y := by
  have h1 := hP.preservesAt ⟨σ y, hσ.mapsTo hy⟩
  have hd := (hP.isLocalDiffeomorphAt ⟨σ y, hσ.mapsTo hy⟩).contMDiffAt.mdifferentiableAt
    (by simp)
  have hyy : P (σ y) = y := hσ.apply_eq y hy
  have h2 : planeOrientation.PreservesAt planeOrientation (σ ∘ P) (σ y) :=
    (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      ((hσ.eventually_left_inv hP hy).mono fun z hz => hz.symm)
  have h3 := h1.of_comp_right (ψ := σ) h2 (by
    show MDifferentiableAt _ _ σ (P (σ y))
    rw [hyy]
    exact (hσ.contMDiffOn.contMDiffAt (hσ.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)) hd
  change S.orientation.PreservesAt planeOrientation σ (P (σ y)) at h3
  rwa [hyy] at h3

end IsBranch

/-- A complex structure on a surface is that of a uniformisation `P` when the branches of the
inverse of `P` are holomorphic. -/
def IsStructureOf (C : ComplexStructure S) (P : ℂ → S.carrier) : Prop :=
  ∀ V σ, IsBranch S P V σ → C.IsHolomorphicOn σ V

/-- **The complex structure of a uniformised surface.** -/
theorem IsSmoothUniformisation.exists_complexStructure (hP : IsSmoothUniformisation S Γ P) :
    ∃ C : ComplexStructure S, IsStructureOf C P := by
  let ι := {p : Set S.carrier × (S.carrier → ℂ) // IsBranch S P p.1 p.2}
  have hcov : ∀ y, ∃ i : ι, y ∈ i.1.1 := fun y => by
    obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective y
    obtain ⟨V, σ, hσ, hz, -⟩ := hP.exists_isBranch z
    exact ⟨⟨(V, σ), hσ⟩, hz⟩
  have hcomp : ∀ i j : ι, ∀ y ∈ i.1.1, y ∈ j.1.1 → ∃ a : ℂ, ∀ v,
      coordinateDifferential j.1.2 y v = a * coordinateDifferential i.1.2 y v := by
    intro i j y hi hj
    obtain ⟨a, -, ha⟩ := i.2.exists_eventually_eq j.2 hP hi hj
    refine ⟨deriv (moebius a) (i.1.2 y), fun v => ?_⟩
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) i.1.2 y :=
      (i.2.contMDiffOn.contMDiffAt (i.2.isOpen.mem_nhds hi)).mdifferentiableAt (by simp)
    have h1 := (differentiableAt_moebius a
      (i.2.mapsTo hi)).hasDerivAt.complexToReal_fderiv.hasMFDerivAt.comp y hd.hasMFDerivAt
    rw [coordinateDifferential, EventuallyEq.mfderiv_eq ha]
    exact DFunLike.congr_fun h1.mfderiv v
  obtain ⟨C, hC⟩ := ComplexStructure.exists_of_coordinates (fun i : ι => i.1.1) (fun i => i.1.2)
    (fun i => i.2.isOpen) hcov (fun i => i.2.contMDiffOn) (fun i y hy => i.2.preservesAt hP hy)
    hcomp
  exact ⟨C, fun V σ hσ => hC ⟨(V, σ), hσ⟩⟩

/-- A uniformisation is holomorphic for its complex structure. -/
theorem IsStructureOf.mdifferentiableAt {C : ComplexStructure S} (hC : IsStructureOf C P)
    (hP : IsSmoothUniformisation S Γ P) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := C.Curve) P z := by
  obtain ⟨V, σ, hσ, hzV, hσz⟩ := hP.exists_isBranch ⟨z, hz⟩
  let e : OpenPartialHomeomorph C.Curve ℂ := hσ.toOpenPartialHomeomorph hP
  have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := fun y hy =>
    (hC V σ hσ y hy).mdifferentiableWithinAt
  have h2 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target h1
      e.bijOn e.toPartialEquiv.invOn e.continuousOn_symm
  exact (h2 z ⟨P z, hzV, hσz⟩).mdifferentiableAt (e.open_target.mem_nhds ⟨P z, hzV, hσz⟩)

end LaszloRoute

end
