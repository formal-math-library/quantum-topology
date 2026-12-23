/-
The quotients of the half-plane by a smooth family of groups on one surface.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.FurtherProofs.LaszloRoute.HalfPlaneFamily

/-!
# A family of uniformisations of one surface

When smooth maps of the half-plane carry one Fuchsian group to others, the quotients are
identified with one surface: there are smooth families of maps of the half-plane onto it with these
groups.

## Main results

* `LaszloRoute.IsSmoothUniformisation.mirror`: the conjugate curve.
* `LaszloRoute.IsHalfPlaneFamily.isSmoothUniformisation`: the maps onto the surface.
-/

noncomputable section

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set UpperHalfPlane
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

variable {g : ℕ}

/-- A covering with the orbits of one group as fibres, after a homeomorphism that carries the
orbits of another group to them, is a covering with the orbits of the other group as fibres. -/
theorem isQuotientCoveringMap_comp {X : Type*} [TopologicalSpace X] {Γ Γ' : Subgroup SL(2, ℝ)}
    {q : ℍ → X} (hq : IsQuotientCoveringMap q Γ) (Φ : ℍ ≃ₜ ℍ)
    (hfree : ∀ a ∈ Γ', ∀ z : ℍ, a • z = z → a = 1)
    (horb : ∀ z z' : ℍ, (∃ a ∈ Γ', a • z' = z) ↔ ∃ a ∈ Γ, a • Φ z' = Φ z) :
    IsQuotientCoveringMap (q ∘ Φ) Γ' := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨hq.isCoveringMap.comp_homeomorph Φ, hq.surjective.comp Φ.surjective, inferInstance,
      ⟨fun a b z h => ?_⟩, fun {z z'} => ?_⟩
  · have hz : (b⁻¹ * a) • z = z := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (Subtype.ext (hfree _ (b⁻¹ * a).2 z hz))).symm
  · refine hq.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, hbz⟩ := (horb z z').2 ⟨a, a.2, ha⟩
      exact ⟨⟨b, hb⟩, hbz⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha, haz⟩ := (horb z z').1 ⟨b, b.2, hb⟩
      exact ⟨⟨a, ha⟩, haz⟩

/-- **The conjugate curve**: a uniformisation read in the reflection is one of the surface with
the opposite orientation by the group of the conjugate curve. -/
theorem IsSmoothUniformisation.mirror {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S h.range P) :
    IsSmoothUniformisation S.reverse (mirrorMarking h).range fun z => P (-conj z) := by
  have hm : ∀ z : ℍ, 0 < (-conj (z : ℂ)).im := fun z => neg_conj_mem z.im_pos
  have hc : Continuous fun z : ℍ => (⟨-conj (z : ℂ), hm z⟩ : ℍ) :=
    isEmbedding_coe.continuous_iff.2 (reflectionCLE.continuous.comp continuous_coe)
  let Φ : ℍ ≃ₜ ℍ :=
    { toFun := fun z => ⟨-conj (z : ℂ), hm z⟩
      invFun := fun z => ⟨-conj (z : ℂ), hm z⟩
      left_inv := fun z => UpperHalfPlane.ext (neg_conj_neg_conj z)
      right_inv := fun z => UpperHalfPlane.ext (neg_conj_neg_conj z)
      continuous_toFun := hc
      continuous_invFun := hc }
  have key : ∀ y (z : ℍ), h y • Φ z = Φ (mirrorMarking h y • z) := fun y z => by
    refine UpperHalfPlane.ext ((moebius_coe _ _).symm.trans ?_)
    show moebius (h y) (-conj (z : ℂ)) = -conj ((mirrorMarking h y • z : ℍ) : ℂ)
    rw [← moebius_coe, ← neg_conj_neg_conj (moebius (h y) _), ← moebius_reflectConj,
      neg_conj_neg_conj]
    rfl
  have hloc : ∀ z : ℍ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => P (-conj z)) z := fun z =>
    (reflectionCLE.toDiffeomorph.isLocalDiffeomorph (z : ℂ)).comp (𝓡 2) _
      (hP.isLocalDiffeomorphAt (Φ z))
  refine ⟨isQuotientCoveringMap_comp hP.isQuotientCoveringMap Φ ?_ fun z z' => ⟨?_, ?_⟩, hloc,
    fun z => ?_⟩
  · rintro _ ⟨y, rfl⟩ z hz
    have := hP.isQuotientCoveringMap.isCancelSMul
    have h1 : (⟨h y, y, rfl⟩ : h.range) • Φ z = (1 : h.range) • Φ z := by
      rw [one_smul]
      exact (key y z).trans (congrArg Φ hz)
    have h2 := congrArg Subtype.val (IsCancelSMul.right_cancel _ _ _ h1)
    exact (congrArg reflectConj h2).trans (map_one _)
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, key y z'⟩
  · rintro ⟨_, ⟨y, rfl⟩, h1⟩
    exact ⟨_, ⟨y, rfl⟩, Φ.injective ((key y z').symm.trans h1)⟩
  · have h1 : planeOrientation.PreservesAt (-planeOrientation) (fun z => -conj z) (z : ℂ) :=
      Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (o := planeOrientation)
        (o₂ := planeOrientation) rfl rfl
        (reflectionCLE.hasFDerivAt.hasMFDerivAt (x := (z : ℂ))).mfderiv
        (by rw [det_reflectionCLE]; norm_num)
    exact (hP.preservesAt (Φ z)).neg_neg.comp (f := fun z => -conj z) (x := (z : ℂ)) h1
      ((hP.isLocalDiffeomorphAt (Φ z)).contMDiffAt.mdifferentiableAt (by simp))
      reflectionCLE.differentiableAt.mdifferentiableAt

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Set T}
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w v : T → ℂ → ℂ}

/-- **The quotients of a moving group on one surface.** -/
theorem IsHalfPlaneFamily.isSmoothUniformisation (hw : IsHalfPlaneFamily U h t₀ w)
    (hv : ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, v t z ∈ upperHalfPlaneSet ∧ w t (v t z) = z ∧
      v t (w t z) = z) {t : T} (ht : t ∈ U) (hvt : ContDiffOn ℝ ∞ (v t) upperHalfPlaneSet)
    {S : BordismB.ClosedOrientedManifold 2} {P₀ : ℂ → S.carrier}
    (hP₀ : IsSmoothUniformisation S (h t₀).range P₀) :
    IsSmoothUniformisation S (h t).range fun z => P₀ (v t z) := by
  have hH := isOpen_upperHalfPlaneSet
  have hwt := hw.contDiffOn_slice ht
  have hmaps : ∀ z ∈ upperHalfPlaneSet, w t z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ (w t) z).det :=
    fun z hz => ⟨(hw.bijOn t ht).mapsTo hz, hw.det_pos t ht z hz⟩
  have hP₀s : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ P₀ upperHalfPlaneSet := fun z hz =>
    (hP₀.isLocalDiffeomorphAt ⟨z, hz⟩).contMDiffAt.contMDiffWithinAt
  have hPt : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => P₀ (v t z)) upperHalfPlaneSet :=
    hP₀s.comp hvt.contMDiffOn fun z hz => (hv t ht z hz).1
  let Φ : ℍ ≃ₜ ℍ :=
    { toFun := fun z => ⟨v t z, (hv t ht z z.im_pos).1⟩
      invFun := fun z => ⟨w t z, (hmaps z z.im_pos).1⟩
      left_inv := fun z => UpperHalfPlane.ext (hv t ht z z.im_pos).2.1
      right_inv := fun z => UpperHalfPlane.ext (hv t ht z z.im_pos).2.2
      continuous_toFun := isEmbedding_coe.continuous_iff.2
        (hvt.continuousOn.comp_continuous continuous_coe fun z => z.im_pos)
      continuous_invFun := isEmbedding_coe.continuous_iff.2
        (hwt.continuousOn.comp_continuous continuous_coe fun z => z.im_pos) }
  have hpres : ∀ z : ℍ, planeOrientation.PreservesAt S.orientation (fun z => P₀ (v t z)) z := by
    intro z
    obtain ⟨h1, h2, -⟩ := hv t ht z z.im_pos
    have hd := (hwt.contDiffAt (hH.mem_nhds h1)).differentiableAt (by simp)
    have h3 := preservesAt_plane_of_det_pos hd.hasFDerivAt (hmaps _ h1).2
    have h4 := h3.of_comp_right (o'' := S.orientation) (ψ := fun z => P₀ (v t z))
      ((hP₀.preservesAt ⟨_, h1⟩).congr_of_eventuallyEq ?_)
      (((hPt.contMDiffAt (hH.mem_nhds (hmaps _ h1).1)).mdifferentiableAt (by simp)))
      hd.mdifferentiableAt
    · rwa [h2] at h4
    · filter_upwards [hH.mem_nhds h1] with x hx using congrArg P₀ (hv t ht x hx).2.2.symm
  refine ⟨isQuotientCoveringMap_comp hP₀.isQuotientCoveringMap Φ (hw.eq_one t ht)
    fun z z' => ?_, fun z => ?_, hpres⟩
  · have key : ∀ y, v t ((h t y • z' : ℍ) : ℂ) = moebius (h t₀ y) (v t z') := fun y => by
      have h1 := hv t ht z' z'.im_pos
      rw [← moebius_coe]
      conv_lhs => rw [← h1.2.1, ← hw.map_moebius t ht y _ h1.1]
      exact (hv t ht _ (moebius_mem _ h1.1)).2.2
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, UpperHalfPlane.ext ((moebius_coe _ (Φ z')).symm.trans (key y).symm)⟩
    · rintro ⟨_, ⟨y, rfl⟩, h1⟩
      exact ⟨_, ⟨y, rfl⟩, Φ.injective (UpperHalfPlane.ext ((key y).trans
        ((moebius_coe _ (Φ z')).trans (congrArg ((↑) : ℍ → ℂ) h1))))⟩
  · obtain ⟨A, hA, -⟩ := hpres z
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hH.mem_nhds z.im_pos] with x hx using hPt.contMDiffAt (hH.mem_nhds hx)
    · rw [show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => P₀ (v t z)) z : _ → _) = A from
        funext fun v => (hA v).symm]
      exact A.bijective

end LaszloRoute

end
