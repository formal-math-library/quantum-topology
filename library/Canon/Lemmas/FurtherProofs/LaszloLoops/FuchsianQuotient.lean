/-
The Riemann surfaces of the points of Teichmüller space and of their conjugates.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.Lemmas.FurtherProofs.LaszloRoute.MovingSurface
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# The surface of a marking

The quotient of the upper half-plane by the group of a point of Teichmüller space is a compact
connected Riemann surface, and so is the quotient by the conjugate group.

## Main definitions

* `LaszloLoops.reflectionGL`: the reflection `z ↦ -z̄`.

## Main results

* `LaszloLoops.exists_isUniformisation`: discrete groups acting freely and cocompactly.
* `LaszloLoops.exists_isUniformisation_mirrorMarking`: the conjugate surface of a point of
  Teichmüller space.
-/

noncomputable section

open Set Filter FlatConnection QuantumRep.SUn UpperHalfPlane
open scoped MatrixGroups Manifold ContDiff Topology

namespace LaszloLoops

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The Riemann surface of a marking** whose group is discrete and acts freely and
cocompactly. -/
theorem exists_isUniformisation [DiscreteTopology h.range]
    (hfree : ∀ a ∈ h.range, ∀ z : ℍ, a • z = z → a = 1) {K : Set ℍ} (hK : IsCompact K)
    (hcov : ∀ z, ∃ a ∈ h.range, a • z ∈ K) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (P : ℂ → X),
      RiemannSurface X ∧ CompactSpace X ∧ ConnectedSpace X ∧ IsUniformisation h P := by
  have : IsCancelSMul h.range ℍ := ⟨fun a b z e => by
    have hz : (b⁻¹ * a) • z = z := by rw [mul_smul, e, inv_smul_smul]
    exact (inv_mul_eq_one.1 (Subtype.ext (hfree _ (b⁻¹ * a).2 z hz))).symm⟩
  let q : ℍ → MulAction.orbitRel.Quotient h.range ℍ := Quotient.mk _
  have hq : IsQuotientCoveringMap q h.range :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hl := hq.isCoveringMap.isLocalHomeomorph
  let : ChartedSpace ℂ (MulAction.orbitRel.Quotient h.range ℍ) := hl.chartedSpace hq.surjective
  have hC : Manifold.HasContMDiffTransitions 𝓘(ℂ) ω q := fun x y e => by
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 e.symm)
    exact ⟨fun z => (a : SL(2, ℝ)) • z, (UpperHalfPlane.contMDiff_smul
      (g := Matrix.SpecialLinearGroup.toGL (a : SL(2, ℝ))) (by simp)).contMDiffAt, ha,
      Eventually.of_forall fun z => hq.map_smul a⟩
  have := Manifold.isManifold_chartedSpace hl hq.surjective hC
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q :=
    (Manifold.isLocalDiffeomorph_chartedSpace hl hq.surjective hC).mdifferentiable (by simp)
  refine ⟨MulAction.orbitRel.Quotient h.range ℍ, inferInstance, inferInstance,
    fun z => q (ofComplex z), { toIsManifold := inferInstance, toT2Space := inferInstance }, ⟨?_⟩,
    hq.surjective.connectedSpace hq.continuous, fun z => ?_, fun z => ?_, fun p => ?_,
    fun z z' => ?_⟩
  · refine (congrArg IsCompact (eq_univ_iff_forall.2 fun y => ?_)).mp (hK.image hq.continuous)
    obtain ⟨z, rfl⟩ := hq.surjective y
    obtain ⟨a, ha, hz⟩ := hcov z
    exact ⟨a • z, hz, hq.map_smul ⟨a, ha⟩⟩
  · exact (hd _).comp (z : ℂ) (mdifferentiableAt_ofComplex z.im_pos)
  · obtain ⟨e, hz, he⟩ := hl z
    refine ⟨((↑) : ℍ → ℂ) '' e.source, isOpenEmbedding_coe.image_mem_nhds.2
      (e.open_source.mem_nhds hz), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [ofComplex_apply, he] at hxy
    exact congrArg _ (e.injOn hx hy hxy)
  · obtain ⟨z, rfl⟩ := hq.surjective p
    exact ⟨z, by simp only [ofComplex_apply]⟩
  · simp only [ofComplex_apply]
    rw [eq_comm, hq.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨⟨_, y, rfl⟩, e⟩ => ⟨y, e⟩, fun ⟨y, e⟩ => ⟨⟨h y, y, rfl⟩, e⟩⟩

/-- The conjugate marking is trivial on the centre too. -/
theorem mirrorMarking_centre (hh : IsTeichmullerPoint h) :
    mirrorMarking h (SurfaceGroupExtension.centre g) = 1 := by
  rw [mirrorMarking, MonoidHom.comp_apply, hh.1, map_one]

/-- The reflection `z ↦ -z̄` in the group that acts on the upper half-plane. -/
def reflectionGL : GL (Fin 2) ℝ :=
  ⟨reflection, reflection, reflection_mul_self, reflection_mul_self⟩

/-- The reflection is an involution of the half-plane. -/
theorem reflectionGL_smul_smul (z : ℍ) : reflectionGL • reflectionGL • z = z := by
  rw [← mul_smul, show reflectionGL * reflectionGL = 1 from Units.ext reflection_mul_self, one_smul]

/-- The conjugate marking acts by the transformations of the marking read in the reflection. -/
theorem mirrorMarking_smul (h : SurfaceGroupExtension g →* SL(2, ℝ)) (y : SurfaceGroupExtension g)
    (z : ℍ) : mirrorMarking h y • z = reflectionGL • h y • reflectionGL • z := by
  change Matrix.SpecialLinearGroup.mapGL ℝ (mirrorMarking h y) • z =
    reflectionGL • Matrix.SpecialLinearGroup.mapGL ℝ (h y) • reflectionGL • z
  rw [← mul_smul, ← mul_smul]
  exact congrArg (· • z) (Units.ext rfl)

/-- **The conjugate surface** of a point of Teichmüller space. -/
theorem exists_isUniformisation_mirrorMarking (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (P : ℂ → X),
      RiemannSurface X ∧ CompactSpace X ∧ ConnectedSpace X ∧
        IsUniformisation (mirrorMarking h) P := by
  obtain ⟨hfree, K, hK, hcov⟩ := LaszloRoute.isTeichmullerPoint_action hg hh
  have := hh.2.2.1
  have hinv : ∀ a, reflectConj (reflectConj a) = a := fun a => Subtype.ext <| by
    change reflection * (reflection * a.1 * reflection) * reflection = a.1
    simp only [mul_assoc, reflection_mul_self, mul_one]
    rw [← mul_assoc, reflection_mul_self, one_mul]
  have hcont : Continuous reflectConj := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hmem : ∀ a ∈ (mirrorMarking h).range, reflectConj a ∈ h.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, (hinv _).symm⟩
  have : DiscreteTopology (mirrorMarking h).range :=
    DiscreteTopology.of_continuous_injective (f := fun a => (⟨_, hmem a.1 a.2⟩ : h.range))
      ((hcont.comp continuous_subtype_val).subtype_mk _) fun a b e => Subtype.ext <| by
        have e' : reflectConj a.1 = reflectConj b.1 := congrArg Subtype.val e
        rw [← hinv a.1, ← hinv b.1, e']
  refine exists_isUniformisation (K := (reflectionGL • ·) '' K) ?_
    (hK.image (continuous_const_smul _)) fun z => ?_
  · rintro _ ⟨y, rfl⟩ z hz
    rw [mirrorMarking_smul] at hz
    have h1 := congrArg (reflectionGL • ·) hz
    simp only [reflectionGL_smul_smul] at h1
    rw [mirrorMarking, MonoidHom.comp_apply, hfree (h y) ⟨y, rfl⟩ _ h1, map_one]
  · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hcov (reflectionGL • z)
    exact ⟨_, ⟨y, rfl⟩, _, hy, (mirrorMarking_smul h y z).symm⟩

end LaszloLoops
