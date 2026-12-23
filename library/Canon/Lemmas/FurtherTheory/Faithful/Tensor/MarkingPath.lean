/-
The equivariant maps of the half-plane along a path in Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeFamily
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive

/-!
# Paths in Teichmüller space

The points of a smooth path in Teichmüller space are related by a smooth family of equivariant maps
of the half-plane.  The derivative in the time of their Beltrami coefficients represents the
velocity of the path.

## Main definitions

* `FurtherTheory.Faithful.pathMap`
* `FurtherTheory.Faithful.beltramiVelocity`
-/

open Complex MeasureTheory Set Filter Topology Function
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Parameter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℝ × ℂ → V}
  (hf : ContDiffOn ℝ ∞ f (univ ×ˢ upperHalfPlaneSet)) (t : ℝ)
include hf

/-- A smooth family is smooth at each point. -/
theorem contDiffAt_param {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ContDiffAt ℝ ∞ f (t, z) :=
  hf.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds (mk_mem_prod (mem_univ t) hz))

/-- The derivative in the time is a directional derivative. -/
theorem deriv_param {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    deriv (fun r => f (r, z)) t = fderiv ℝ f (t, z) (1, 0) :=
  (((contDiffAt_param hf t hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))).deriv

/-- The derivative in the time of a smooth family is smooth. -/
theorem contDiffOn_deriv_param :
    ContDiffOn ℝ ∞ (fun z => deriv (fun r => f (r, z)) t) upperHalfPlaneSet := by
  refine ContDiffOn.congr (fun z hz => ?_) fun z hz => deriv_param hf t hz
  exact ((((contDiffAt_param hf t hz).fderiv_right (m := ∞) (by simp)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).contDiffWithinAt

/-- **Differentiation under the integral over the surface** in the time. -/
theorem hasDerivAt_integral_cutoff [CompleteSpace V] {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) : HasDerivAt (fun r => ∫ z, χ z • f (r, z))
      (∫ z, χ z • deriv (fun r => f (r, z)) t) t := by
  have h1 := ((contDiffOn_integral_cutoff hχ isOpen_univ hf).contDiffAt univ_mem
    (x := t)).differentiableAt (by simp)
  have h2 := cderiv_integral hχ isOpen_univ hf (mem_univ t) (1, 0)
  simp only [cderiv, paramVector, map_zero, smul_zero, add_zero, Prod.mk_zero_zero] at h2
  refine h1.hasDerivAt.congr_deriv ((fderiv_apply_one_eq_deriv).symm.trans (h2.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_))))
  by_cases hz : z ∈ upperHalfPlaneSet
  · exact congrArg (χ z • ·) (deriv_param hf t hz).symm
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end Parameter

variable {g : ℕ}

/-- The equivariant maps of the half-plane from the first point of a path in Teichmüller space to
the others. -/
def pathMap (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (χ : ℂ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  averagePoint (markingHom (c 0)) (markingHom (c t)) χ z

/-- The conjugate of the velocity of the Beltrami coefficients of the maps of a path. -/
def beltramiVelocity (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (χ : ℂ → ℝ) (z : ℂ) : ℂ :=
  conj (deriv (fun t => dzbar (pathMap c χ t) z) 0)

variable {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
  {χ : ℂ → ℝ} (hχ : IsCutoff (markingHom (c 0)) χ)
include hg hc hχ

/-- The maps preserve the half-plane. -/
theorem mapsTo_pathMap (t : ℝ) : MapsTo (pathMap c χ t) upperHalfPlaneSet upperHalfPlaneSet :=
  fun _ hz => (hχ.averagePoint_spec (isProperCocompact_markingHom hg (hc.1 0)) _ hz).1

/-- The first map is the identity. -/
theorem pathMap_zero {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : pathMap c χ 0 z = z :=
  hχ.averagePoint_self (isProperCocompact_markingHom hg (hc.1 0)) hz

/-- The maps are equivariant. -/
theorem pathMap_moebius (t : ℝ) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    pathMap c χ t (moebius (FreeGroup.lift (markedGenerator (c 0)) w) z) =
      moebius (FreeGroup.lift (markedGenerator (c t)) w) (pathMap c χ t z) := by
  rw [← markingHom_mk hg (hc.1 0), ← markingHom_mk hg (hc.1 t)]
  exact hχ.averagePoint_moebius (isProperCocompact_markingHom hg (hc.1 0)) _ _ hz

/-- The maps are smooth in the time and the point. -/
theorem contDiffOn_pathMap :
    ContDiffOn ℝ ∞ (uncurry (pathMap c χ)) (univ ×ˢ upperHalfPlaneSet) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have h1 : ∀ γ i j, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun p => (markingHom (c p) γ).1 i j) t := fun γ => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    simp only [markingHom_mk hg (hc.1 _)]
    exact contMDiffAt_lift (fun x i j => (hc.2 x i j).contDiffAt.contMDiffAt) w
  have h2 := hχ.contMDiffAt_averagePoint (isProperCocompact_markingHom hg (hc.1 0)) h1 hz
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact h2.contDiffAt.contDiffWithinAt

/-- The velocity of the Beltrami coefficients is smooth. -/
theorem contDiffOn_beltramiVelocity : ContDiffOn ℝ ∞ (beltramiVelocity c χ) upperHalfPlaneSet :=
  conjCLE.contDiff.comp_contDiffOn
    (contDiffOn_deriv_param (contDiffOn_dz_param isOpen_univ (contDiffOn_pathMap hg hc hχ)).2 0)

end FurtherTheory.Faithful

end
