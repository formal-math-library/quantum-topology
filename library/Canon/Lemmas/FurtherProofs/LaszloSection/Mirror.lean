/-
The conjugate of the curve of a point of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherProofs.LaszloSection.Smoothing
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# The reflected action

The reflection `z ↦ -z̄` carries the action of a group on the half-plane to the action through the
conjugate matrices.  Over a point of Teichmüller space this is the action of the surface group for
the conjugate curve, and the points over the marked point of this curve are one orbit.

## Main definitions

* `FurtherProofs.LaszloSection.mirror`: the reflection.
* `FurtherProofs.LaszloSection.mirrorHom`: the action for the conjugate curve.

## Main results

* `FurtherProofs.LaszloSection.isProperCocompact_mirror` and
  `FurtherProofs.LaszloSection.isCutoff_mirror`: the reflected action.
* `FurtherProofs.LaszloSection.offMarked_mirrorHom`: the orbit of the marked point.
-/

open Complex MeasureTheory Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

/-- The reflection `z ↦ -z̄` of the plane. -/
def mirror : ℂ ≃ₗᵢ[ℝ] ℂ :=
  conjLIE.trans (LinearIsometryEquiv.neg ℝ)

/-- The values of the reflection. -/
theorem mirror_apply (z : ℂ) : mirror z = -conj z :=
  rfl

/-- The reflection is an involution. -/
theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by
  simp [mirror_apply]

/-- The reflection fixes `i`. -/
theorem mirror_I : mirror I = I := by
  simp [mirror_apply]

/-- The reflection preserves the half-plane. -/
theorem mirror_mem {z : ℂ} : mirror z ∈ upperHalfPlaneSet ↔ z ∈ upperHalfPlaneSet := by
  simp [mirror_apply, upperHalfPlaneSet]

/-- The action of the conjugate matrix. -/
theorem moebius_reflectConj (a : SL(2, ℝ)) (z : ℂ) :
    moebius (reflectConj a) z = mirror (moebius a (mirror z)) := by
  have h1 : (reflectConj a).1 = !![a 0 0, -a 0 1; -a 1 0, a 1 1] := by
    change reflection * a.1 * reflection = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h2 : ∀ i j, reflectConj a i j = !![a 0 0, -a 0 1; -a 1 0, a 1 1] i j := fun i j =>
    congrFun (congrFun h1 i) j
  simp only [moebius, h2, mirror_apply, map_div₀, map_add, map_mul, map_neg, conj_conj, conj_ofReal,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ofReal_neg]
  rw [← neg_div]
  congr 1 <;> ring

section Group

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The reflected action is properly discontinuous and cocompact. -/
theorem isProperCocompact_mirror (h : IsProperCocompact ι) :
    IsProperCocompact (reflectConj.comp ι) := by
  have hs : ∀ {K : Set ℂ}, K ⊆ upperHalfPlaneSet → mirror '' K ⊆ upperHalfPlaneSet := fun hK =>
    image_subset_iff.2 fun z hz => mirror_mem.2 (hK hz)
  refine ⟨fun K L hK hKU hL hLU => (h.1 _ _ (hK.image mirror.continuous) (hs hKU)
    (hL.image mirror.continuous) (hs hLU)).subset ?_, ?_⟩
  · rintro γ ⟨z, hz, hγ⟩
    rw [MonoidHom.comp_apply, moebius_reflectConj] at hγ
    exact ⟨_, ⟨z, hz, rfl⟩, _, hγ, mirror_mirror _⟩
  · obtain ⟨K, hK, hKU, hcov⟩ := h.2
    refine ⟨_, hK.image mirror.continuous, hs hKU, fun z hz => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov _ (mirror_mem.2 hz)
    exact ⟨γ, _, hγ, (moebius_reflectConj _ _).symm⟩

/-- A cut-off function for the reflected action gives one for the action. -/
theorem isCutoff_mirror (hχ : IsCutoff (reflectConj.comp ι) χ) : IsCutoff ι (χ ∘ mirror) where
  contDiff := hχ.contDiff.comp mirror.contDiff
  hasCompactSupport := hχ.hasCompactSupport.comp_homeomorph mirror.toHomeomorph
  tsupport_subset := (tsupport_comp_subset_preimage χ mirror.continuous).trans fun _ hz =>
    mirror_mem.1 (hχ.tsupport_subset hz)
  nonneg _ := hχ.nonneg _
  periodize_eq z hz := by
    rw [← hχ.periodize_eq _ (mirror_mem.2 hz)]
    refine finsum_congr fun γ => ?_
    rw [MonoidHom.comp_apply, moebius_reflectConj, mirror_mirror]
    rfl

end Group

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The action of the surface group for the conjugate curve. -/
def mirrorHom (h : SurfaceGroupExtension g →* SL(2, ℝ)) : RelatorGroup g →* SL(2, ℝ) :=
  reflectConj.comp (markingHom h)

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
include hg hh

/-- The values at the generators. -/
theorem mirrorHom_of (x : Fin g × Fin 2) :
    mirrorHom h (PresentedGroup.of x) = markedGenerator (mirrorMarking h) x :=
  congrArg reflectConj (markingHom_of hg hh x)

/-- The action is properly discontinuous and cocompact. -/
theorem isProperCocompact_mirrorHom : IsProperCocompact (mirrorHom h) :=
  isProperCocompact_mirror (isProperCocompact_markingHom hg hh)

/-- Small discs round the marked point have disjoint translates. -/
theorem eventually_isMarkedDisc_mirrorHom :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsMarkedDisc (mirrorHom h) r :=
  eventually_isMarkedDisc (isProperCocompact_mirrorHom hg hh) fun _ hγ =>
    eq_one_of_moebius_eq_self (isProperCocompact_mirrorHom hg hh)
      (fun _ => isOfFinOrder_relatorGroup hg) (by simp [upperHalfPlaneSet]) hγ

/-- The points off the orbit of the marked point. -/
theorem offMarked_mirrorHom :
    offMarked (mirrorHom h) = {z | 0 < z.im} \ markedOrbit (mirrorMarking h) := by
  have h1 : (mirrorHom h).comp (SurfaceGroupExtension.toSurfaceGroup g) = mirrorMarking h :=
    PresentedGroup.ext fun o => by
      rcases o with _ | x
      · refine Eq.trans ?_ (congrArg reflectConj hh.1).symm
        simp [SurfaceGroupExtension.toSurfaceGroup]
      · simp [SurfaceGroupExtension.toSurfaceGroup, mirrorHom_of hg hh, markedGenerator]
  have h2 : (mirrorMarking h).comp ((PresentedGroup.mk _).comp (FreeGroup.map some)) =
      (mirrorHom h).comp (PresentedGroup.mk _) := FreeGroup.ext_hom _ _ fun x => by
    simp only [MonoidHom.comp_apply, FreeGroup.map.of]
    exact (mirrorHom_of hg hh x).symm
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  ext z
  refine and_congr_right fun hz => ⟨?_, fun h3 γ hγ => h3 ?_⟩
  · rintro h3 ⟨y, rfl⟩
    refine h3 (SurfaceGroupExtension.toSurfaceGroup g y)⁻¹ ?_
    simp only [← h1, MonoidHom.comp_apply]
    rw [← moebius_coe, map_inv]
    exact moebius_inv_moebius _ hI
  · obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ γ⁻¹
    refine ⟨PresentedGroup.mk _ (FreeGroup.map some w), ?_⟩
    simp only [← moebius_coe]
    rw [show mirrorMarking h (PresentedGroup.mk _ (FreeGroup.map some w)) =
      mirrorHom h (PresentedGroup.mk _ w) from congrArg (fun φ : FreeGroup _ →* _ => φ w) h2, hw,
      UpperHalfPlane.coe_I, ← hγ, map_inv, moebius_inv_moebius _ hz]

end FurtherProofs.LaszloSection
