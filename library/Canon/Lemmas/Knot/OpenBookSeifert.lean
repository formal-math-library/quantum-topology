/-
The pages of the open book of the three-sphere are Seifert surfaces of the unknot.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.OpenBookCharts
import Canon.Knot.Seifert
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The open book on the complement of the unknot, and its pages as Seifert surfaces

The angular coordinate of the open book of the great circle, read on the complement of the unknot
of the three-sphere, is a locally trivial fibre bundle over the circle, the closure of its fibre
over `θ` is the page at `θ`, every page is a closed disc, and near each of its points a page is
a smooth surface, with the axis as its boundary curve.  It
assembles these facts into the statements that every page is a Seifert surface of genus zero of
the unknot of the three-sphere, and that the genus of this unknot is zero.  Fibred knots are not
mentioned here; the consequences for them are in `Canon/Lemmas/Knot/OpenBookFibration.lean`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.OpenBook

/-- If a map is trivial over a neighbourhood of `b` with some fibre, then it is trivial over the
same neighbourhood with fibre its own fibre over `b`. -/
theorem exists_trivialization_preimage {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace Z] {p : Z → B} (e : Bundle.Trivialization F p) {b : B}
    (hb : b ∈ e.baseSet) : ∃ e' : Bundle.Trivialization (p ⁻¹' {b}) p, b ∈ e'.baseSet :=
  ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hb).symm, hb⟩

/-- The complement of the unknot of the three-sphere is the complement of the axis. -/
theorem compl_carrier_unknot_toSphere : Knot.unknot.toSphere.carrierᶜ = axisᶜ := by
  rw [carrier_unknot_toSphere]

/-- The angular coordinate of the open book on the complement of the unknot of the
three-sphere. -/
def unknotProj (x : ↥(Knot.unknot.toSphere.carrierᶜ)) : Circle :=
  proj (Homeomorph.setCongr compl_carrier_unknot_toSphere x)

/-- The angular coordinate on the complement of the unknot is the angular coordinate of the open
book after the identification of the two complements. -/
theorem unknotProj_eq :
    unknotProj = proj ∘ Homeomorph.setCongr compl_carrier_unknot_toSphere := rfl

/-- The angular coordinate on the complement of the unknot is continuous. -/
theorem continuous_unknotProj : Continuous unknotProj :=
  continuous_proj.comp (Homeomorph.setCongr compl_carrier_unknot_toSphere).continuous

/-- The angular coordinate on the complement of the unknot is a trivial fibre bundle with fibre
the open unit disc. -/
def unknotTrivialization : Bundle.Trivialization (Metric.ball (0 : ℂ) 1) unknotProj :=
  trivialization.compHomeomorph (Homeomorph.setCongr compl_carrier_unknot_toSphere)

/-- The trivialization of the angular coordinate on the complement of the unknot is defined over
the whole circle. -/
theorem unknotTrivialization_baseSet : unknotTrivialization.baseSet = Set.univ := rfl

/-- The angular coordinate on the complement of the unknot is locally trivial, with fibre its own
fibre. -/
theorem exists_trivialization_unknotProj (z : Circle) :
    ∃ e : Bundle.Trivialization (unknotProj ⁻¹' {z}) unknotProj, z ∈ e.baseSet :=
  exists_trivialization_preimage unknotTrivialization (Set.mem_univ z)

/-- The fibre over `θ` of the angular coordinate on the complement of the unknot is the page at
`θ` with the axis removed. -/
theorem image_unknotProj_fibre (θ : Circle) :
    (Subtype.val : ↥(Knot.unknot.toSphere.carrierᶜ) → _) '' (unknotProj ⁻¹' {θ}) =
      page θ \ axis := by
  rw [← image_fibre]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Homeomorph.setCongr compl_carrier_unknot_toSphere y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Homeomorph.setCongr compl_carrier_unknot_toSphere).symm y, ?_, rfl⟩
    change proj (Homeomorph.setCongr compl_carrier_unknot_toSphere
      ((Homeomorph.setCongr compl_carrier_unknot_toSphere).symm y)) ∈ ({θ} : Set Circle)
    rw [Homeomorph.apply_symm_apply]
    exact hy

/-- The closure of the fibre over `θ` of the angular coordinate on the complement of the unknot
is the page at `θ`. -/
theorem closure_image_unknotProj_fibre (θ : Circle) :
    closure ((Subtype.val : ↥(Knot.unknot.toSphere.carrierᶜ) → _) '' (unknotProj ⁻¹' {θ})) =
      page θ := by
  rw [image_unknotProj_fibre, closure_page_diff_axis]

/-- Near each of its points off the axis, a page of the open book is a smooth surface without
boundary. -/
theorem isSurfaceAt_page (θ : Circle) {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ page θ \ axis) : IsSurfaceAt (page θ) p :=
  exists_chart_page_of_not_mem_axis θ hp

/-- Near each point of the axis, a page of the open book is a smooth surface with boundary curve
the axis. -/
theorem isSurfaceWithEdgeAt_page (θ : Circle) {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ axis) : IsSurfaceWithEdgeAt (page θ) axis p :=
  exists_chart_page_of_mem_axis θ hp

/-- Every page of the open book is a Seifert surface of the unknot of the three-sphere. -/
theorem isSeifertSurface_page (θ : Circle) : IsSeifertSurface Knot.unknot.toSphere (page θ) := by
  refine ⟨⟨0, isOfType_page θ⟩, ?_, ?_⟩
  · rw [carrier_unknot_toSphere]
    exact fun p hp => isSurfaceAt_page θ hp
  · rw [carrier_unknot_toSphere]
    exact fun p hp => isSurfaceWithEdgeAt_page θ hp

/-- The genus of the unknot of the three-sphere is zero: a page of the open book is a Seifert
surface of genus zero. -/
theorem genus_unknot_toSphere : Knot.genus Knot.unknot.toSphere = 0 := by
  have h : (0 : ℕ) ∈ {g | ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface Knot.unknot.toSphere F ∧ Surface.IsOfType F g 1 0} :=
    ⟨page 1, isSeifertSurface_page 1, isOfType_page 1⟩
  exact Nat.le_zero.1 (Nat.sInf_le h)

end Knot.OpenBook
