/-
Parametrisations of the translates of the hyperboloid plane.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Classification
import Canon.Lemmas.FloerApplications.Taubes.HyperboloidOperator

/-!
# Parametrisations of the translates of the plane

A curve with the image of a translate of the plane is the plane in a global coordinate.  In it
sections and forms along the curve are given by functions on `ℂ`, through the frame.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.nonempty_planeChart`: the coordinate.
* `FarFloer.Taubes.HyperboloidPlane.PlaneChart.sectionOf`, `formOf`: sections and forms.
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-- The point of the disc determines the coordinate. -/
theorem discMap_injective : Function.Injective discMap := fun a b h => by
  have ha := size_pos a
  have hb := size_pos b
  have hr := congrArg radiusSq h
  rw [radiusSq_discMap, radiusSq_discMap, div_eq_div_iff (by linarith) (by linarith)] at hr
  exact planeFun_injective (Prod.ext (by simp only [planeFun]; congr 1; linarith) h)

/-- The frame as a linear map. -/
def normalFrame (w : ℂ) : ℂ →L[ℝ] ℝ × Space3 :=
  normalScale w • (Complex.reCLM.smulRight (normal₁ w) + Complex.imCLM.smulRight (normal₂ w))

theorem normalFrame_apply (w ζ : ℂ) : normalFrame w ζ = planeVector w ζ := rfl

/-- A global coordinate of a curve on a translate of the plane. -/
structure PlaneChart (v : Parametrisation Space3) where
  /-- The point with a coordinate. -/
  point : ℂ → v.Domain
  /-- The coordinate of a point. -/
  coord : v.Domain → ℂ
  /-- The height of the translate. -/
  height : ℝ
  point_mem : ∀ w, point w ∈ v.interior
  coord_point : ∀ w, coord (point w) = w
  point_coord : ∀ z ∈ v.interior, point (coord z) = z
  contMDiff_point : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ point
  contMDiffOn_coord : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ coord v.interior
  isCompact_preimage : ∀ K : Set v.Domain, IsCompact K → K ⊆ v.interior → IsCompact (point ⁻¹' K)
  map_point : ∀ w, v.map (point w) = ((planeFun w).1 + height, discMap w)
  isPlaneCoordinate : ∀ z ∈ v.interior, ∃ c : ℂ, IsPlaneCoordinate v coord z c

namespace PlaneChart

variable {ι : Type*} [Unique ι] {u : ι → Parametrisation Space3} (P : ∀ k, PlaneChart (u k))

open Classical in
/-- The section with the given coefficient. -/
def sectionOf (h : ℂ → ℂ) : SectionAlong u := fun k z =>
  if z ∈ (u k).punctures then 0 else planeVector ((P k).coord z) (h ((P k).coord z))

open Classical in
/-- The form with the given coefficient. -/
def formOf (f : ℂ → ℂ) : FormAlong u := fun k z =>
  if z ∈ (u k).punctures then 0 else
    (normalFrame ((P k).coord z)).comp
      ((f ((P k).coord z) • ContinuousLinearMap.id ℝ ℂ).comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P k).coord z)))

end PlaneChart

/-- **A curve on a translate of the plane is the plane in a coordinate.** -/
theorem nonempty_planeChart {v : Parametrisation Space3} (hv : v.IsCurve form adaptedStructure)
    {a : ℝ} (him : v.image = (fun q : ℝ × Space3 => (q.1 + a, q.2)) '' range planeFun)
    (hpos : ∀ p ∈ v.punctures, ∃ C m, v.IsEnd form p 1 C m) : Nonempty (PlaneChart v) := by
  set s := v.shift (-a)
  have hs : s.image = range planeFun := by
    rw [image_shift, him, image_image]
    simp
  have hcur : s.IsCurve form structureMap := by
    refine (hv.shift (-a)).congr_structure fun q hq => ?_
    obtain ⟨w, rfl⟩ : q ∈ range planeFun := hs ▸ hq
    exact adaptedStructure_eq (discMap_two w)
  have hpos' : ∀ p ∈ s.punctures, ∃ C m, s.IsEnd form p 1 C m := fun p hp => by
    obtain ⟨C, m, h⟩ := hpos p hp
    exact ⟨C, m, h.shift (-a)⟩
  obtain ⟨k, hran, hinj, hk, hkK, hmap, -⟩ := exists_inverse_coordinate hcur hs hpos'
  have hi : s.interior = v.interior := rfl
  have hki : ∀ w, k w ∈ v.interior := fun w => hran ▸ mem_range_self w
  have hco : ∀ w, imageCoordinate s (k w) = w := fun w => by
    rw [imageCoordinate, hmap, coordinate_planeFun]
  have hkc : ∀ z ∈ v.interior, k (imageCoordinate s z) = z := fun z hz => by
    obtain ⟨w, rfl⟩ : z ∈ range k := by rw [hran]; exact hz
    rw [hco]
  obtain ⟨-, hT2, -, -, -, -, -, -⟩ := id hv
  have hO : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  refine ⟨⟨k, imageCoordinate s, a, hki, hco, hkc, hk, contMDiffOn_imageCoordinate hcur, hkK,
    fun w => ?_, fun z hz => ?_⟩⟩
  · have h := hmap w
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst h
      change (v.map (k w)).1 + -a = _ at h1
      show (v.map (k w)).1 = (planeFun w).1 + a
      linarith
    · exact (congrArg Prod.snd h : _)
  · obtain ⟨c, hc, -⟩ := exists_hasMFDerivAt_imageCoordinate hcur hs.subset hz
    refine ⟨c, fun h0 => ?_, hc, a, Filter.eventually_of_mem (hO.mem_nhds hz) fun y hy => ?_⟩
    · have hid : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (imageCoordinate s ∘ k) (imageCoordinate s z)
          (ContinuousLinearMap.id ℝ ℂ) := by
        rw [show imageCoordinate s ∘ k = id from funext hco]
        exact hasMFDerivAt_id _
      have hc' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (imageCoordinate s) (k (imageCoordinate s z))
          (c • ContinuousLinearMap.id ℝ ℂ) := by
        rw [hkc z hz]
        exact hc
      have hk' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (imageCoordinate s z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (imageCoordinate s z)) :=
        ((hk _).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1)
        ((hc'.comp _ hk').mfderiv.symm.trans hid.mfderiv)
      subst h0
      have h3 : (0 : ℂ) = 1 := by
        refine Eq.trans ?_ h2
        exact (zero_mul _).symm
      exact zero_ne_one h3
    · have h := map_eq_planeFun hs.subset (u := s) hy
      refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst h
        change (v.map y).1 + -a = _ at h1
        show (v.map y).1 = _ + a
        linarith
      · exact (congrArg Prod.snd h : _)

end FarFloer.Taubes.HyperboloidPlane

end
