import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Published2.CurveGraph

/-!
# Maps between curve graphs

The proofs take the image of a class of essential curves under a homeomorphism of surfaces, and the
class of a curve of a punctured surface in the closed surface, by the choice of a curve of the
class.  These are the official maps.

## Main results

* `Published2.Links.CurveGraphMaps.congrFun_eq`: the image of a class under a homeomorphism.
* `Published2.Links.CurveGraphMaps.curveGraphCongr_eq`: the isomorphism of curve graphs.
* `Published2.Links.CurveGraphMaps.fill_eq`: the class with the puncture filled in.
-/

open Surface

namespace Published2.Links.CurveGraphMaps

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The image of a class of essential curves under a homeomorphism of surfaces is the official
one. -/
theorem congrFun_eq (e : S ≃ₜ T) (a : EssentialCurveClass S) :
    a.congrFun e = CurveGraph.classEquiv e a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_congrFun e ⟨hC, rfl⟩)
    ⟨hC.image e, rfl⟩

/-- The isomorphism of curve graphs given by a homeomorphism of surfaces is the official one. -/
theorem curveGraphCongr_eq (e : S ≃ₜ T) : curveGraphCongr e = CurveGraph.iso e :=
  RelIso.ext (congrFun_eq e)

/-- On a closed surface every class of the surface less one point has an official image: its curves
are essential in the closed surface. -/
theorem exists_isEssentialCurve_image [CompactSpace S] [T2Space S] {p : S}
    (a : EssentialCurveClass ({p}ᶜ : Set S)) : ∃ C ∈ a, IsEssentialCurve (Subtype.val '' C) := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact ⟨C, ⟨hC, rfl⟩, hC.image_val⟩

/-- On a closed surface the class that a class of the surface less one point gives, when the
puncture is filled in, is the official one. -/
theorem fill_eq [CompactSpace S] [T2Space S] {p : S} (a : EssentialCurveClass ({p}ᶜ : Set S)) :
    a.fill = CurveGraph.forget p ⟨a, exists_isEssentialCurve_image a⟩ :=
  EssentialCurveClass.eq_of_mem
    (EssentialCurveClass.mem_fill (exists_isEssentialCurve_image a).choose_spec.1) ⟨_, rfl⟩

end Published2.Links.CurveGraphMaps
