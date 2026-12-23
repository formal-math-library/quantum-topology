import Canon.Lemmas.InfinityCat.LocalObjects.Restriction
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# The comparison with a colimit cocone in a larger universe

An edge of the slice from a colimit cocone to a second cocone on the same diagram lifts to the
slice under the lifted diagram.  So a map out of a larger copy of the quasicategory that keeps the
colimit cocone inverts the projection of the edge exactly when it carries the second cocone to a
colimit cocone.

## Main results

* `InfinityCat.exists_ulift_sliceEdge`: the lifted edge.
* `InfinityCat.isColimitCocone_ulift_comp_iff_isInvertibleEdge`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}} {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}

/-- An edge between cocones in a slice lifts to the slice under the lifted diagram, and so does
its projection. -/
theorem exists_ulift_sliceEdge {ha : ι₁ ≫ h = SSet.const a} {hc : ι₀ ≫ c = ι₀ ≫ h}
    {hb : ι₁ ≫ c = SSet.const b}
    (e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb))
    (ha' : ι₁ ≫ uliftCylinder.{v} h = SSet.const (ULift.up a))
    (hc' : ι₀ ≫ uliftCylinder.{v} c = ι₀ ≫ uliftCylinder.{v} h)
    (hb' : ι₁ ≫ uliftCylinder.{v} c = SSet.const (ULift.up b)) :
    ∃ e' : Edge (altSlice.coconeVertex (uliftCylinder.{v} h) (ULift.up a) ha')
        (altSlice.coconeVertexOf (uliftCylinder.{v} c) (ULift.up b) hc' hb'),
      (e'.map (altSlice.forget _)).edge = ULift.up (e.map (altSlice.forget _)).edge := by
  have key : ∀ (p : uliftFunctor.{v}.obj K ⟶ uliftFunctor.{v}.obj C),
      p = uliftFunctor.{v}.map (ι₀ ≫ h) → ∀ z z' : (altSlice p) _⦋0⦌,
      z.1.1 = (fst _ Δ[0] ▷ Δ[1]) ≫ uliftCylinder.{v} h → z.1.2 = SSet.const (ULift.up a) →
      z'.1.1 = (fst _ Δ[0] ▷ Δ[1]) ≫ uliftCylinder.{v} c → z'.1.2 = SSet.const (ULift.up b) →
      ∃ e' : Edge z z', (e'.map (altSlice.forget p)).edge =
        ULift.up (e.map (altSlice.forget _)).edge := by
    rintro p rfl z z' hz₁ hz₂ hz'₁ hz'₂
    obtain rfl : z = (altSlice.uliftIso.{v} _).hom.app _ ⟨altSlice.coconeVertex h a ha⟩ :=
      Subtype.ext (Prod.ext (hz₁.trans rfl) (hz₂.trans rfl))
    obtain rfl : z' = (altSlice.uliftIso.{v} _).hom.app _ ⟨altSlice.coconeVertexOf c b hc hb⟩ :=
      Subtype.ext (Prod.ext (hz'₁.trans rfl) (hz'₂.trans rfl))
    exact ⟨(SSet.Ulift.edgeUp.{v} e).map (altSlice.uliftIso.{v} _).hom, rfl⟩
  exact key _ (ι₀_uliftCylinder h) _ _ rfl rfl rfl rfl

/-- A map out of a larger copy that keeps a colimit cocone carries a second cocone to a colimit
cocone exactly when it inverts the projection of an edge between them. -/
theorem isColimitCocone_ulift_comp_iff_isInvertibleEdge [Quasicategory C]
    {ha : ι₁ ≫ h = SSet.const a} {hc : ι₀ ≫ c = ι₀ ≫ h} {hb : ι₁ ≫ c = SSet.const b}
    (e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb))
    {X : SSet.{max u v}} [Quasicategory X] (F : uliftFunctor.{v}.obj C ⟶ X)
    (hF : IsColimitCocone (uliftCylinder.{v} h ≫ F) (F.app _ (ULift.up a))) :
    IsColimitCocone (uliftCylinder.{v} c ≫ F) (F.app _ (ULift.up b)) ↔
      X.IsInvertibleEdge (F.app _ (ULift.up (e.map (altSlice.forget _)).edge)) := by
  have ha' : ι₁ ≫ uliftCylinder.{v} h = SSet.const (ULift.up a) := by
    rw [ι₁_uliftCylinder, ha]
    rfl
  have hb' : ι₁ ≫ uliftCylinder.{v} c = SSet.const (ULift.up b) := by
    rw [ι₁_uliftCylinder, hb]
    rfl
  have hc' : ι₀ ≫ uliftCylinder.{v} c = ι₀ ≫ uliftCylinder.{v} h := by
    rw [ι₀_uliftCylinder, hc, ι₀_uliftCylinder]
  obtain ⟨e', he'⟩ := exists_ulift_sliceEdge e ha' hc' hb'
  rw [isColimitCocone_comp_iff_isInvertibleEdge ha' hc' hb' e' F hF, ← he']
  exact ⟨fun hi => let ⟨I⟩ := hi.nonempty_invStruct; ⟨I.ofEq rfl⟩, fun hi =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (CobordismGeneral.Localisation.isInvertibleEdge_mk' hi)⟩

end InfinityCat
