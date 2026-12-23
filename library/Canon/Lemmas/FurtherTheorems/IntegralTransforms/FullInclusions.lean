import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Full inclusions

A full inclusion of simplicial sets is the inclusion of the full part on its image.  It is fully
faithful and reflects coCartesian edges.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_iso_fullSubcomplex`
* `FurtherTheorems.IntegralTransforms.isFullyFaithful_of_isFullInclusion`
* `FurtherTheorems.IntegralTransforms.isCoCartesianEdge_of_isFullInclusion`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {S X B : SSet.{u}} {i : S ⟶ X} {P : Set (X _⦋0⦌)}

/-- A full inclusion is the inclusion of the full part on its image. -/
theorem exists_iso_fullSubcomplex (hi : IsFullInclusion i) (hP : ∀ x, x ∈ P ↔ ∃ s, i.app _ s = x) :
    ∃ θ : S ≅ (InfinityCat.fullSubcomplex X P : SSet.{u}),
      θ.hom ≫ (InfinityCat.fullSubcomplex X P).ι = i := by
  have := hi.mono
  obtain ⟨g, hg⟩ := hi.exists_lift (InfinityCat.fullSubcomplex X P).ι fun t =>
    (hP _).1 ((vertex_mem_fullSubcomplex_iff _).1 t.2)
  have hle : Subcomplex.range i ≤ InfinityCat.fullSubcomplex X P :=
    range_le_fullSubcomplex i fun s => (hP _).2 ⟨s, rfl⟩
  refine ⟨⟨Subcomplex.lift i hle, g, (cancel_mono i).1 ?_,
    (cancel_mono (InfinityCat.fullSubcomplex X P).ι).1 ?_⟩, Subcomplex.lift_ι i hle⟩
  · rw [Category.assoc, hg, Subcomplex.lift_ι, Category.id_comp]
  · rw [Category.assoc, Subcomplex.lift_ι, hg, Category.id_comp]

/-- A full inclusion reflects coCartesian edges. -/
theorem isCoCartesianEdge_of_isFullInclusion (hi : IsFullInclusion i) {p : X ⟶ B} {e : S _⦋1⦌}
    (he : IsCoCartesianEdge p (i.app _ e)) : IsCoCartesianEdge (i ≫ p) e := by
  obtain ⟨θ, hθ⟩ := exists_iso_fullSubcomplex hi (P := Set.range (i.app _)) fun _ => Iff.rfl
  refine IsCoCartesianEdge.of_isPullback (t := θ.hom) (g := 𝟙 B)
    (p := (InfinityCat.fullSubcomplex X _).ι ≫ p)
    (IsPullback.of_horiz_isIso ⟨by rw [reassoc_of% hθ, Category.comp_id]⟩)
    (isCoCartesianEdge_fullSubcomplex_ι_comp p _ _ ?_)
  rwa [← NatTrans.comp_app_apply, hθ]

/-- A full inclusion with image closed under pushforward preserves coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isFullInclusion [Quasicategory B] (hi : IsFullInclusion i)
    {p : X ⟶ B} (hp : IsCoCartesianFibration p)
    (hP : IsPushforwardClosed p (Set.range (i.app (op ⦋0⦌)))) {e : S _⦋1⦌}
    (he : IsCoCartesianEdge (i ≫ p) e) : IsCoCartesianEdge p (i.app _ e) := by
  obtain ⟨θ, hθ⟩ := exists_iso_fullSubcomplex hi (P := Set.range (i.app _)) fun _ => Iff.rfl
  have h := isCoCartesianEdge_of_fullSubfamily hp hP (e := θ.hom.app _ e) ?_
  · exact (congrArg (fun φ => φ.app _ e) hθ) ▸ h
  · refine IsCoCartesianEdge.of_isPullback (t := θ.inv) (g := 𝟙 B) (p := i ≫ p)
      (IsPullback.of_horiz_isIso ⟨?_⟩) ?_
    · rw [Category.comp_id, Iso.inv_comp_eq, reassoc_of% hθ]
    · rwa [Iso.hom_inv_id_app_apply]

/-- A full inclusion that is surjective on vertices is an isomorphism. -/
theorem isIso_of_isFullInclusion (hi : IsFullInclusion i) (h : ∀ x : X _⦋0⦌, ∃ s, i.app _ s = x) :
    IsIso i := by
  have := hi.mono
  obtain ⟨g, hg⟩ := hi.exists_lift (𝟙 X) h
  exact ⟨g, (cancel_mono i).1 (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp]), hg⟩

/-- A full inclusion over a base gives full inclusions of the fibres. -/
theorem isFullInclusion_fibreMap (hi : IsFullInclusion i) {p : X ⟶ B} {p' : S ⟶ B} (h : i ≫ p = p')
    (b : B _⦋0⦌) : IsFullInclusion (fibreMap i h b) := by
  have hι : fibreMap i h b ≫ (fibre p b).ι = (fibre p' b).ι ≫ i := Subcomplex.lift_ι _ _
  have := hi.mono
  refine ⟨?_, fun {T} f hf => ?_⟩
  · have : Mono (fibreMap i h b ≫ (fibre p b).ι) := by
      rw [hι]
      exact mono_comp _ _
    exact mono_of_mono _ (fibre p b).ι
  · obtain ⟨g, hg⟩ := hi.exists_lift (f ≫ (fibre p b).ι) fun t => by
      obtain ⟨s, hs⟩ := hf t
      exact ⟨s.1, congrArg Subtype.val hs⟩
    refine ⟨Subcomplex.lift g (range_le_fibre _ _ _ ?_), (cancel_mono (fibre p b).ι).1 ?_⟩
    · rw [← h, reassoc_of% hg, fibre_ι_comp, comp_const]
    · rw [Category.assoc, hι, Subcomplex.lift_ι_assoc, hg]

variable [Quasicategory X]

/-- A full inclusion is fully faithful. -/
theorem isFullyFaithful_of_isFullInclusion (hi : IsFullInclusion i) :
    InfinityCat.IsFullyFaithful i := by
  obtain ⟨θ, hθ⟩ := exists_iso_fullSubcomplex hi (P := Set.range (i.app _)) fun _ => Iff.rfl
  exact isFullyFaithful_of_lifting θ.hom hθ fun _ _ => inferInstance

/-- The source of a full inclusion in a quasicategory is a quasicategory. -/
theorem quasicategory_of_isFullInclusion (hi : IsFullInclusion i) : Quasicategory S := by
  obtain ⟨θ, -⟩ := exists_iso_fullSubcomplex hi (P := Set.range (i.app _)) fun _ => Iff.rfl
  have := quasicategory_fullSubcomplex (Set.range (i.app (op ⦋0⦌)))
  exact quasicategory_of_iso θ.symm

/-- Objects with equivalent images under a full inclusion are equivalent. -/
theorem nonempty_iso_of_isFullInclusion (hi : IsFullInclusion i) {x y : S _⦋0⦌}
    (j : hoObj (i.app _ x) ≅ hoObj (i.app _ y)) : Nonempty (hoObj x ≅ hoObj y) := by
  have := quasicategory_of_isFullInclusion hi
  have hf := isFullyFaithful_of_isFullInclusion hi
  let Φ := (hoFunctor.map i).toFunctor
  have : Φ.Faithful := faithful_mapHomotopyCategory_of_isFullyFaithful hf.toQuasicategory
  have : Φ.Full := full_mapHomotopyCategory_of_isFullyFaithful hf.toQuasicategory
  exact ⟨Φ.preimageIso j⟩

end FurtherTheorems.IntegralTransforms
