/-
A row presentation of a symmetric monoidal higher category presents every equivalent one.
-/
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Row presentations do not see weak homotopy equivalences

If a natural map from `S` to `S'` is a levelwise monomorphism and weak homotopy equivalence, the
rows that present `S` are the rows that present `S'`.  Hence compatibility with colimits, asked
of some presentation, is a property of `S` up to such equivalences.

## Main results

* `HigherCat.isWeakEquivalence_inr_of_isPushout`: a pushout of a monomorphism that is a weak
  homotopy equivalence is a weak homotopy equivalence.
* `HigherCat.isRowPresentation_iff_of_mono_isWeakEquivalence`.
* `HigherCat.isCompatibleWithColimitsGamma_iff_of_mono_isWeakEquivalence`.
-/

universe u

open CategoryTheory Limits Opposite InfinityCat

namespace HigherCat

/-- The pushout of a monomorphism that is a weak homotopy equivalence is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_inr_of_isPushout {X Y B C : SSet.{u}} {f : X ⟶ Y} [Mono f] {g : X ⟶ B}
    {a : Y ⟶ C} {b : B ⟶ C} (sq : IsPushout f g a b) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence b :=
  isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ =>
    have := hf.hasLiftingProperty_pre i W
    sq.flip.hasLiftingProperty _

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {S S' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- Rows that present `S'` present any `S` with a levelwise weak homotopy equivalence to `S'`. -/
theorem IsRowPresentation.of_isWeakEquivalence (e : S ⟶ S')
    (he : ∀ k K, IsWeakEquivalence ((e.app k).app K)) (h : IsRowPresentation π S') :
    IsRowPresentation π S := by
  obtain ⟨hπ, Y, B, i, j, hY, hw⟩ := h
  exact ⟨hπ, Y, B, e ≫ i, j, hY, fun k K => ⟨(he k K).comp (hw k K).1, (hw k K).2⟩⟩

/-- Rows present `S` exactly when they present an `S'` into which `S` maps by a levelwise
monomorphism that is a weak homotopy equivalence. -/
theorem isRowPresentation_iff_of_mono_isWeakEquivalence (e : S ⟶ S')
    (hm : ∀ k K, Mono ((e.app k).app K)) (he : ∀ k K, IsWeakEquivalence ((e.app k).app K)) :
    IsRowPresentation π S ↔ IsRowPresentation π S' := by
  refine ⟨fun h => ?_, IsRowPresentation.of_isWeakEquivalence e he⟩
  obtain ⟨hπ, Y, B, i, j, hY, hw⟩ := h
  have sq := IsPushout.of_hasPushout e i
  refine ⟨hπ, Y, pushout e i, pushout.inl e i, j ≫ pushout.inr e i, hY, fun k K => ?_⟩
  have sqk := sq.map ((evaluation _ _).obj k ⋙ (evaluation _ _).obj K)
  have hr : IsWeakEquivalence (((pushout.inr e i).app k).app K) :=
    @isWeakEquivalence_inr_of_isPushout _ _ _ _ _ (hm k K) _ _ _ sqk (he k K)
  refine ⟨(he k K).of_comp_left ?_, (hw k K).2.comp hr⟩
  exact sqk.w ▸ (hw k K).1.comp hr

/-- Compatibility with colimits of a shape is a property of `S` up to equivalence: `S` has it
exactly when an `S'` has it into which `S` maps by a levelwise monomorphism that is a weak
homotopy equivalence. -/
theorem isCompatibleWithColimitsGamma_iff_of_mono_isWeakEquivalence (K : SSet.{u}) (e : S ⟶ S')
    (hm : ∀ k L, Mono ((e.app k).app L)) (he : ∀ k L, IsWeakEquivalence ((e.app k).app L)) :
    IsCompatibleWithColimitsGamma K S ↔ IsCompatibleWithColimitsGamma K S' := by
  constructor <;> rintro ⟨𝒲, ρ, hρ, hK⟩
  · exact ⟨𝒲, ρ, (isRowPresentation_iff_of_mono_isWeakEquivalence e hm he).1 hρ, hK⟩
  · exact ⟨𝒲, ρ, (isRowPresentation_iff_of_mono_isWeakEquivalence e hm he).2 hρ, hK⟩

end HigherCat
