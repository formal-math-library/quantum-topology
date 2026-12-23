import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.CentralEnd

/-!
# Functors equivalent to that from the central endomorphisms to the Müger centre

Let the central endomorphisms of a multifusion 2-category be identified with `E`, the Müger centre
of the endomorphisms of its unit with `F`, and the functor between them with `π : E ⥤ F`.  Then `π`
is faithful and dominant.

## Main results

* `faithful_of_square`: `π` is faithful.
* `isDominant_of_square`: `π` is dominant.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {C : LinearGrayCat.{w, u} k (Fin 1)} {E : Type u₁}
  [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  (J : C.CentralFunctor E) [J.lift.IsEquivalence] {F : Type u₂} [Category.{v₂} F] {π : E ⥤ F}
  {centre : F ⥤ C.EndUnit 0} (square : J.fn 0 ≅ π ⋙ centre)

include square

/-- A functor that is identified with that to the Müger centre is faithful. -/
theorem faithful_of_square : π.Faithful := by
  have : (J.fn 0).Faithful := inferInstanceAs (J.lift ⋙ LinearGrayCat.CentralEnd.eval 0).Faithful
  have : (π ⋙ centre).Faithful := Functor.Faithful.of_iso square
  exact Functor.Faithful.of_comp π centre

/-- A functor that is identified with that to the Müger centre is dominant. -/
theorem isDominant_of_square [Preadditive F] [IsAlgClosed k] (hC : C.IsMultifusion) [centre.Full]
    [centre.Faithful] (h : centre.essImage = mugerCenter (C.EndUnit 0)) : IsDominant π := by
  intro f _
  have hf : mugerCenter (C.EndUnit 0) (centre.obj f) := h ▸ centre.obj_mem_essImage f
  obtain ⟨z, s, r, hsr⟩ := exists_retract_of_mugerCenter (fun i j => by
    obtain rfl := Subsingleton.elim 0 i
    obtain rfl := Subsingleton.elim 0 j
    exact hC.isFiniteSemisimpleTwoCategory) hC.hasDuals hf
  let i : z.app 0 ≅ centre.obj (π.obj (J.lift.objPreimage z)) :=
    ((LinearGrayCat.CentralEnd.eval 0).mapIso (J.lift.objObjPreimageIso z)).symm ≪≫ square.app _
  let m := centre.preimage (s ≫ i.hom)
  have : IsSplitMono m := IsSplitMono.mk' ⟨centre.preimage (i.inv ≫ r),
    centre.map_injective (by simpa [m] using hsr)⟩
  exact ⟨_, m, inferInstance⟩

end FurtherProofs.MultifusionClassification
