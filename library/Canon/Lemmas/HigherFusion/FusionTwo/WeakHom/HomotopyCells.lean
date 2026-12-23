import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.HomotopySquares
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictEnd

/-!
# The comparisons of a strict functor

A strict functor preserves tensor products and units with all their structure, so its comparisons,
as a monoidal 2-functor, are equalities.
-/

universe w u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification
open AdditionalLemmas.EndUnit FurtherNotions.CentralEnd
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C ⟶ D)

/-- The comparison of tensor products is an identity. -/
theorem arr_strictHom_χ (a b : C.hom 0 0) :
    arr ((strictHom Φ).χ.hom.app (a, b)) = idArr (D.tensor (Functor.obj Φ 0 0 a)
      (Functor.obj Φ 0 0 b)) :=
  arr_eqToHom (congrArg (fun G => G.obj (a, b)) (Functor.strictTensorHom 0 Φ).map_tensor)

/-- The comparison of units is an identity. -/
theorem arr_strictHom_ι : arr (strictHom Φ).ι.hom = idArr (D.unit 0) :=
  arr_eqToHom (Functor.strictTensorHom 0 Φ).map_unit

/-- The squares of the comparison of tensor products are equalities. -/
theorem exists_strictHom_χNat {a a' b b' : C.hom 0 0} (f : a ⟶ a') (g : b ⟶ b') :
    ∃ e, (tensorComparisonNat (strictHom Φ).χ.hom f g).hom = eqToHom e :=
  exists_equalityCell _ _ _

/-- The image of an equality of objects is marked by an equality. -/
theorem exists_iso_fn_map {a b : C.hom 0 0} {f : a ⟶ b} {mf : (equalityCompanionSystem _).Marked f}
    (hf : ∃ e, mf.iso.hom = eqToHom e) :
    ∃ e, (markedImage (Functor.strictTensorHom 0 Φ).toPseudofunctor f (m := mf)).iso.hom =
      eqToHom e := by
  refine exists_comp_eqToHom (exists_map₂_eqToHom _ hf) ?_
  obtain ⟨⟨rfl⟩, i⟩ := mf
  exact (Functor.fn Φ 0 0).exists_mapId_eq a

/-- The comparisons of associators are equalities. -/
theorem exists_strictHom_ωSquare (a b c : C.hom 0 0) :
    ∃ e, ((strictHom Φ).toMonoidalHomomorphismData.ωSquare a b c).hom = eqToHom e := by
  refine exists_comp_eqToHom ?_ (SameCell.associator_inv _ _ _)
  exact exists_comparison_inv
    (exists_iso_comp (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_fn_map Φ ⟨rfl, rfl⟩)))
    (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_comp (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      ⟨rfl, rfl⟩)) (by rfl)

/-- The comparisons of left unitors are equalities. -/
theorem exists_strictHom_γSquare (a : C.hom 0 0) :
    ∃ e, ((strictHom Φ).toMonoidalHomomorphismData.γSquare a).hom = eqToHom e := by
  refine exists_comp_eqToHom (exists_unitors D 0 _).1 (exists_comp_eqToHom ?_
    (SameCell.associator_inv _ _ _))
  exact exists_inv_eqToHom (i := ((Functor.strictTensorHom 0 Φ).γ a).symm) (exists_comparison_inv
    ⟨rfl, rfl⟩ (exists_iso_comp (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_fn_map Φ ⟨rfl, rfl⟩))) (by rfl))

/-- The comparisons of right unitors are equalities. -/
theorem exists_strictHom_δSquare (a : C.hom 0 0) :
    ∃ e, ((strictHom Φ).toMonoidalHomomorphismData.δEndSquare a).hom = eqToHom e := by
  refine exists_comp_eqToHom (exists_unitors D 0 _).1 (exists_comp_eqToHom ?_
    (SameCell.associator_inv _ _ _))
  exact exists_comparison_inv (exists_iso_comp (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_fn_map Φ ⟨rfl, rfl⟩))) ⟨rfl, rfl⟩ (by rfl)

end HigherFusion.LinearGrayCat
