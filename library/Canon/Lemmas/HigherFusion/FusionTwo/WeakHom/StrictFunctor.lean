import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.EndFamily
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.GrayCells

/-!
# Strict functors of linear Gray categories

The monoidal 2-functor of a strict functor preserves the structure up to equalities
(`HigherFusion.LinearGrayCat.Functor.isStrict_monoidalHomomorphism`).
-/

universe w u

open CategoryTheory Bicategory TensorComparison HigherFusion
open FurtherNotions.CentralEnd AdditionalLemmas.EndUnit FurtherProofs.MultifusionClassification

namespace HigherFusion.LinearGrayCat.Functor

variable {k : Type w} [Field k] {ι ι' : Type} {C : LinearGrayCat.{w, u} k ι}
  {D : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} (Φ : Functor C D f) (i : ι)

/-- A strict functor preserves equalities of objects. -/
theorem exists_mapEqToHomIso {a b : C.hom i i} (h : a = b) :
    ∃ e, (mapEqToHomIso (Φ.strictTensorHom i).toPseudofunctor h).hom = eqToHom e := by
  subst h
  exact (Φ.fn i i).exists_mapId_eq a

/-- A strict functor preserves the structure up to equalities. -/
theorem isStrict_monoidalHomomorphism : (Φ.strictTensorHom i).monoidalHomomorphism.IsStrict where
  exists_mapId a := (Φ.fn i i).exists_mapId_eq a
  exists_mapComp p q := (Φ.fn i i).exists_mapComp_eq p q
  exists_χNat _ _ := exists_equalityCell _ _ _
  exists_ω a b c := by
    have h : ∃ e, ((Φ.strictTensorHom i).ω a b c).inv = eqToHom e :=
      exists_comparison_inv
        (exists_iso_comp (exists_iso_tensor D (f i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
          (exists_iso_comp ⟨rfl, rfl⟩ (exists_comp_eqToHom ⟨rfl, (Φ.strictTensorHom i).map₂_id _⟩
              (Φ.exists_mapEqToHomIso i _))))
        (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_comp
          (exists_iso_tensor D (f i) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)) (by rfl)
    exact exists_inv_eqToHom (i := ((Φ.strictTensorHom i).ω a b c).symm) h

/-- The comparisons of tensor products are identities. -/
theorem arr_χApp (a b : C.hom i i) :
    arr ((Φ.strictTensorHom i).χApp a b) = idArr (D.tensor (Φ.obj i i a) (Φ.obj i i b)) :=
  arr_eqToHom (Φ.obj_tensor a b).symm

end HigherFusion.LinearGrayCat.Functor
