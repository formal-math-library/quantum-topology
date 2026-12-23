import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.LinearSection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Summand
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.Cofree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EndUnit

/-!
# The central endomorphisms of a multifusion 2-category

They form a symmetric multifusion category.
-/

universe w u

open CategoryTheory Bicategory TensorCat HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {C : LinearGrayCat.{w, u} k (Fin 1)}

/-- The evaluation of central endomorphisms of a linear Gray monoid is faithful. -/
instance : (LinearGrayCat.CentralEnd.eval (D := C) 0).Faithful where
  map_injective h := CentralEnd.hom_ext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    exact h

/-- **The central endomorphisms of a multifusion 2-category form a multifusion category.** -/
theorem isMultifusion_centralEnd [IsAlgClosed k] [CharZero k] (hC : C.IsMultifusion) :
    IsMultifusion k C.CentralEnd := by
  have hB (i j : Fin 1) : IsFiniteSemisimpleTwoCategory (C.hom i j).Obj k := by
    obtain rfl := Subsingleton.elim 0 i
    obtain rfl := Subsingleton.elim 0 j
    exact hC.isFiniteSemisimpleTwoCategory
  have := isMultifusion_endUnit hC
  have : HasFiniteBiproducts C.CentralEnd := by
    refine CentralEnd.hasFiniteBiproducts fun i => ?_
    obtain rfl := Subsingleton.elim 0 i
    exact IsLocallyFinite.hasFiniteBiproducts k _
  have : IsIdempotentComplete C.CentralEnd := by
    refine CentralEnd.isIdempotentComplete fun i => ?_
    obtain rfl := Subsingleton.elim 0 i
    let _ := IsLocallyFinite.toAbelian k (C.EndUnit 0)
    exact Idempotents.isIdempotentComplete_of_abelian _
  obtain ⟨_⟩ := CentralEnd.nonempty_rigidCategory (D := C) fun i z => ((hB i i).hasAdjoints z).1
  obtain ⟨A, c, h, hu⟩ := exists_cofree (𝟙 (C.unit 0)) hB hC.hasDuals
  obtain ⟨s, hs, hs'⟩ := exists_linear_section (hu 0) (hB 0 0)
  have h' : Etale.IsCofree (LinearGrayCat.CentralEnd.eval (D := C) 0) c := fun z =>
    (Function.bijective_iff_existsUnique _).2 (h z)
  refine h'.isMultifusion (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _) hs ?_
  refine (congrArg (fun t => (λ_ (A.app 0)).inv ≫ s ▷ A.app 0 ≫ t) (Category.id_comp _)).trans
    (hs' ((h'.lift (Etale.prod c c)).app 0) fun x => ?_)
  refine (map_value (h'.lift (Etale.prod c c)) c x).trans
    ((congrArg (fun t => value _ t x) ?_).trans (value_comp A A c c x))
  exact (h'.map_lift _).trans ((Etale.prod_eq _ _).trans (Category.id_comp _))

end FurtherProofs.MultifusionClassification
