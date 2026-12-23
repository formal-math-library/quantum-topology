import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremB

/-!
# Strings in a fibre of a Grothendieck construction

* `FurtherNotions.MugerFibre.exists_comp_ι_eq`: a functor to a Grothendieck construction over a constant
  functor is a functor to the fibre.
-/

universe v u

open CategoryTheory FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

variable {C : Type*} [Category* C] (F : C ⥤ Cat.{v, u}) (c : C) {J : Type*} [Category* J]

variable (J) in
/-- The projection of a Grothendieck construction over a constant functor to the fibre. -/
def toFibre : Grothendieck ((Functor.const J).obj c ⋙ F) ⥤ F.obj c where
  obj X := X.fiber
  map {X Y} f := eqToHom (by
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_id c)) X.fiber).symm) ≫ f.fiber
  map_id X := (congrArg (eqToHom _ ≫ ·) (Grothendieck.id_fiber X)).trans (eqToHom_trans _ _)
  map_comp {X Y Z} f g := by
    have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_id c)) f.fiber
    refine (congrArg (eqToHom _ ≫ ·) (Grothendieck.comp_fiber f g)).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ eqToHom _ ≫ t ≫ g.fiber) h).trans ?_
    simp

/-- The projection to the fibre is inverse to its inclusion. -/
theorem toFibre_comp_ι :
    toFibre F c J ⋙ Grothendieck.ι F c = Grothendieck.pre F ((Functor.const J).obj c) := by
  refine Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (Grothendieck.ext _ _ rfl ?_)
  exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans_assoc _ _ f.fiber)).trans
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))

variable {F c}

/-- A functor to a Grothendieck construction over a constant functor is one to the fibre. -/
theorem exists_comp_ι_eq {x : J ⥤ Grothendieck F}
    (h : x ⋙ Grothendieck.forget F = (Functor.const J).obj c) :
    ∃ z : J ⥤ F.obj c, z ⋙ Grothendieck.ι F c = x := by
  obtain ⟨t, rfl, -⟩ := exists_comp_pre_eq F h
  exact ⟨t ⋙ toFibre F c J, congrArg (t ⋙ ·) (toFibre_comp_ι F c)⟩

/-- The inclusion of a fibre is injective on functors. -/
theorem comp_ι_injective {z z' : J ⥤ F.obj c}
    (h : z ⋙ Grothendieck.ι F c = z' ⋙ Grothendieck.ι F c) : z = z' := by
  have ho (j : J) : z.obj j = z'.obj j :=
    eq_of_heq (Grothendieck.mk.inj (Functor.congr_obj h j)).2
  have hm {a b a' b' : F.obj c} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b')
      (h : HEq ((Grothendieck.ι F c).map f) ((Grothendieck.ι F c).map f')) : HEq f f' := by
    subst ha hb
    exact heq_of_eq ((Grothendieck.ι F c).map_injective (eq_of_heq h))
  exact Functor.hext ho fun i j f => hm (ho i) (ho j) (Functor.hcongr_hom h f)

/-- The inclusions of the fibres are natural. -/
theorem ι_comp_map {G : C ⥤ Cat.{v, u}} (α : F ⟶ G) (c : C) :
    Grothendieck.ι F c ⋙ Grothendieck.map α = (α.app c).toFunctor ⋙ Grothendieck.ι G c :=
  Functor.ext_of_iso (Grothendieck.ιCompMap α c) (fun _ => rfl) fun _ => rfl

/-- Maps of nerves of Grothendieck constructions: identities. -/
theorem nerveMap_map_id {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{v, u}} {α : F ⟶ F}
    (h : α = 𝟙 F) : nerveMap (Grothendieck.map α) = 𝟙 _ := by
  subst h
  exact congrArg nerveMap Grothendieck.map_id_eq

/-- Maps of nerves of Grothendieck constructions: composites. -/
theorem nerveMap_map_comp {C : Type u} [Category.{v} C] {F G H : C ⥤ Cat.{v, u}} {α : F ⟶ G}
    {β : G ⟶ H} {γ : F ⟶ H} (h : γ = α ≫ β) : nerveMap (Grothendieck.map γ) =
      nerveMap (Grothendieck.map α) ≫ nerveMap (Grothendieck.map β) := by
  subst h
  exact congrArg nerveMap (Grothendieck.map_comp_eq α β)

end FurtherNotions.MugerFibre
