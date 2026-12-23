/-
Equality of pseudofunctors into full sub-bicategories.
-/
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift

/-!
# Equality of pseudofunctors into full sub-bicategories

* `FurtherTheorems.DomainWalls.comp_assoc`, `FurtherTheorems.DomainWalls.comp_id`: pseudofunctors compose
  associatively and unitally on the nose.
* `FurtherTheorems.DomainWalls.eq_of_comp_forget`: pseudofunctors into a full sub-bicategory whose
  objects are determined by the underlying objects are equal when they are equal after forgetting
  the extra data.
* `FurtherTheorems.DomainWalls.comp_eq_comp_of_isRestriction`: two restrictions of one pseudofunctor
  form a commuting square with pseudofunctors that change only the extra data.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory CategoryTheory.Bicategory DefectTQFT

namespace FurtherTheorems.DomainWalls

section Associativity

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- Composition of pseudofunctors is associative on the nose. -/
theorem comp_assoc (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine Walls.pseudofunctor_mk_eq _ _ _ _ _ (fun x => ?_) (fun f g => ?_)
    _ _ _ _ _ _ _ _ _ _
  · change H.map₂ (G.map₂ (F.mapId x).hom ≫ (G.mapId _).hom) ≫ (H.mapId _).hom =
      H.map₂ (G.map₂ (F.mapId x).hom) ≫ H.map₂ (G.mapId _).hom ≫ (H.mapId _).hom
    rw [H.map₂_comp, Category.assoc]
  · change H.map₂ (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp _ _).hom) ≫ (H.mapComp _ _).hom =
      H.map₂ (G.map₂ (F.mapComp f g).hom) ≫ H.map₂ (G.mapComp _ _).hom ≫ (H.mapComp _ _).hom
    rw [H.map₂_comp, Category.assoc]

/-- The identity pseudofunctor is a right unit for composition on the nose. -/
theorem comp_id (F : A ⥤ᵖ B) : F.comp (Pseudofunctor.id B) = F :=
  Walls.pseudofunctor_mk_eq _ _ _ _ _ (fun _ => Category.comp_id _) (fun _ _ => Category.comp_id _)
    _ _ _ _ _ _ _ _ _ _

end Associativity

section Induced

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {S : Type u₃} {T : Type u₄} {S' : Type u₅} {T' : Type u₆}
  {f : S → B} {g : T → C} {f' : S' → B} {g' : T' → C}

/-- Pseudofunctors into a full sub-bicategory on a family of distinct objects are equal when their
composites with the inclusion are. -/
theorem eq_of_comp_forget (hg : Function.Injective g) {P Q : B ⥤ᵖ InducedBicategory C g}
    (h : P.comp InducedBicategory.forget.toPseudofunctor =
      Q.comp InducedBicategory.forget.toPseudofunctor) : P = Q := by
  obtain ⟨⟨⟨⟨Po, Pm⟩, P₂⟩, _, _⟩, Pi, Pc, _, _, _, _, _⟩ := P
  obtain ⟨⟨⟨⟨Qo, Qm⟩, Q₂⟩, _, _⟩, Qi, Qc, _, _, _, _, _⟩ := Q
  obtain rfl : Po = Qo :=
    funext fun x => hg (congrFun (congrArg (fun F : B ⥤ᵖ C => F.obj) h) x)
  have hm := congr_arg_heq (fun F : B ⥤ᵖ C => @F.map) h
  obtain rfl : @Pm = @Qm := by
    funext x y p
    exact InducedBicategory.hom_ext
      (congrFun (congrFun (congrFun (eq_of_heq hm) x) y) p)
  have h₂ := congr_arg_heq (fun F : B ⥤ᵖ C => @F.map₂) h
  obtain rfl : @P₂ = @Q₂ := by
    funext x y p q a
    exact InducedBicategory.hom₂_ext
      (congrFun (congrFun (congrFun (congrFun (congrFun (eq_of_heq h₂) x) y) p) q) a)
  have hi := congr_arg_heq (fun F : B ⥤ᵖ C => F.mapId) h
  obtain rfl : Pi = Qi := by
    funext x
    have := congrArg Iso.hom (congrFun (eq_of_heq hi) x)
    refine Iso.ext (InducedBicategory.hom₂_ext ?_)
    change (Pi x).hom.hom ≫ 𝟙 _ = (Qi x).hom.hom ≫ 𝟙 _ at this
    simpa using this
  have hc := congr_arg_heq (fun F : B ⥤ᵖ C => @F.mapComp) h
  obtain rfl : @Pc = @Qc := by
    funext x y z p q
    have := congrArg Iso.hom
      (congrFun (congrFun (congrFun (congrFun (congrFun (eq_of_heq hc) x) y) z) p) q)
    refine Iso.ext (InducedBicategory.hom₂_ext ?_)
    change (Pc p q).hom.hom ≫ 𝟙 _ = (Qc p q).hom.hom ≫ 𝟙 _ at this
    simpa using this
  rfl

/-- Two restrictions `L`, `L'` of one pseudofunctor to full sub-bicategories form a commuting
square with pseudofunctors `F`, `G` that restrict the identities. -/
theorem comp_eq_comp_of_isRestriction (hg : Function.Injective g) {P : B ⥤ᵖ C}
    {L : InducedBicategory B f ⥤ᵖ InducedBicategory C g}
    {L' : InducedBicategory B f' ⥤ᵖ InducedBicategory C g'}
    (hL : IsRestriction L P) (hL' : IsRestriction L' P)
    {F : InducedBicategory B f' ⥤ᵖ InducedBicategory B f}
    {G : InducedBicategory C g' ⥤ᵖ InducedBicategory C g}
    (hF : IsRestriction F (Pseudofunctor.id B)) (hG : IsRestriction G (Pseudofunctor.id C)) :
    F.comp L = L'.comp G := by
  refine eq_of_comp_forget hg ?_
  rw [comp_assoc, comp_assoc, hG, hL, comp_id, hL', ← comp_assoc, hF, comp_id]

end Induced

end FurtherTheorems.DomainWalls
