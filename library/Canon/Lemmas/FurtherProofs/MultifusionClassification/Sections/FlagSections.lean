import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cylinder
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.KanFlags
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Small

/-!
# Sections over the simplices of the space of flags

A simplex of the space of flags of a category `V` is a diagram on flags, which contract. So it has
an object of sections, which is a functor of the simplex.

## Main definitions

* `flagSections S`: the functor from the simplices of the space of flags of `V` to `V`.
-/

universe u v w p

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {V : Type w} [Category.{v} V] {θ : IdInvolution V}

/-- Restriction of sections depends on the functors only up to equality. -/
theorem SmallSections.map_eq (S : SmallSections.{u, v, w, p} θ) {P Q : Type p} [SmallCategory P]
    [SmallCategory Q] [Small.{u} P] [LocallySmall.{u} P] [Small.{u} Q] [LocallySmall.{u} Q]
    (hP : Contracts P) (hQ : Contracts Q) {F : P ⥤ V} {G G' : Q ⥤ V} {r r' : Q ⥤ P}
    (η : r ⋙ F ⟶ G) (η' : r' ⋙ F ⟶ G') (hr : r = r') (hG : G = G')
    (h : ∀ y, η.app y ≫ eqToHom (Functor.congr_obj hG y) =
      eqToHom (congrArg F.obj (Functor.congr_obj hr y)) ≫ η'.app y) :
    S.map hP hQ r η ≫ eqToHom (congrArg (S.obj hQ) hG) = S.map hP hQ r' η' := by
  subst hr hG
  obtain rfl : η = η' := NatTrans.ext (funext fun y => by simpa using h y)
  exact Category.comp_id _

variable (S : SmallSections.{u, v, w, 0} θ)

variable (θ) in
/-- The simplices of the space of flags, on which operators with signs at the vertices act. -/
noncomputable abbrev flagElements : SignedSimplexᵒᵖ ⥤ Type (max w v) :=
  SignedSimplex.toAction.op ⋙ (ActionSimplex.toPresheaf BZTwo.X).obj (flagSuperspace θ)

/-- The signs at the vertices act on flags by their values at the last vertices. -/
noncomputable def flagSign {m n : SignedSimplexᵒᵖ} (f : m ⟶ n) (F : Flags m.unop.of.len ⥤ V) :
    (Flags.map f.unop.2.toOrderHom).monotone.functor ⋙ F ⟶
      ((flagElements θ).map f F : Flags n.unop.of.len ⥤ V) where
  app y := θ.pow (f.unop.1 (Flags.last _ y)) _
  naturality y y' g := by
    have key {a b : V} (h : a ⟶ b) (s t : Parity.{max w v}) :
        h ≫ θ.pow t b = θ.pow s a ≫ h ≫ θ.pow (t * s) b := by
      rw [← θ.pow_naturality_assoc, ← θ.pow_mul, mul_assoc, Parity.mul_self, mul_one]
    exact key _ _ _

/-- Signs are compatible with equalities of objects. -/
theorem pow_comp_eqToHom {a b : V} (h : a = b) (s t : Parity.{max w v}) :
    (θ.pow s a ≫ θ.pow t a) ≫ eqToHom h = eqToHom h ≫ θ.pow (t * s) b := by
  subst h
  rw [← θ.pow_mul, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The sections over the flags of the simplices of the space of flags. -/
noncomputable def flagSections :
    Simplices ((ActionSimplex.toPresheaf BZTwo.X).obj (flagSuperspace θ)) ⥤ V :=
  elementsFunctor (flagElements θ) (fun {m} F => S.obj (contracts_flags m.unop.of.len) F)
    (fun {m m'} f F => S.map _ _ (Flags.map f.unop.2.toOrderHom).monotone.functor (flagSign f F))
    (fun {m} F => by
      refine ((comp_eqToHom_iff _ _ _).1 ((S.map_eq _ _ _ (Functor.leftUnitor F).hom
        (Flags.functor_ext Flags.map_id) ((flagElements θ).map_id_apply m F) fun y => ?_).trans
          (S.map_id _ F))).trans (Category.id_comp _)
      exact (congrArg (· ≫ _) (θ.pow_one _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    (fun {m m' m''} f g F => by
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (S.map_comp (contracts_flags m.unop.of.len)
        (contracts_flags m'.unop.of.len) (contracts_flags m''.unop.of.len) _ _ _ _).symm)
      refine (S.map_eq (contracts_flags m.unop.of.len) (contracts_flags m''.unop.of.len) _ _ ?_
        ((flagElements θ).map_comp_apply f g F).symm fun y => ?_).symm
      · exact Flags.functor_ext fun y => (Flags.map_comp _ _ y).symm
      · refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((pow_comp_eqToHom _ _ _).trans ?_)
        exact congrArg (fun i => _ ≫ θ.pow (g.unop.1 (Flags.last _ y) * f.unop.1 i) _)
          (Flags.last_map g.unop.2.toOrderHom y))

/-- The sections over flags are equivariant. -/
theorem flagSections_map_involution
    (x : Simplices ((ActionSimplex.toPresheaf BZTwo.X).obj (flagSuperspace θ))) :
    (flagSections S).map ((simplicesInvolution _).app x) = θ.app ((flagSections S).obj x) := by
  refine (S.map_eq (contracts_flags x.1.unop.of.len) (contracts_flags x.1.unop.of.len) _
    ((Functor.leftUnitor x.2).hom ≫ onFunctor θ x.2) (Flags.functor_ext Flags.map_id)
    ((simplicesInvolution _).app x).2 fun y => ?_).trans (S.map_onFunctor _ x.2)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((θ.pow_odd _).trans (Category.id_comp _).symm))
  exact (θ.pow_naturality Parity.odd _).symm

end FurtherProofs.MultifusionClassification
