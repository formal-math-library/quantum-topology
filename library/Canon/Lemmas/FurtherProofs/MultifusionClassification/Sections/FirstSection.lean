import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FlagSections

/-!
# Strings of morphisms and sections over their flags

The first vertex of a string of morphisms maps to the sections of the string over the flags of the
simplex. This is natural in the string as a simplex of the nerve.

## Main definitions

* `toFlagSections S`: the natural transformation.
-/

universe u v w p

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {V : Type w} [Category.{v} V] {θ : IdInvolution V}

/-- Constant sections depend on the diagram only up to equality. -/
theorem SmallSections.const_eq (S : SmallSections.{u, v, w, p} θ) {P : Type p} [SmallCategory P]
    [Small.{u} P] [LocallySmall.{u} P] (hP : Contracts P) {F F' : P ⥤ V} {X : V}
    (c : (Functor.const P).obj X ⟶ F) (c' : (Functor.const P).obj X ⟶ F') (hF : F = F')
    (h : ∀ y, c.app y ≫ eqToHom (Functor.congr_obj hF y) = c'.app y) :
    S.const hP c ≫ eqToHom (congrArg (S.obj hP) hF) = S.const hP c' := by
  subst hF
  obtain rfl : c = c' := NatTrans.ext (funext fun y => by simpa using h y)
  exact Category.comp_id _

/-- The first vertex of a string maps to the others. -/
noncomputable def vertexCone {k : ℕ} (C : ComposableArrows V k) :
    (Functor.const (Flags k)).obj (C.obj 0) ⟶ (Flags.last k).monotone.functor ⋙ C where
  app _ := C.map (homOfLE (Fin.zero_le _))
  naturality _ _ _ := (Category.id_comp _).trans (C.map_comp _ _)

/-- Signs along a string of morphisms, through a vertex in the middle. -/
theorem string_map_comp_pow {k : ℕ} (C : ComposableArrows V k) {a i j : Fin (k + 1)} (h : i = j)
    (ha : a ≤ j) (r s : Parity.{max w v}) :
    (C.map (homOfLE (Fin.zero_le i)) ≫ θ.pow s _) ≫ eqToHom (congrArg C.obj h) =
      (C.map (homOfLE (Fin.zero_le a)) ≫ θ.pow r _) ≫ C.map (homOfLE ha) ≫ θ.pow (s * r) _ := by
  subst h
  rw [eqToHom_refl, Category.comp_id, Category.assoc, ← θ.pow_naturality_assoc, ← θ.pow_mul,
    mul_assoc, Parity.mul_self, mul_one, ← C.map_comp_assoc]
  rfl

variable (θ) in
/-- The simplices of the nerve, on which operators with signs at the vertices act. -/
noncomputable abbrev nerveElements : SignedSimplexᵒᵖ ⥤ Type (max w v) :=
  SignedSimplex.toAction.op ⋙ (ActionSimplex.toPresheaf BZTwo.X).obj θ.superspace

variable (S : SmallSections.{u, v, w, 0} θ)

/-- The first vertex of a string maps to the sections over its flags. -/
noncomputable def toFlagSections :
    nerveVertex θ ⟶ (simplices.map ((ActionSimplex.toPresheaf BZTwo.X).map
      (toFlagSuperspace θ))).1 ⋙ flagSections S where
  app x := S.const (contracts_flags x.1.unop.of.len) (vertexCone x.2)
  naturality x x' f := by
    have key (C : (nerveElements θ).obj x'.1) (h : (nerveElements θ).map f.1 x.2 = C) :
        (nerveVertex θ).map (Y := ⟨x'.1, C⟩) ⟨f.1, h⟩ ≫
          S.const (contracts_flags x'.1.unop.of.len) (vertexCone C) =
        S.const (contracts_flags x.1.unop.of.len) (vertexCone x.2) ≫ ((simplices.map
          ((ActionSimplex.toPresheaf BZTwo.X).map (toFlagSuperspace θ))).1 ⋙ flagSections S).map
            (Y := ⟨x'.1, C⟩) ⟨f.1, h⟩ := by
      subst h
      refine (S.comp_const _ _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (· ≫ _) (S.const_map (contracts_flags x.1.unop.of.len)
        (contracts_flags x'.1.unop.of.len) _ _ _).symm).trans (Category.assoc _ _ _))
      refine (S.const_eq (contracts_flags x'.1.unop.of.len) _ _ ((simplices.map
        ((ActionSimplex.toPresheaf BZTwo.X).map (toFlagSuperspace θ))).1.map
          (Y := ⟨x'.1, (nerveElements θ).map f.1 x.2⟩) ⟨f.1, rfl⟩).2 fun y => ?_).symm
      refine Eq.trans ?_ ((congrArg (· ≫ _) (Category.comp_id _)).symm)
      exact string_map_comp_pow x.2 (Flags.last_map f.1.unop.2.toOrderHom y)
        (f.1.unop.2.toOrderHom.monotone (Fin.zero_le _)) _ _
    exact key x'.2 f.2

end FurtherProofs.MultifusionClassification
