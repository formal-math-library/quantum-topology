/-
The universal property of the one-object delooping of a braided fusion category.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittClass.Delooping
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The universal property of the one-object delooping

The one-object delooping of a braided fusion category `A` with Müger centre `sVect` has one object,
and `A` is the category of endomorphisms of its unit. It is the universal context on one object with
a map from `A` to the endomorphisms of the unit, and this determines the delooping as a functor.

## Main results

* `HigherFusion.exists_unit_delooping`: the delooping of `A` has one object, whose unit has `A` as
  endomorphisms, and it is universal with this.
* `HigherFusion.nonempty_iso_delooping_iff`: a functor is the delooping exactly when it has the
  universal property.
-/

universe u

open CategoryTheory

namespace HigherFusion

variable {k : Type u} [Field k]

variable (k) in
/-- **The delooping of `A`** has one object, and `A` is the category of endomorphisms of its unit:
the morphisms `η A` are braided equivalences over `sVect`, natural in `A`. Every compatible
equivalence of `A` with the endomorphisms of the unit of a context comes from exactly one
equivalence of the delooping with that context. -/
theorem exists_unit_delooping :
    ∃ η : 𝟭 (SVectNondegenerate k) ⟶ delooping k ⋙ WittContext.endUnitFunctor,
      ∀ A : SVectNondegenerate k,
        (∀ x y : ((delooping k).obj A).1.toGrayCat.hom 0 0, x = y) ∧
          ∀ (X : WittContext.{u, u} k 0) (f : A ⟶ WittContext.endUnitFunctor.obj X),
            ∃! Φ : (delooping k).obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f :=
  (exists_delooping k).choose_spec

/-- **The delooping is unique.** A functor from braided fusion categories over `sVect` to contexts
on one object is isomorphic to the delooping exactly when it has a universal map from each category
to the endomorphisms of the unit of its value. -/
theorem nonempty_iso_delooping_iff {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0} :
    Nonempty (F ≅ delooping k) ↔
      ∃ η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor,
        ∀ (A : SVectNondegenerate k) (X : WittContext.{u, u} k 0)
          (f : A ⟶ WittContext.endUnitFunctor.obj X),
            ∃! Φ : F.obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f := by
  have key {G : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
      {η : 𝟭 (SVectNondegenerate k) ⟶ G ⋙ WittContext.endUnitFunctor}
      (h : ∀ (A : SVectNondegenerate k) (X : WittContext.{u, u} k 0)
        (f : A ⟶ WittContext.endUnitFunctor.obj X),
          ∃! Φ : G.obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f) :
      Nonempty (G ⊣ WittContext.endUnitFunctor) := by
    let u A X : (G.obj A ⟶ X) ≃ (A ⟶ WittContext.endUnitFunctor.obj X) :=
      .ofBijective _ ((Function.bijective_iff_existsUnique _).2 (h A X))
    have hr {A X Y} (Φ : G.obj A ⟶ X) (Ψ : X ⟶ Y) :
        u A Y (Φ ≫ Ψ) = u A X Φ ≫ WittContext.endUnitFunctor.map Ψ :=
      (congrArg (η.app A ≫ ·) (Functor.map_comp _ Φ Ψ)).trans (Category.assoc ..).symm
    have hl {A B X} (f : A ⟶ B) (Φ : G.obj B ⟶ X) : u A X (G.map f ≫ Φ) = f ≫ u B X Φ :=
      (hr _ _).trans ((congrArg (· ≫ _) (η.naturality f).symm).trans (Category.assoc ..))
    exact ⟨.mkOfHomEquiv ⟨u, fun f g => (u _ _).symm_apply_eq.2 <| by
      rw [hl, (u _ _).apply_symm_apply], hr⟩⟩
  obtain ⟨η₀, h₀⟩ := exists_unit_delooping k
  obtain ⟨d⟩ := key fun A => (h₀ A).2
  constructor
  · rintro ⟨e⟩
    let adj := d.ofNatIsoLeft e.symm
    refine ⟨adj.unit, fun A X f => ⟨(adj.homEquiv A X).symm f, ?_, fun Φ h => ?_⟩⟩
    · exact ((adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ f) :)
    · exact (Equiv.eq_symm_apply _).2 ((adj.homEquiv_unit _ _ _).trans h)
  · rintro ⟨η, h⟩
    obtain ⟨d'⟩ := key h
    exact ⟨d'.leftAdjointUniq d⟩

end HigherFusion
