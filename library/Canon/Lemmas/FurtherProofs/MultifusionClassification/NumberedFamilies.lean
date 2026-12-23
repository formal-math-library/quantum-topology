/-
Families of multifusion 2-categories over a numbered model of the spectrum.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.EquivariantFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent

/-!
# Families with numbered points

In a family of multifusion 2-categories over a free model of `Spec E` the simple summands of the
units are the points of `Spec F`.  Let the points be numbered, and let the simple summands of the
unit of every multifusion 2-category be numbered too.  Then a family is the same as an equivariant
functor and a natural bijection of the two sets of numbers.

## Main definitions

* `FurtherProofs.MultifusionClassification.NumberedFamily`: equivariant functors with a bijection
  of the two sets of numbers.
* `FurtherProofs.MultifusionClassification.toNumberedFamily`: the functor from families to them.

## Main results

* `FurtherProofs.MultifusionClassification.areEquivalent_family_numbered`: the nerves of the two
  categories are weakly equivalent.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k]
  {P : FreeModel k E}

namespace Family

/-- The simple summands of the units in a family over a numbered model are numbered. -/
noncomputable def number (N : Numbering π P) (D : Family π P) (p : P.Obj) :
    Fin ((N.sheets.obj p).last + 1) ≃ (D.functor.obj p).Point :=
  Equiv.ofBijective (fun i => D.point (N.point i))
    ⟨fun _ _ h => ((D.point_eq_iff _ _).1 h).elim N.eq_of_hom, fun χ => by
      obtain ⟨x, rfl⟩ := D.exists_point χ
      obtain ⟨i, hi⟩ := N.exists_hom x
      exact ⟨i, ((D.point_eq_iff _ _).2 hi).symm⟩⟩

/-- The numbers are moved along the family. -/
theorem number_map (N : Numbering π P) (D : Family π P) {p q : P.Obj} (f : p ⟶ q)
    (i : Fin ((N.sheets.obj p).last + 1)) (a : (D.functor.obj p).Unit) :
    (D.number N q (Equiv.toFun (N.sheets.map f) i)).toFun
      (SuperMultifusion.unitMap (D.functor.map f) a) = (D.number N p i).toFun a :=
  (congrArg (fun χ : (D.functor.obj q).Point => χ.toFun _)
    ((D.point_eq_iff _ _).2 (N.nonempty_map f i)).symm).trans (D.point_map f (N.point i) a)

end Family

/-- Points of the unit are equal if their values are equal. -/
theorem SuperMultifusion.Point.ext_toFun {X : SuperMultifusion k} {χ χ' : X.Point}
    (h : ∀ a, χ.toFun a = χ'.toFun a) : χ = χ' := by
  cases χ
  cases χ'
  cases LinearMap.ext h
  rfl

section

variable (N : Numbering π P) (c : SuperMultifusion k ⥤ Context k)
  (ν : ∀ X : SuperMultifusion k, Fin ((c.obj X).objects.last + 1) ≃ X.Point)
  (hν : ∀ {X Y : SuperMultifusion k} (Φ : X ⟶ Y) (i : Fin ((c.obj X).objects.last + 1))
    (a : X.Unit), (ν Y (Equiv.toFun (c.map Φ).1 i)).toFun (SuperMultifusion.unitMap Φ a) =
      (ν X i).toFun a)

include hν in
/-- The number of a simple summand of the unit is moved with the summand. -/
theorem corner_symm_apply_iff {X Y : SuperMultifusion k} (Φ : X ⟶ Y) {χ : X.Point} {χ' : Y.Point} :
    Equiv.toFun (c.map Φ).1 ((ν X).symm χ) = (ν Y).symm χ' ↔
      ∀ a, χ'.toFun (SuperMultifusion.unitMap Φ a) = χ.toFun a := by
  obtain ⟨i, rfl⟩ := (ν X).surjective χ
  obtain ⟨j, rfl⟩ := (ν Y).surjective χ'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨fun h => h ▸ hν Φ i, fun h => ?_⟩
  obtain ⟨i', rfl⟩ := Equiv.surjective (c.map Φ).1 j
  refine congrArg _ ((ν X).injective (SuperMultifusion.Point.ext_toFun fun a => ?_))
  exact (h a).symm.trans (hν Φ i' a)

/-- Functors with numbered simple summands of the units. -/
abbrev NumberedFamily (N : Numbering π P) (c : SuperMultifusion k ⥤ Context k) : Type (u + 1) :=
  CostructuredArrow (ObjectProperty.ι _ ⋙
    (Functor.whiskeringRight (Lifted P.Obj) (SuperMultifusion k) Numbers).obj
      (c ⋙ Context.numbers) :
      EquivariantFunctor (liftedInvolution P.parity) SuperMultifusion.parityAction ⥤
        (Lifted P.Obj ⥤ Numbers)) (lowered P.Obj ⋙ N.sheets)

/-- The equivariant functor of a family. -/
abbrev Family.equivariant (D : Family π P) :
    EquivariantFunctor (liftedInvolution P.parity) (SuperMultifusion.parityAction (k := k)) :=
  ⟨lowered P.Obj ⋙ D.functor, fun p => D.map_parity p.down⟩

/-- The simple summands of the units in a family have the numbers of the points. -/
noncomputable def toNumberedFamily : Family π P ⥤ NumberedFamily N c where
  obj D := CostructuredArrow.mk (Y := D.equivariant)
    { app := fun p => (ν (D.functor.obj p.down)).trans (D.number N p.down).symm
      naturality := fun p q f => Equiv.ext fun i => by
        obtain ⟨j, rfl⟩ := ((D.number N p.down).trans (ν _).symm).surjective i
        change (D.number N q.down).symm (ν _ (Equiv.toFun (c.map (D.functor.map f.down)).1
          ((ν _).symm _))) = Equiv.toFun (N.sheets.map f.down)
            ((D.number N p.down).symm (ν _ ((ν _).symm _)))
        rw [(corner_symm_apply_iff c ν hν (D.functor.map f.down)).2 (D.number_map N f.down j)]
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  map {D D'} α := CostructuredArrow.homMk ⟨Functor.whiskerLeft (lowered P.Obj) α.1⟩ <| by
    ext p
    refine Equiv.ext fun i => ?_
    obtain ⟨j, rfl⟩ := ((D.number N p.down).trans (ν _).symm).surjective i
    change (D'.number N p.down).symm (ν _ (Equiv.toFun (c.map (α.1.app p.down)).1
      ((ν _).symm _))) = (D.number N p.down).symm (ν _ ((ν _).symm _))
    rw [(corner_symm_apply_iff c ν hν (α.1.app p.down) (χ := D.number N _ j)
      (χ' := D'.number N _ j)).2 (α.2 p.down (N.point j))]
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

instance : (toNumberedFamily N c ν hν).Faithful where
  map_injective h := Subtype.ext <| NatTrans.ext <| funext fun p =>
    congrArg (fun g => g.left.hom.app ⟨p⟩) h

instance : (toNumberedFamily N c ν hν).Full where
  map_surjective {D D'} g := by
    refine ⟨⟨{ app := fun p => g.left.hom.app ⟨p⟩
               naturality := fun p q f => g.left.hom.naturality (X := ⟨p⟩) (Y := ⟨q⟩) ⟨f⟩ },
      fun p x a => ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := N.exists_hom x
    have h : (D'.number N p).symm (ν _ (Equiv.toFun (c.map (g.left.hom.app ⟨p⟩)).1
        ((ν _).symm (D.number N p i)))) = (D.number N p).symm (ν _ ((ν _).symm (D.number N p i))) :=
      congrArg (fun t => Equiv.toFun (t.app ⟨p⟩) ((ν _).symm (D.number N p i)))
        (CostructuredArrow.w g)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_eq,
      ← Equiv.eq_symm_apply] at h
    rw [(D.point_eq_iff _ _).2 hi, (D'.point_eq_iff _ _).2 hi]
    exact (corner_symm_apply_iff c ν hν (g.left.hom.app ⟨p⟩)).1 h a

/-- The morphisms of points are isomorphisms. -/
private theorem isIso_point {t : SuperFiberFunctor k E} {x y : CostructuredArrow
    (SuperFiberFunctor.restrict (k := k) π) t} (f : x ⟶ y) : IsIso f := by
  have := IsIso.of_groupoid f.left
  exact isIso_of_reflects_iso f (CostructuredArrow.proj _ _)

instance : (toNumberedFamily N c ν hν).EssSurj where
  mem_essImage X := by
    let β (p : P.Obj) : Fin ((c.obj (X.left.obj.obj ⟨p⟩)).objects.last + 1) ≃
      Fin ((N.sheets.obj p).last + 1) := X.hom.app ⟨p⟩
    choose ι hι using fun p => N.exists_hom (p := p)
    have hι' {p : P.Obj} {x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π)
        (P.fiber.obj p)} {i : Fin ((N.sheets.obj p).last + 1)} (f : x ⟶ N.point i) : ι p x = i := by
      have := isIso_point f
      exact (N.eq_of_hom (inv f ≫ (hι _ x).some)).symm
    let D : Family π P :=
      { functor :=
          { obj := fun p => X.left.obj.obj ⟨p⟩
            map := fun f => X.left.obj.map ⟨f⟩
            map_id := fun p => X.left.obj.map_id ⟨p⟩
            map_comp := fun f g => X.left.obj.map_comp ⟨f⟩ ⟨g⟩ }
        map_parity := fun p => X.left.property ⟨p⟩
        point := fun {p} x => ν _ ((β p).symm (ι p x))
        point_eq_iff := fun {p} x y => by
          rw [(ν _).apply_eq_iff_eq, (β p).symm.apply_eq_iff_eq]
          refine ⟨fun h => ?_, fun ⟨f⟩ => hι' (f ≫ (hι _ y).some)⟩
          have := isIso_point (hι _ y).some
          exact ⟨(hι _ x).some ≫ eqToHom (congrArg _ h) ≫ inv (hι _ y).some⟩
        exists_point := fun {p} χ => ⟨N.point (β p ((ν _).symm χ)), by
          rw [hι' (𝟙 _), Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩
        point_map := fun {p q} f x a => by
          refine (corner_symm_apply_iff c ν hν (X.left.obj.map ⟨f⟩)).1 ?_ a
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            hι' ((CostructuredArrow.map (P.fiber.map f)).map (hι _ x).some ≫
              (N.nonempty_map f (ι p x)).some), Equiv.eq_symm_apply]
          refine (congrArg (fun t => Equiv.toFun t ((β p).symm (ι p x)))
            (X.hom.naturality (X := ⟨p⟩) (Y := ⟨q⟩) ⟨f⟩)).trans ?_
          exact congrArg (Equiv.toFun (N.sheets.map f)) ((β p).apply_symm_apply (ι p x)) }
    let e : D.equivariant.obj ≅ X.left.obj := NatIso.ofComponents (fun p => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
    refine ⟨D, ⟨CostructuredArrow.isoMk (ObjectProperty.isoMk _ e) ?_⟩⟩
    ext p
    refine Equiv.ext fun i => ((D.number N p.down).symm_apply_eq.2 ?_).symm
    change ν _ i = ν _ ((β p.down).symm (ι _ (N.point (β p.down
      (Equiv.toFun (c.map (𝟙 (X.left.obj.obj p))).1 i)))))
    rw [hι' (𝟙 _), Equiv.symm_apply_apply, c.map_id]
    rfl

include ν hν in
/-- **Families over a model are families over a category with a numbered covering.** -/
theorem areEquivalent_family_numbered :
    AreEquivalent (nerve (Family π P)) (nerve (NumberedFamily N c)) :=
  have := (⟨inferInstance, inferInstance, inferInstance⟩ :
    (toNumberedFamily N c ν hν).IsEquivalence)
  areEquivalent_nerve.{max 1 u, u + 1} (toNumberedFamily N c ν hν)

end

end FurtherProofs.MultifusionClassification
