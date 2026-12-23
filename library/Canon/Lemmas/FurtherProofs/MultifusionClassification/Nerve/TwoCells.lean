import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate

/-!
# Compatible isomorphisms of compatible equivalences

Let `A` and `B` be braided fusion categories with Müger centre `sVect`.  Monoidal isomorphisms
between compatible braided equivalences `A ⟶ B` that respect the identifications with `sVect` are
the 2-morphisms of a 2-groupoid.  A compatible equivalence can be moved along any family of
isomorphisms of its values, and is determined by its values and such an isomorphism.

## Main definitions

* `FurtherProofs.MultifusionClassification.HomIso F G`: compatible monoidal isomorphisms.
* `FurtherProofs.MultifusionClassification.moved H r c`: the equivalence with values `r`.
-/

namespace FurtherProofs.MultifusionClassification

open CategoryTheory MonoidalCategory HigherFusion HigherFusion.SVectNondegenerate

universe u

variable {k : Type u} [Field k] {A B C D : SVectNondegenerate k}

/-- A compatible monoidal isomorphism of compatible equivalences. -/
structure HomIso (F G : Hom A B) where
  /-- The natural isomorphism. -/
  iso : F.functor ≅ G.functor
  isMonoidal : NatTrans.IsMonoidal iso.hom
  comm : ∀ e, iso.hom.app (A.embedding.obj e) ≫ G.iso.hom.app e = F.iso.hom.app e

namespace HomIso

attribute [local instance] HomIso.isMonoidal

variable {F G H : Hom A B}

/-- The component at an object. -/
abbrev app (a : HomIso F G) (X : A.carrier) : F.functor.obj X ⟶ G.functor.obj X := a.iso.hom.app X

@[ext]
theorem ext {a b : HomIso F G} (h : ∀ X, a.app X = b.app X) : a = b := by
  obtain ⟨a, _, _⟩ := a
  obtain ⟨b, _, _⟩ := b
  obtain rfl : a = b := Iso.ext (NatTrans.ext (funext h))
  rfl

/-- The identity. -/
def refl (F : Hom A B) : HomIso F F where
  iso := Iso.refl _
  isMonoidal := NatTrans.IsMonoidal.id
  comm _ := Category.id_comp _

/-- The inverse. -/
def symm (a : HomIso F G) : HomIso G F where
  iso := a.iso.symm
  isMonoidal := by
    dsimp only [Iso.symm_hom]
    infer_instance
  comm e := by
    rw [← a.comm e]
    simp

/-- The composite. -/
def trans (a : HomIso F G) (b : HomIso G H) : HomIso F H where
  iso := a.iso ≪≫ b.iso
  isMonoidal := by
    dsimp only [Iso.trans_hom]
    infer_instance
  comm e := by
    rw [← a.comm e, ← b.comm e]
    simp

/-- Precomposition with an equivalence. -/
def whiskerLeft (L : Hom C A) (a : HomIso F G) : HomIso (L.comp F) (L.comp G) where
  iso := Functor.isoWhiskerLeft L.functor a.iso
  isMonoidal := by
    dsimp only [Functor.isoWhiskerLeft_hom]
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft L.functor a.iso.hom))
  comm e := by
    rw [Hom.comp_iso, Hom.comp_iso, ← a.comm e]
    exact (a.iso.hom.naturality_assoc _ _).symm

/-- Postcomposition with an equivalence. -/
def whiskerRight (a : HomIso F G) (R : Hom B C) : HomIso (F.comp R) (G.comp R) where
  iso := Functor.isoWhiskerRight a.iso R.functor
  isMonoidal := by
    dsimp only [Functor.isoWhiskerRight_hom]
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight a.iso.hom R.functor))
  comm e := by
    rw [Hom.comp_iso, Hom.comp_iso, ← a.comm e, Functor.map_comp, Category.assoc]
    rfl

/-- The isomorphism of equal compatible equivalences. -/
def ofEq (h : F = G) : HomIso F G := h ▸ refl F

theorem ofEq_app (h : F = G) (X : A.carrier) :
    (ofEq h).app X = eqToHom (congrArg (fun F : Hom A B => F.functor.obj X) h) := by
  subst h
  rfl

end HomIso

/-- Composition of compatible equivalences is associative. -/
theorem comp_assoc (F : Hom A B) (G : Hom B C) (H : Hom C D) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  Category.assoc (obj := SVectNondegenerate k) F G H

/-- The identity is a left unit. -/
theorem id_comp (F : Hom A B) : (Hom.id A).comp F = F :=
  Category.id_comp (obj := SVectNondegenerate k) F

/-- The identity is a right unit. -/
theorem comp_id (F : Hom A B) : F.comp (Hom.id B) = F :=
  Category.comp_id (obj := SVectNondegenerate k) F

namespace HomIso

/-- The identity is a left unit, as an isomorphism. -/
def leftUnit (F : Hom A B) : HomIso ((Hom.id A).comp F) F where
  iso := F.functor.leftUnitor
  isMonoidal := inferInstanceAs (NatTrans.IsMonoidal F.functor.leftUnitor.hom)
  comm e := by
    rw [Hom.comp_iso]
    exact (Category.id_comp _).trans (((congrArg (· ≫ F.iso.hom.app e)
      (F.functor.map_id (A.embedding.obj e))).trans (Category.id_comp _)).symm)

/-- Composition is associative, as an isomorphism. -/
def associator (F : Hom A B) (G : Hom B C) (H : Hom C D) :
    HomIso ((F.comp G).comp H) (F.comp (G.comp H)) where
  iso := Functor.associator F.functor G.functor H.functor
  isMonoidal := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.associator F.functor G.functor H.functor).hom)
  comm e := by
    refine (Category.id_comp _).trans ?_
    rw [Hom.comp_iso, Hom.comp_iso, Hom.comp_iso, Hom.comp_iso]
    exact ((congrArg (· ≫ H.iso.hom.app e) (H.functor.map_comp _ _)).trans
      (Category.assoc _ _ _)).symm

/-- Precomposition of a triangle of compatible equivalences that commutes up to isomorphism. -/
def pre (F : Hom A B) {G : Hom B C} {H : Hom C D} {K : Hom B D} (a : HomIso (G.comp H) K) :
    HomIso ((F.comp G).comp H) (F.comp K) :=
  (associator F G H).trans (a.whiskerLeft F)

theorem pre_app (F : Hom A B) {G : Hom B C} {H : Hom C D} {K : Hom B D} (a : HomIso (G.comp H) K)
    (X : A.carrier) : (pre F a).app X = a.app (F.functor.obj X) :=
  Category.id_comp _

/-- Two triangles of compatible equivalences that commute up to isomorphism, one on the other. -/
def paste {F : Hom A B} {G : Hom B C} {H : Hom C D} {K : Hom B D} {L : Hom A D}
    (a : HomIso (G.comp H) K) (b : HomIso (F.comp K) L) : HomIso ((F.comp G).comp H) L :=
  (pre F a).trans b

theorem paste_app {F : Hom A B} {G : Hom B C} {H : Hom C D} {K : Hom B D} {L : Hom A D}
    (a : HomIso (G.comp H) K) (b : HomIso (F.comp K) L) (X : A.carrier) :
    (paste a b).app X = a.app (F.functor.obj X) ≫ b.app X :=
  congrArg (· ≫ b.app X) (pre_app F a X)

end HomIso

section Moved

variable (H : Hom A B) (r : A.carrier → B.carrier) (c : ∀ X, H.functor.obj X ≅ r X)

/-- The functor with prescribed values isomorphic to those of a given one. -/
def movedFunctor : A.carrier ⥤ B.carrier where
  obj := r
  map {X Y} h := (c X).inv ≫ H.functor.map h ≫ (c Y).hom

/-- It is isomorphic to the given functor. -/
def movedNatIso : H.functor ≅ movedFunctor H r c :=
  NatIso.ofComponents c fun h => by simp [movedFunctor]

noncomputable instance movedMonoidal : (movedFunctor H r c).Monoidal :=
  Functor.Monoidal.transport (movedNatIso H r c)

instance movedNatIso_isMonoidal : NatTrans.IsMonoidal (movedNatIso H r c).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (movedNatIso H r c)

noncomputable instance movedBraided : (movedFunctor H r c).Braided :=
  { movedMonoidal H r c, Functor.LaxBraided.ofNatIso (movedNatIso H r c) with }

/-- The compatible equivalence with prescribed values isomorphic to those of a given one. -/
noncomputable def moved : Hom A B where
  functor := movedFunctor H r c
  equivalence := by
    obtain ⟨h₁, h₂, h₃⟩ := H.equivalence
    have : (movedFunctor H r c).Additive := Functor.additive_of_iso (movedNatIso H r c)
    exact ⟨this, Functor.linear_of_iso k (movedNatIso H r c),
      Functor.isEquivalence_of_iso (movedNatIso H r c)⟩
  iso := Functor.isoWhiskerLeft A.embedding (movedNatIso H r c).symm ≪≫ H.iso
  isMonoidal := by
    have := H.isMonoidal
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom]
    infer_instance

/-- A compatible equivalence is isomorphic to the moved one. -/
noncomputable def movedIso : HomIso H (moved H r c) where
  iso := movedNatIso H r c
  isMonoidal := movedNatIso_isMonoidal H r c
  comm e := by
    simp [moved]

/-- A compatible equivalence is determined by its values and an isomorphism from a given one. -/
theorem eq_moved (F : Hom A B) (a : HomIso H F) :
    F = moved H F.functor.obj fun X => a.iso.app X := by
  have := a.isMonoidal
  refine Hom.ext' ?_ (heq_of_eq ?_) (fun X Y => heq_of_eq ?_) fun e => heq_of_eq ?_
  · refine Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq ?_
    simp [moved, movedFunctor]
  · exact NatTrans.IsMonoidal.unit.symm
  · change _ = (a.iso.inv.app X ⊗ₘ a.iso.inv.app Y) ≫ Functor.LaxMonoidal.μ H.functor X Y ≫
      a.iso.hom.app (X ⊗ Y)
    rw [NatTrans.IsMonoidal.tensor (τ := a.iso.hom) X Y, tensorHom_comp_tensorHom_assoc]
    simp
  · change _ = a.iso.inv.app _ ≫ H.iso.hom.app e
    rw [← a.comm e]
    simp

end Moved

/-- Two compatible equivalences with the same values are equal when isomorphisms from a third one
to them have the same components. -/
theorem hom_eq_of_iso {H F G : Hom A B} (a : HomIso H F) (b : HomIso H G)
    (h : F.functor.obj = G.functor.obj) (h' : ∀ X, HEq (a.app X) (b.app X)) : F = G := by
  have key : ∀ (r r' : A.carrier → B.carrier) (c : ∀ X, H.functor.obj X ≅ r X)
      (c' : ∀ X, H.functor.obj X ≅ r' X), r = r' → (∀ X, HEq (c X).hom (c' X).hom) →
        moved H r c = moved H r' c' := by
    rintro r _ c c' rfl h
    exact congrArg (moved H r) (funext fun X => Iso.ext (eq_of_heq (h X)))
  rw [eq_moved H F a, eq_moved H G b]
  exact key _ _ _ _ h h'

end FurtherProofs.MultifusionClassification
