import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restricted

/-!
# Coherent sections of restrictions are functorial

Let `t : E ⥤ E'` be a braided functor. A natural transformation from a diagram over `E` to the
restrictions of a diagram over `E'` is a morphism over `E` from the coherent sections of the one to
the restriction of the coherent sections of the other.

## Main definitions

* `overRestrict hH hF r α`: this morphism.

## Main results

* `overRestrict_value`, `overRestrict_map`, `map_overRestrict`, `overRestrict_change`,
  `overConst_overRestrict`: its values, its composites with morphisms of coherent sections and with
  the change of `t` along an isomorphism, and its values at constant coherent sections.
-/

universe w u v₁ v₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {E : Type v₁} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {P Q : Type u} [SmallCategory P]
  [SmallCategory Q] [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]

/-- Natural transformations with the same values. -/
theorem overMap_congr {F : P ⥤ CentralCat.{w, u} k ι E} {G : Q ⥤ CentralCat.{w, u} k ι E}
    (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
      (((F.map u).functor.fn i j).map x y).Faithful)
    (hG : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).toGrayCat.hom i j),
      (((G.map u).functor.fn i j).map x y).Faithful) {r r' : Q ⥤ P} {η : r ⋙ F ⟶ G}
    {η' : r' ⋙ F ⟶ G} (h : r = r')
    (hη : ∀ q, η.app q = eqToHom (congrArg F.obj (Functor.congr_obj h q)) ≫ η'.app q) :
    overMap hF hG r η = overMap hF hG r' η' := by
  subst h
  congr 1
  ext q
  exact (hη q).trans (Category.id_comp _)

end

variable {k : Type w} [Field k] {ι : Type} {E : Type v₁} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v₂} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {P Q R : Type u}
  [SmallCategory P] [SmallCategory Q] [SmallCategory R] [Finite (ConnectedComponents P)]
  [Finite (ConnectedComponents Q)] [Finite (ConnectedComponents R)]

section

variable (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k] {F : P ⥤ CentralCat.{w, u} k ι E'}
  {G : Q ⥤ CentralCat.{w, u} k ι E'}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)
  (hG : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).toGrayCat.hom i j),
    (((G.map u).functor.fn i j).map x y).Faithful)

/-- Natural transformations of restrictions. -/
theorem restrictedMap_map (r : Q ⥤ P) (η : r ⋙ F ⟶ G) :
    restrictedMap t hF ≫ restrictHom t (overMap hF hG r η) =
      overMap (F := F ⋙ restrictOver t) (G := G ⋙ restrictOver t) (faithful_restrictOver t hF)
        (faithful_restrictOver t hG) r (Functor.whiskerRight η (restrictOver t)) ≫
          restrictedMap t hG := by
  refine restricted_ext t hG ?_ fun q => ?_
  · exact (Category.id_comp (centralMor hF hG r η)).trans
      (Category.comp_id (centralMor hF hG r η)).symm
  · have h₁ := (restrictOver t).map_comp (overMap hF hG r η) (valueOver G hG q)
    have h₂ := congrArg (restrictHom t) (overMap_value hF hG r η q)
    have h₃ := (restrictOver t).map_comp (valueOver F hF (r.obj q)) (η.app q)
    refine (Category.assoc _ _ _).trans ((congrArg (restrictedMap t hF ≫ ·)
      (h₁.symm.trans (h₂.trans h₃))).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ restrictHom t (η.app q)) (restrictedMap_value t hF (r.obj q))).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (restrictedMap_value t hG q)).trans ?_))
    exact overMap_value (F := F ⋙ restrictOver t) (G := G ⋙ restrictOver t)
      (faithful_restrictOver t hF) (faithful_restrictOver t hG) r
        (Functor.whiskerRight η (restrictOver t)) q

variable {t} in
/-- Coherent sections of restrictions along isomorphic functors. -/
theorem restrictedMap_change {t' : E ⥤ E'} [t'.Braided] [t'.Additive] [t'.Linear k] (u : t ≅ t')
    [NatTrans.IsMonoidal u.hom] :
    restrictedMap t hF ≫ (restrictOverMap u).app (sectionsOver F hF) =
      overMap (F := F ⋙ restrictOver t) (G := F ⋙ restrictOver t') (faithful_restrictOver t hF)
        (faithful_restrictOver t' hF) (𝟭 P) (Functor.whiskerLeft F (restrictOverMap u)) ≫
          restrictedMap t' hF := by
  refine restricted_ext t' hF ?_ fun q => ?_
  · refine (Category.comp_id (𝟙 (centralSections F hF))).trans (Eq.trans ?_
      (Category.comp_id (overMap (F := F ⋙ restrictOver t) (G := F ⋙ restrictOver t')
        (faithful_restrictOver t hF) (faithful_restrictOver t' hF) (𝟭 P)
          (Functor.whiskerLeft F (restrictOverMap u))).functor).symm)
    exact (sectionsMap_id (F := F ⋙ underlying k ι E') fun u i j x y => hF u i j x y).symm
  · have h₁ := (restrictOverMap u).naturality (valueOver F hF q)
    refine (Category.assoc _ _ _).trans ((congrArg (restrictedMap t hF ≫ ·) h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ (restrictOverMap u).app (F.obj q)) (restrictedMap_value t hF q)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (restrictedMap_value t' hF q)).trans ?_))
    exact overMap_value (F := F ⋙ restrictOver t) (G := F ⋙ restrictOver t')
      (faithful_restrictOver t hF) (faithful_restrictOver t' hF) (𝟭 P)
        (Functor.whiskerLeft F (restrictOverMap u)) q

/-- The cone of the restrictions. -/
def restrictCone {X : CentralCat.{w, u} k ι E'} (c : (Functor.const P).obj X ⟶ F) :
    (Functor.const P).obj (restricted t X) ⟶ F ⋙ restrictOver t where
  app p := restrictHom t (c.app p)
  naturality p q u := by
    refine (Category.id_comp (restrictHom t (c.app q))).trans ?_
    refine (congrArg (restrictHom t) ((Category.id_comp (c.app q)).symm.trans
      (c.naturality u))).trans ?_
    exact (restrictOver t).map_comp (c.app p) (F.map u)

/-- Constant coherent sections of restrictions. -/
theorem overConst_restrictedMap {X : CentralCat.{w, u} k ι E'}
    (c : (Functor.const P).obj X ⟶ F) :
    overConst (F := F ⋙ restrictOver t) (faithful_restrictOver t hF) (restrictCone t c) ≫
      restrictedMap t hF = restrictHom t (overConst hF c) := by
  refine restricted_ext t hF ?_ fun q => ?_
  · exact Category.comp_id (centralConst hF c)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictedMap_value t hF q)).trans ?_)
    refine (overConst_value (F := F ⋙ restrictOver t) (X := restricted t X)
      (faithful_restrictOver t hF) (restrictCone t c) q).trans ?_
    exact (congrArg (restrictHom t) (overConst_value hF c q).symm).trans
      ((restrictOver t).map_comp (overConst hF c) (valueOver F hF q))

end

variable {t t' : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k] [t'.Braided] [t'.Additive]
  [t'.Linear k] {H : P ⥤ CentralCat.{w, u} k ι E} {F : Q ⥤ CentralCat.{w, u} k ι E'}
  {G : R ⥤ CentralCat.{w, u} k ι E'}
  (hH : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (H.obj p).toGrayCat.hom i j),
    (((H.map u).functor.fn i j).map x y).Faithful)
  (hF : ∀ {p q : Q} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)
  (hG : ∀ {p q : R} (u : p ⟶ q) (i j : ι) (x y : (G.obj p).toGrayCat.hom i j),
    (((G.map u).functor.fn i j).map x y).Faithful)

/-- Coherent sections, seen over `E` by restriction, from coherent sections over `E`. -/
def overRestrict (r : Q ⥤ P) (α : r ⋙ H ⟶ F ⋙ restrictOver t) :
    sectionsOver H hH ⟶ restricted t (sectionsOver F hF) :=
  overMap (G := F ⋙ restrictOver t) hH (faithful_restrictOver t hF) r α ≫ restrictedMap t hF

theorem overRestrict_value (r : Q ⥤ P) (α : r ⋙ H ⟶ F ⋙ restrictOver t) (q : Q) :
    overRestrict hH hF r α ≫ restrictHom t (valueOver F hF q) =
      valueOver H hH (r.obj q) ≫ α.app q := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictedMap_value t hF q)).trans ?_)
  exact overMap_value (G := F ⋙ restrictOver t) hH (faithful_restrictOver t hF) r α q

theorem overRestrict_map (r : Q ⥤ P) (α : r ⋙ H ⟶ F ⋙ restrictOver t) (r' : R ⥤ Q)
    (η : r' ⋙ F ⟶ G) : overRestrict hH hF r α ≫ restrictHom t (overMap hF hG r' η) =
      overRestrict hH hG (r' ⋙ r) ((Functor.associator r' r H).hom ≫ Functor.whiskerLeft r' α ≫
        Functor.whiskerRight η (restrictOver t)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictedMap_map t hF hG r' η)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictedMap t hG) ?_)))
  exact overMap_comp (G := F ⋙ restrictOver t) (H := G ⋙ restrictOver t) hH
    (faithful_restrictOver t hF) (faithful_restrictOver t hG) r α r'
      (Functor.whiskerRight η (restrictOver t))

theorem overRestrict_change (r : Q ⥤ P) (α : r ⋙ H ⟶ F ⋙ restrictOver t) (u : t ≅ t')
    [NatTrans.IsMonoidal u.hom] :
    overRestrict hH hF r α ≫ (restrictOverMap u).app (sectionsOver F hF) =
      overRestrict hH hF r (α ≫ Functor.whiskerLeft F (restrictOverMap u)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictedMap_change hF u)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictedMap t' hF) ?_)))
  refine (overMap_comp (G := F ⋙ restrictOver t) (H := F ⋙ restrictOver t') hH
    (faithful_restrictOver t hF) (faithful_restrictOver t' hF) r α (𝟭 Q)
      (Functor.whiskerLeft F (restrictOverMap u))).trans (congrArg
        (overMap (G := F ⋙ restrictOver t') hH (faithful_restrictOver t' hF) r) ?_)
  ext q
  exact Category.id_comp _

theorem map_overRestrict {J : R ⥤ CentralCat.{w, u} k ι E}
    (hJ : ∀ {p q : R} (u : p ⟶ q) (i j : ι) (x y : (J.obj p).toGrayCat.hom i j),
      (((J.map u).functor.fn i j).map x y).Faithful) (r' : P ⥤ R) (β : r' ⋙ J ⟶ H) (r : Q ⥤ P)
    (α : r ⋙ H ⟶ F ⋙ restrictOver t) : overMap hJ hH r' β ≫ overRestrict hH hF r α =
      overRestrict hJ hF (r ⋙ r') ((Functor.associator r r' J).hom ≫ Functor.whiskerLeft r β ≫ α) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictedMap t hF) (overMap_comp
    (H := F ⋙ restrictOver t) hJ hH (faithful_restrictOver t hF) r' β r α))

theorem overConst_overRestrict {X : CentralCat.{w, u} k ι E} (c : (Functor.const P).obj X ⟶ H)
    (r : Q ⥤ P) (α : r ⋙ H ⟶ F ⋙ restrictOver t) {Y : CentralCat.{w, u} k ι E'}
    (d : (Functor.const Q).obj Y ⟶ F) (Φ : X ⟶ restricted t Y)
    (h : ∀ q, c.app (r.obj q) ≫ α.app q = Φ ≫ restrictHom t (d.app q)) :
    overConst hH c ≫ overRestrict hH hF r α = Φ ≫ restrictHom t (overConst hF d) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (congrArg (Φ ≫ ·)
    (overConst_restrictedMap t hF d)))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ restrictedMap t hF) ?_
  refine (overConst_map (G := F ⋙ restrictOver t) hH (faithful_restrictOver t hF) c r α).trans
    (Eq.trans ?_ (comp_overConst (F := F ⋙ restrictOver t) (X := restricted t Y)
      (faithful_restrictOver t hF) Φ (restrictCone t d)).symm)
  refine congrArg (overConst (F := F ⋙ restrictOver t) (faithful_restrictOver t hF)) ?_
  ext q
  exact h q

end FurtherProofs.CoherentSections
