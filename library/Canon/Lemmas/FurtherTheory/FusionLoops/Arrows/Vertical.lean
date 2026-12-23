import Canon.Lemmas.FurtherTheory.FusionLoops.Reading.LabelBicat

/-!
# Composition as a functor, up to natural isomorphism

* `nonempty_compFunctor_assoc`: Composition is associative as a functor.
* `nonempty_compFunctor_leftUnit`: Composition with the identity first is the identity.
* `nonempty_compFunctor_rightUnit`: Composition with the identity last is the identity.
* `homMk_compFunctor_obj`: the class of a composite is the composite of the classes.
* `homSpaceMapOfEq_square`: Images of arrows around a commuting square of maps agree.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe v

open CategoryTheory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c d : Y.Obj}

/-- Composition is associative as a functor. -/
theorem nonempty_compFunctor_assoc :
    Nonempty ((𝟭 (hoCat (Y.homSpace a b))).prod (compFunctor hY b c d) ⋙ compFunctor hY a b d ≅
      prod.inverseAssociator _ _ _ ⋙
        (compFunctor hY a b c).prod (𝟭 (hoCat (Y.homSpace c d))) ⋙ compFunctor hY a c d) := by
  let M := markedComparison hY
  have := M.full a d
  have := M.faithful a d
  let app : ∀ p : hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) × hoCat (Y.homSpace c d),
      (compFunctor hY a b d).obj (p.1, (compFunctor hY b c d).obj p.2) ≅
        (compFunctor hY a c d).obj ((compFunctor hY a b c).obj (p.1, p.2.1), p.2.2) := fun p =>
    (M.hom a d).preimageIso (M.compIso _ _ ≪≫ Bicategory.whiskerLeftIso _ (M.compIso _ _) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (M.compIso _ _).symm _ ≪≫
        (M.compIso _ _).symm)
  refine ⟨NatIso.ofComponents (fun p => app p) fun {p q} f => ?_⟩
  apply (M.hom a d).map_injective
  change (M.hom a d).map ((compFunctor hY a b d).map (Prod.mkHom f.1
      ((compFunctor hY b c d).map (Prod.mkHom f.2.1 f.2.2))) ≫ (app q).hom) =
    (M.hom a d).map ((app p).hom ≫ (compFunctor hY a c d).map
      (Prod.mkHom ((compFunctor hY a b c).map (Prod.mkHom f.1 f.2.1)) f.2.2))
  have h₀ := M.compIso_natural f.2.1 f.2.2
  have h₁ := M.compIso_natural f.1 ((compFunctor hY b c d).map (Prod.mkHom f.2.1 f.2.2))
  have h₂ := M.compIso_natural f.1 f.2.1
  have h₃ := M.compIso_natural ((compFunctor hY a b c).map (Prod.mkHom f.1 f.2.1)) f.2.2
  simp only [Functor.map_comp, app, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h₁, ← Bicategory.whiskerLeft_comp_assoc, h₀]
  have inv : ∀ {x y z : Y.Obj} {p p' : hoCat (Y.homSpace x y)} {r r' : hoCat (Y.homSpace y z)}
      (φ : p ⟶ p') (ψ : r ⟶ r'),
      (M.compIso p r).inv ≫ (M.hom x z).map ((compFunctor hY x y z).map (Prod.mkHom φ ψ)) =
        ((M.hom x y).map φ ▷ (M.hom y z).obj r ≫ (M.hom x y).obj p' ◁ (M.hom y z).map ψ) ≫
          (M.compIso p' r').inv := fun {x y z p p' r r'} φ ψ => by
    rw [Iso.eq_comp_inv, Category.assoc, M.compIso_natural, Iso.inv_hom_id_assoc]
  rw [inv ((compFunctor hY a b c).map (Prod.mkHom f.1 f.2.1)) f.2.2]
  simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, inv f.1 f.2.1]
  simp only [Category.assoc, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Bicategory.whisker_assoc]
  rw [← Bicategory.whisker_exchange_assoc ((M.hom a b).map f.1) (M.compIso p.2.1 p.2.2).hom,
    ← Bicategory.whisker_exchange_assoc (M.compIso q.1 q.2.1).inv ((M.hom c d).map f.2.2)]
  simp

/-- Composition with the identity first is the identity. -/
theorem nonempty_compFunctor_leftUnit :
    Nonempty (Prod.sectR (hoCat.mk (Y.idHom a)) (hoCat (Y.homSpace a b)) ⋙ compFunctor hY a a b ≅
      𝟭 _) := by
  let M := markedComparison hY
  have := M.full a b
  have := M.faithful a b
  let app : ∀ p, (compFunctor hY a a b).obj (hoCat.mk (Y.idHom a), p) ≅ p := fun p =>
    (M.hom a b).preimageIso (M.compIso _ _ ≪≫ Bicategory.whiskerRightIso (M.idIso a) _ ≪≫ λ_ _)
  refine ⟨NatIso.ofComponents (fun p => app p) fun {p q} f => ?_⟩
  apply (M.hom a b).map_injective
  change (M.hom a b).map ((compFunctor hY a a b).map (Prod.mkHom (𝟙 _) f) ≫ (app q).hom) =
    (M.hom a b).map ((app p).hom ≫ f)
  have h₁ := M.compIso_natural (𝟙 (hoCat.mk (Y.idHom a))) f
  simp only [Functor.map_comp, app, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h₁]
  simp [Bicategory.whisker_exchange_assoc]

/-- Composition with the identity last is the identity. -/
theorem nonempty_compFunctor_rightUnit :
    Nonempty (Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk (Y.idHom b)) ⋙ compFunctor hY a b b ≅
      𝟭 _) := by
  let M := markedComparison hY
  have := M.full a b
  have := M.faithful a b
  let app : ∀ p, (compFunctor hY a b b).obj (p, hoCat.mk (Y.idHom b)) ≅ p := fun p =>
    (M.hom a b).preimageIso (M.compIso _ _ ≪≫ Bicategory.whiskerLeftIso _ (M.idIso b) ≪≫ ρ_ _)
  refine ⟨NatIso.ofComponents (fun p => app p) fun {p q} f => ?_⟩
  apply (M.hom a b).map_injective
  change (M.hom a b).map ((compFunctor hY a b b).map (Prod.mkHom f (𝟙 _)) ≫ (app q).hom) =
    (M.hom a b).map ((app p).hom ≫ f)
  have h₁ := M.compIso_natural f (𝟙 (hoCat.mk (Y.idHom b)))
  simp only [Functor.map_comp, app, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  rw [reassoc_of% h₁]
  simp [← Bicategory.whisker_exchange_assoc]

/-- The class of a composite is the composite of the classes. -/
theorem homMk_compFunctor_obj (p : hoCat (Y.homSpace a b)) (q : hoCat (Y.homSpace b c)) :
    hoCat.homMk ((compFunctor hY a b c).obj (p, q)).as = hoCat.homMk p.as ≫ hoCat.homMk q.as := by
  let i := (sidesEquivalence hY a b c).counitIso.app (p, q)
  exact (homMk_comp_of_witness hY ((sidesEquivalence hY a b c).inverse.obj (p, q))
    ((CategoryTheory.Prod.fst _ _).mapIso i) ((CategoryTheory.Prod.snd _ _).mapIso i)
    (r := ((compFunctor hY a b c).obj (p, q)).as) (Iso.refl _)).symm

/-- Composition with an invertible arrow last is an equivalence. -/
theorem isEquivalence_compRight (j : (Y.homSpace b c).Obj) [IsIso (hoCat.homMk j)] :
    (Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk j) ⋙ compFunctor hY a b c).IsEquivalence := by
  have key : ∀ {b c : Y.Obj} (j : (Y.homSpace b c).Obj) (i : (Y.homSpace c b).Obj),
      hoCat.homMk j ≫ hoCat.homMk i = 𝟙 _ →
      Nonempty ((Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk j) ⋙ compFunctor hY a b c) ⋙
        Prod.sectL _ (hoCat.mk i) ⋙ compFunctor hY a c b ≅ 𝟭 _) := fun {b c} j i e => by
    obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := b)
    obtain ⟨ρ⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := b)
    obtain ⟨u⟩ := nonempty_iso_of_homMk_eq hY
      ((homMk_compFunctor_obj hY (hoCat.mk j) (hoCat.mk i)).trans
        (e.trans (hoCat.homMk_idHom b).symm))
    let S : hoCat (Y.homSpace a b) ⥤
        hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) × hoCat (Y.homSpace c b) :=
      Prod.sectL _ (hoCat.mk j, hoCat.mk i)
    let e₁ : (Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk j) ⋙ compFunctor hY a b c) ⋙
        Prod.sectL _ (hoCat.mk i) ⋙ compFunctor hY a c b ≅ S ⋙ prod.inverseAssociator _ _ _ ⋙
          (compFunctor hY a b c).prod (𝟭 _) ⋙ compFunctor hY a c b :=
      NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
    let e₂ : S ⋙ (𝟭 _).prod (compFunctor hY b c b) ≅
        Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk (Y.idHom b)) :=
      NatIso.ofComponents (fun p => (Iso.refl p).prod u) fun {p q} f => by
        refine Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) ?_
        change (compFunctor hY b c b).map (𝟙 _) ≫ u.hom = u.hom ≫ 𝟙 _
        exact (congrArg (· ≫ u.hom) ((compFunctor hY b c b).map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft S α.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₂ _ ≪≫ ρ⟩
  obtain ⟨i, hi⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice (inv (hoCat.homMk j))
  obtain ⟨e⟩ := key j i (by rw [hi, IsIso.hom_inv_id])
  obtain ⟨e'⟩ := key i j (by rw [hi, IsIso.inv_hom_id])
  exact (CategoryTheory.Equivalence.mk _ _ e.symm e').isEquivalence_functor

/-- Composition with an invertible arrow first is an equivalence. -/
theorem isEquivalence_compLeft (j : (Y.homSpace a b).Obj) [IsIso (hoCat.homMk j)] :
    (Prod.sectR (hoCat.mk j) (hoCat (Y.homSpace b c)) ⋙ compFunctor hY a b c).IsEquivalence := by
  have key : ∀ {a b : Y.Obj} (j : (Y.homSpace a b).Obj) (i : (Y.homSpace b a).Obj),
      hoCat.homMk i ≫ hoCat.homMk j = 𝟙 _ →
      Nonempty ((Prod.sectR (hoCat.mk j) (hoCat (Y.homSpace b c)) ⋙ compFunctor hY a b c) ⋙
        Prod.sectR (hoCat.mk i) _ ⋙ compFunctor hY b a c ≅ 𝟭 _) := fun {a b} j i e => by
    obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := b) (b := a) (c := b) (d := c)
    obtain ⟨lu⟩ := nonempty_compFunctor_leftUnit hY (a := b) (b := c)
    obtain ⟨u⟩ := nonempty_iso_of_homMk_eq hY
      ((homMk_compFunctor_obj hY (hoCat.mk i) (hoCat.mk j)).trans
        (e.trans (hoCat.homMk_idHom b).symm))
    let S : hoCat (Y.homSpace b c) ⥤
        hoCat (Y.homSpace b a) × hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) :=
      Prod.sectR (hoCat.mk j) _ ⋙ Prod.sectR (hoCat.mk i) _
    let e₁ : (Prod.sectR (hoCat.mk j) (hoCat (Y.homSpace b c)) ⋙ compFunctor hY a b c) ⋙
        Prod.sectR (hoCat.mk i) _ ⋙ compFunctor hY b a c ≅
          S ⋙ (𝟭 _).prod (compFunctor hY a b c) ⋙ compFunctor hY b a c :=
      NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
    let e₂ : S ⋙ prod.inverseAssociator _ _ _ ⋙ (compFunctor hY b a b).prod (𝟭 _) ≅
        Prod.sectR (hoCat.mk (Y.idHom b)) (hoCat (Y.homSpace b c)) :=
      NatIso.ofComponents (fun p => u.prod (Iso.refl p)) fun {p q} f => by
        refine Prod.ext ?_ ((Category.comp_id f).trans (Category.id_comp f).symm)
        change (compFunctor hY b a b).map (𝟙 _) ≫ u.hom = u.hom ≫ 𝟙 _
        exact (congrArg (· ≫ u.hom) ((compFunctor hY b a b).map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft S α ≪≫
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
        S ⋙ prod.inverseAssociator _ _ _ ⋙ (compFunctor hY b a b).prod (𝟭 _) ⋙
            compFunctor hY b b c ≅
          (S ⋙ prod.inverseAssociator _ _ _ ⋙ (compFunctor hY b a b).prod (𝟭 _)) ⋙
            compFunctor hY b b c) ≪≫ Functor.isoWhiskerRight e₂ _ ≪≫ lu⟩
  obtain ⟨i, hi⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice (inv (hoCat.homMk j))
  obtain ⟨e⟩ := key j i (by rw [hi, IsIso.inv_hom_id])
  obtain ⟨e'⟩ := key i j (by rw [hi, IsIso.hom_inv_id])
  exact (CategoryTheory.Equivalence.mk _ _ e.symm e').isEquivalence_functor

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory _root_.HigherCat
  HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Arrows

variable {n : ℕ} {P A B D : NUpleSimplicialSpace.{v} (n + 2)}

variable {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ D} {a a' a'' : A.Obj} {b b' b'' : B.Obj}
  {d d' d'' : D.Obj}

/-- The arrows between two points of the apex form a pair span over the arrows between their
images. -/
theorem isPairSpan_homSpaceMapOfEq (h : IsPairSpan α β) {t t' : P.Obj} (ha : objMap α t = a)
    (ha' : objMap α t' = a') (hb : objMap β t = b) (hb' : objMap β t' = b') :
    IsPairSpan (homSpaceMapOfEq α ha ha') (homSpaceMapOfEq β hb hb') := by
  subst ha ha' hb hb'
  exact h.homSpace t t'

/-- Images of arrows around a commuting square of maps agree. -/
theorem homSpaceMapOfEq_square {A' : NUpleSimplicialSpace.{v} (n + 2)} {p : P ⟶ A} {q : A ⟶ D}
    {r : P ⟶ A'} {s : A' ⟶ D} (e : p ≫ q = r ≫ s) {x y : P.Obj} {x₁ y₁ : A.Obj} {x₂ y₂ : A'.Obj}
    {x' y' : D.Obj} (hx₁ : objMap p x = x₁) (hy₁ : objMap p y = y₁) (hx₂ : objMap r x = x₂)
    (hy₂ : objMap r y = y₂) (hx : objMap q x₁ = x') (hy : objMap q y₁ = y')
    (kx : objMap s x₂ = x') (ky : objMap s y₂ = y') :
    homSpaceMapOfEq p hx₁ hy₁ ≫ homSpaceMapOfEq q hx hy =
      homSpaceMapOfEq r hx₂ hy₂ ≫ homSpaceMapOfEq s kx ky := by
  subst hx₁ hy₁ hx₂ hy₂
  exact (homSpaceMapOfEq_comp p q rfl rfl hx hy hx hy).symm.trans
    ((homSpaceMapOfEq_congr e _ _ kx ky).trans (homSpaceMapOfEq_comp r s rfl rfl kx ky kx ky))

end Arrows

end HigherFusion

end

end FurtherTheory.FusionLoops
