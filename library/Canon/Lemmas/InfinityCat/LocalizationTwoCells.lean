import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# 2-cells out of a localisation

Restriction along a localisation of quasicategories is bijective on 2-cells.  So a transformation
between functors out of a localisation is given on the source, and it is invertible as soon as
its components at the images of the vertices of the source are.  In particular two functors on
localisations are adjoint as soon as a unit and a counit are given on the sources and the two
composites in the triangle equalities are invertible at the images.  This is how derived functors
computed by deformations become adjoint functors of infinity-categories.

## Main results

* `InfinityCat.TwoCells.whiskerLeft_bijective_of_isLocalizationAt`: bijectivity.
* `InfinityCat.TwoCells.isIso_of_isLocalizationAt`: invertibility on the source.
* `InfinityCat.TwoCells.exists_adjunction_of_isLocalizationAt`: adjunctions on localisations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SimplicialCategory

noncomputable section

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatLocalization (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {A B E : SSet.QCat.{u}} {i : A ⟶ B} {S : A.obj _⦋1⦌ → Prop}

/-- The functor of the restriction sends the vertex of a functor to that of its restriction. -/
theorem pre_app_vertex (i : A ⟶ B) (k : B ⟶ E) :
    ((pre i.hom).app E.obj).app _ (vertex k) = vertex (i ≫ k) := by
  rw [vertex_eq, pre_app_funSimplex, whiskerRight_fst_assoc]
  exact (vertex_eq _).symm

/-- The class of the image of an edge, read between equal vertices. -/
theorem conj_map_homMk {X Y : SSet.{u}} (φ : X ⟶ Y) {x y : X _⦋0⦌} (e : SSet.Edge x y)
    {z z' : Y _⦋0⦌} (p : z = φ.app _ x) (q : φ.app _ y = z') (e' : SSet.Edge z z')
    (h : φ.app _ e.edge = e'.edge) :
    eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y)) p) ≫
        (Truncated.mapHomotopyCategory ((truncation 2).map φ)).map
          (Truncated.HomotopyCategory.homMk e.toTruncated) ≫
        eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y)) q) =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  subst p q
  obtain rfl : e' = e.map φ := SSet.Edge.ext h.symm
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (Truncated.mapHomotopyCategory_homMk _ _))

/-- Restriction of the class of a homotopy is the class of the restricted homotopy, read between
equal vertices. -/
theorem conj_pre_map_homMk {f g : B ⟶ E} (h : B.obj ⊗ Δ[1] ⟶ E.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    (h₀' : ι₀ ≫ (i.hom ▷ Δ[1]) ≫ h = (i ≫ f).hom)
    (h₁' : ι₁ ≫ (i.hom ▷ Δ[1]) ≫ h = (i ≫ g).hom) :
    eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        ((ihom A.obj).obj E.obj))) (pre_app_vertex i f).symm) ≫
      (Truncated.mapHomotopyCategory ((truncation 2).map ((pre i.hom).app E.obj))).map
        (Truncated.HomotopyCategory.homMk (edgeOf h h₀ h₁).toTruncated) ≫
      eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        ((ihom A.obj).obj E.obj))) (pre_app_vertex i g)) =
    Truncated.HomotopyCategory.homMk (edgeOf _ h₀' h₁').toTruncated :=
  conj_map_homMk ((pre i.hom).app E.obj) (edgeOf h h₀ h₁) (pre_app_vertex i f).symm
    (pre_app_vertex i g) (edgeOf _ h₀' h₁') (pre_app_funSimplex i.hom h)

/-- **Restriction along a localisation is bijective on 2-cells.** -/
theorem whiskerLeft_bijective_of_isLocalizationAt (hi : IsLocalizationAt S i.hom)
    (f g : B ⟶ E) : Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft i m := by
  obtain ⟨hfull, hfaith, -⟩ := hi.2 E.obj E.property
  let P := Truncated.mapHomotopyCategory ((truncation 2).map ((pre i.hom).app E.obj))
  have hfull : P.Full := hfull
  have hfaith : P.Faithful := hfaith
  refine ⟨fun m m' e => ?_, fun n => ?_⟩
  · obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
    obtain ⟨h', h₀', h₁', rfl⟩ := exists_twoCell_eq m'
    replace e : Bicategory.whiskerLeft i (twoCell h h₀ h₁) =
      Bicategory.whiskerLeft i (twoCell h' h₀' h₁') := e
    rw [whiskerLeft_twoCell h h₀ h₁ i (by rw [ι₀_comp_assoc, h₀]; rfl)
        (by rw [ι₁_comp_assoc, h₁]; rfl),
      whiskerLeft_twoCell h' h₀' h₁' i (by rw [ι₀_comp_assoc, h₀']; rfl)
        (by rw [ι₁_comp_assoc, h₁']; rfl)] at e
    have key := (conj_pre_map_homMk (i := i) h h₀ h₁ _ _).trans
      ((congrArg CatEnrichedOrdinary.Hom.base e).trans
        (conj_pre_map_homMk (i := i) h' h₀' h₁' _ _).symm)
    exact CatEnrichedOrdinary.Hom.ext _ _
      (hfaith.map_injective ((eqToHom_conj_bijective _ _).1 key))
  · obtain ⟨k, k₀, k₁, rfl⟩ := exists_twoCell_eq n
    obtain ⟨q, hq⟩ := (eqToHom_conj_bijective
      (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        ((ihom A.obj).obj E.obj))) (pre_app_vertex i f).symm)
      (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        ((ihom A.obj).obj E.obj))) (pre_app_vertex i g))).2
      (Truncated.HomotopyCategory.homMk (edgeOf k k₀ k₁).toTruncated)
    obtain ⟨p, rfl⟩ := hfull.map_surjective
      (X := Truncated.HomotopyCategory.mk (vertex f))
      (Y := Truncated.HomotopyCategory.mk (vertex g)) q
    obtain ⟨h, h₀, h₁, hh⟩ := exists_twoCell_eq (CatEnrichedOrdinary.Hom.mk p : f ⟶ g)
    obtain rfl : Truncated.HomotopyCategory.homMk (edgeOf h h₀ h₁).toTruncated = p :=
      congrArg CatEnrichedOrdinary.Hom.base hh
    refine ⟨twoCell h h₀ h₁, ?_⟩
    change Bicategory.whiskerLeft i (twoCell h h₀ h₁) = _
    rw [whiskerLeft_twoCell h h₀ h₁ i (by rw [ι₀_comp_assoc, h₀]; rfl)
        (by rw [ι₁_comp_assoc, h₁]; rfl)]
    exact CatEnrichedOrdinary.Hom.ext _ _
      ((conj_pre_map_homMk (i := i) h h₀ h₁ _ _).symm.trans hq)

/-- A 2-cell out of a localisation is invertible as soon as its components at the images of the
vertices of the source are. -/
theorem isIso_of_isLocalizationAt (hi : IsLocalizationAt S i.hom) {f g : B ⟶ E} (m : f ⟶ g)
    (h : ∀ a, IsIso ((toHo.map m).app (Truncated.HomotopyCategory.mk (i.hom.app _ a)))) :
    IsIso m := by
  have : IsIso (Bicategory.whiskerLeft i m) := (isIso_iff_forall_app _).2 fun a =>
    (Iff.of_eq (congrArg (fun x => IsIso x) (toHo_whiskerLeft_app i m a))).mpr (h a)
  obtain ⟨n, hn⟩ := (whiskerLeft_bijective_of_isLocalizationAt hi g f).2
    (inv (Bicategory.whiskerLeft i m))
  replace hn : Bicategory.whiskerLeft i n = inv (Bicategory.whiskerLeft i m) := hn
  exact ⟨n, (whiskerLeft_bijective_of_isLocalizationAt hi f f).1
      ((Bicategory.whiskerLeft_comp i m n).trans ((congrArg (_ ≫ ·) hn).trans
        ((IsIso.hom_inv_id _).trans (Bicategory.whiskerLeft_id i f).symm))),
    (whiskerLeft_bijective_of_isLocalizationAt hi g g).1
      ((Bicategory.whiskerLeft_comp i n m).trans ((congrArg (· ≫ _) hn).trans
        ((IsIso.inv_hom_id _).trans (Bicategory.whiskerLeft_id i g).symm)))⟩

/-- A composite of four morphisms is invertible when the last and the composite of the others
are. -/
theorem isIso_comp_comp_comp {V : Type*} [Category V] {x₀ x₁ x₂ x₃ x₄ : V} {p : x₀ ⟶ x₁}
    {q : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {s : x₃ ⟶ x₄} (hs : IsIso s) (h : IsIso (p ≫ q ≫ r)) :
    IsIso (p ≫ q ≫ r ≫ s) := by
  simpa only [Category.assoc] using (IsIso.comp_isIso' h hs)

/-- A composite of four morphisms is invertible when the first and the composite of the others
are. -/
theorem isIso_comp_comp_comp' {V : Type*} [Category V] {x₀ x₁ x₂ x₃ x₄ : V} {p : x₀ ⟶ x₁}
    {q : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {s : x₃ ⟶ x₄} (hp : IsIso p) (h : IsIso (q ≫ r ≫ s)) :
    IsIso ((p ≫ q ≫ r) ≫ s) := by
  simpa only [Category.assoc] using (IsIso.comp_isIso' hp h)

/-- The functor of an identity fixes morphisms. -/
theorem toHo_id_map {X Y : ((truncation 2).obj A.obj).HomotopyCategory} (m : X ⟶ Y) :
    (toHo.obj (𝟙 A)).map m = m := by
  have := A.property
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := exists_homMk_eq m
  rfl

/-- The components of the zigzag of a left functor. -/
theorem toHo_leftZigzag_app {L : B ⟶ E} {R : E ⟶ B} (u : 𝟙 B ⟶ L ≫ R) (c : R ≫ L ⟶ 𝟙 E)
    (b : B.obj _⦋0⦌) :
    (toHo.map (Bicategory.leftZigzag u c)).app (Truncated.HomotopyCategory.mk b) =
      (HoCat.functor L).map ((toHo.map u).app (Truncated.HomotopyCategory.mk b)) ≫
        (toHo.map c).app (Truncated.HomotopyCategory.mk (L.hom.app _ b)) := by
  change (toHo.map (Bicategory.whiskerRight u L ≫ (Bicategory.associator L R L).hom ≫
    Bicategory.whiskerLeft L c)).app _ = _
  refine (toHo_comp_app _ _ _).trans ((congrArg₂ (· ≫ ·) (toHo_whiskerRight_app u L b)
    ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_associator_app L R L _).1
      (toHo_whiskerLeft_app L c b)))).trans ?_)
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The components of the zigzag of a right functor. -/
theorem toHo_rightZigzag_app {L : B ⟶ E} {R : E ⟶ B} (u : 𝟙 B ⟶ L ≫ R) (c : R ≫ L ⟶ 𝟙 E)
    (d : E.obj _⦋0⦌) :
    (toHo.map (Bicategory.rightZigzag u c)).app (Truncated.HomotopyCategory.mk d) =
      (toHo.map u).app (Truncated.HomotopyCategory.mk (R.hom.app _ d)) ≫
        (HoCat.functor R).map ((toHo.map c).app (Truncated.HomotopyCategory.mk d)) := by
  change (toHo.map (Bicategory.whiskerLeft R u ≫ (Bicategory.associator R L R).inv ≫
    Bicategory.whiskerRight c R)).app _ = _
  refine (toHo_comp_app _ _ _).trans ((congrArg₂ (· ≫ ·) (toHo_whiskerLeft_app R u d)
    ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_associator_app R L R _).2
      (toHo_whiskerRight_app c R d)))).trans ?_)
  exact congrArg (_ ≫ ·) (Category.id_comp _)

variable {C D : SSet.QCat.{u}} {j : C ⟶ D} {T : C.obj _⦋1⦌ → Prop}

open Truncated.HomotopyCategory in
/-- **Adjunctions on localisations.**  Let `u₀ : i ⟶ i ≫ L ≫ R` and `c₀ : j ≫ R ≫ L ⟶ j` be given
on the sources of two localisations, with representatives `l` and `r` of the two functors at the
images.  If the composites in the two triangle equalities are invertible at these images, `L` is
left adjoint to `R`. -/
theorem exists_adjunction_of_isLocalizationAt (hi : IsLocalizationAt S i.hom)
    (hj : IsLocalizationAt T j.hom) {L : B ⟶ D} {R : D ⟶ B} (u₀ : i ⟶ i ≫ L ≫ R)
    (c₀ : j ≫ R ≫ L ⟶ j) (l : A.obj _⦋0⦌ → C.obj _⦋0⦌) (r : C.obj _⦋0⦌ → A.obj _⦋0⦌)
    (σ : ∀ a, (mk (L.hom.app _ (i.hom.app _ a)) :
      ((truncation 2).obj D.obj).HomotopyCategory) ≅ mk (j.hom.app _ (l a)))
    (τ : ∀ c, (mk (R.hom.app _ (j.hom.app _ c)) :
      ((truncation 2).obj B.obj).HomotopyCategory) ≅ mk (i.hom.app _ (r c)))
    (hl : ∀ a, IsIso ((HoCat.functor L).map ((toHo.map u₀).app (mk a)) ≫
      (HoCat.functor L).map ((HoCat.functor R).map (σ a).hom) ≫ (toHo.map c₀).app (mk (l a))))
    (hr : ∀ c, IsIso ((toHo.map u₀).app (mk (r c)) ≫
      (HoCat.functor R).map ((HoCat.functor L).map (τ c).inv) ≫
        (HoCat.functor R).map ((toHo.map c₀).app (mk c)))) :
    Nonempty (InfinityCat.Adjunction L R) := by
  obtain ⟨u, hu⟩ := (whiskerLeft_bijective_of_isLocalizationAt hi (𝟙 B) (L ≫ R)).2
    (eqToHom (Category.comp_id i) ≫ u₀)
  obtain ⟨c, hc⟩ := (whiskerLeft_bijective_of_isLocalizationAt hj (R ≫ L) (𝟙 D)).2
    (c₀ ≫ eqToHom (Category.comp_id j).symm)
  replace hu : Bicategory.whiskerLeft i u = eqToHom (Category.comp_id i) ≫ u₀ := hu
  replace hc : Bicategory.whiskerLeft j c = c₀ ≫ eqToHom (Category.comp_id j).symm := hc
  have hu' : ∀ a, (toHo.map u).app (mk (i.hom.app _ a)) = (toHo.map u₀).app (mk a) := fun a =>
    (toHo_whiskerLeft_app i u a).symm.trans ((congrArg (fun m => (toHo.map m).app _) hu).trans
      ((toHo_comp_app _ _ _).trans
        ((congrArg (· ≫ _) (toHo_eqToHom_app _ _)).trans (Category.id_comp _))))
  have hc' : ∀ a, (toHo.map c).app (mk (j.hom.app _ a)) = (toHo.map c₀).app (mk a) := fun a =>
    (toHo_whiskerLeft_app j c a).symm.trans ((congrArg (fun m => (toHo.map m).app _) hc).trans
      ((toHo_comp_app _ _ _).trans
        ((congrArg (_ ≫ ·) (toHo_eqToHom_app _ _)).trans (Category.comp_id _))))
  have hl' : IsIso (Bicategory.leftZigzag u c) := by
    refine isIso_of_isLocalizationAt hi _ fun a => ?_
    have nat := (toHo.map c).naturality (σ a).hom
    have e : (toHo.map c).app (mk (L.hom.app _ (i.hom.app _ a))) =
        (HoCat.functor L).map ((HoCat.functor R).map (σ a).hom) ≫
          (toHo.map c₀).app (mk (l a)) ≫ (σ a).inv :=
      ((Iso.eq_comp_inv (σ a)).2
        ((congrArg (_ ≫ ·) (toHo_id_map (σ a).hom).symm).trans nat.symm)).trans ((congrArg (· ≫ (σ a).inv)
        (congrArg₂ (· ≫ ·) (functor_comp_map R L _) (hc' (l a)))).trans (Category.assoc _ _ _))
    refine (Iff.of_eq (congrArg (fun m => IsIso m) ((toHo_leftZigzag_app u c _).trans
      (congrArg₂ (· ≫ ·) (congrArg (HoCat.functor L).map (hu' a)) e)))).mpr ?_
    exact isIso_comp_comp_comp (Iso.isIso_inv (σ a)) (hl a)
  have hr' : IsIso (Bicategory.rightZigzag u c) := by
    refine isIso_of_isLocalizationAt hj _ fun a => ?_
    have nat := (toHo.map u).naturality (τ a).inv
    have e : (toHo.map u).app (mk (R.hom.app _ (j.hom.app _ a))) =
        (τ a).hom ≫ (toHo.map u₀).app (mk (r a)) ≫
          (HoCat.functor R).map ((HoCat.functor L).map (τ a).inv) :=
      ((Iso.inv_comp_eq (τ a)).1
        ((congrArg (· ≫ _) (toHo_id_map (τ a).inv).symm).trans nat)).trans (congrArg ((τ a).hom ≫ ·)
        (congrArg₂ (· ≫ ·) (hu' (r a)) (functor_comp_map L R _)))
    refine (Iff.of_eq (congrArg (fun m => IsIso m) ((toHo_rightZigzag_app u c _).trans
      (congrArg₂ (· ≫ ·) e (congrArg (HoCat.functor R).map (hc' a)))))).mpr ?_
    exact isIso_comp_comp_comp' (Iso.isIso_hom (τ a)) (hr a)
  obtain ⟨adj, -⟩ := FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag u c
  exact (Adjunction.nonempty_iff_bicategory L R).2 ⟨adj⟩

end InfinityCat.TwoCells
