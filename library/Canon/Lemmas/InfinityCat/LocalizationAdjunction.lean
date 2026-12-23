import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.LocalizationTwoCells

/-!
# Adjunctions of localisations of categories

A functor to a localisation of the nerve of a category `A` gives an ordinary functor from `A` to
the homotopy category.  A natural transformation between two such composites is *realised* if it
is given by a 2-cell; transformations of functors of categories are, and so are composites and
inverses, hence every zigzag whose backward arrows are inverted.  Two functors `l : A ⥤ B` and
`r : B ⥤ A` that descend to the localisations are adjoint there as soon as a realised unit and
counit have invertible triangle composites in the homotopy categories.

## Main results

* `InfinityCat.localFunctor`: the functor to the homotopy category.
* `InfinityCat.IsRealised.map`, `InfinityCat.IsRealised.comp`, `InfinityCat.IsRealised.inv`.
* `InfinityCat.exists_adjunction_of_realised`: the adjunction, with the functors it is between.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- The vertex of the nerve of an object. -/
def qcatVertex (a : A) : (nerveQCat A).obj _⦋0⦌ :=
  nerveEquiv.symm a

/-- Every vertex of the nerve is that of an object. -/
theorem qcatVertex_surjective : Function.Surjective (qcatVertex (A := A)) :=
  nerveEquiv.symm.surjective

/-- The 2-cell between nerves of functors given by a natural transformation. -/
def nerveTwoCell {F G : A ⥤ B} (η : F ⟶ G) : nerveQCatMap F ⟶ nerveQCatMap G :=
  twoCell (nerveHomotopy η) (ι₀_nerveHomotopy η) (ι₁_nerveHomotopy η)

/-- The components of the 2-cell of a natural transformation. -/
theorem toHo_nerveTwoCell_app {F G : A ⥤ B} (η : F ⟶ G) (k : (nerveQCat A).obj _⦋0⦌) :
    (toHo.map (nerveTwoCell η)).app (Truncated.HomotopyCategory.mk k) =
      HoCat.component (f := nerveQCatMap F) (g := nerveQCatMap G) (nerveHomotopy η)
        (ι₀_nerveHomotopy η) (ι₁_nerveHomotopy η) k :=
  toHo_twoCell_app (f := nerveQCatMap F) (g := nerveQCatMap G) (nerveHomotopy η)
    (ι₀_nerveHomotopy η) (ι₁_nerveHomotopy η) k

/-- The image of the vertex of an object is the vertex of the image. -/
theorem nerveQCatMap_app_qcatVertex (F : A ⥤ B) (a : A) :
    (nerveQCatMap F).hom.app _ (qcatVertex a) = qcatVertex (F.obj a) :=
  ComposableArrows.ext₀ rfl

/-- The functor to the homotopy category of a target of the nerve. -/
def localFunctor {E : SSet.QCat.{max u v}} (i : nerveQCat A ⟶ E) :
    A ⥤ ((truncation 2).obj E.obj).HomotopyCategory where
  obj a := Truncated.HomotopyCategory.mk (i.hom.app _ (qcatVertex a))
  map f := Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map i.hom).toTruncated
  map_id a := by
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj E.obj) _)
    refine congrArg Truncated.HomotopyCategory.homMk ?_
    exact congrArg Edge.toTruncated ((congrArg (Edge.map · i.hom) (nerve.edgeMk_id a)).trans
      (Edge.map_id _ i.hom))
  map_comp f g :=
    haveI := E.property
    (Truncated.HomotopyCategory.homMk_comp_homMk
      (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map i.hom).toTruncated).symm

/-- An inverted arrow is invertible in the homotopy category. -/
theorem isIso_localFunctor_map {E : SSet.QCat.{max u v}} (i : nerveQCat A ⟶ E) {a b : A}
    (f : a ⟶ b) (h : E.obj.IsInvertibleEdge (i.hom.app _ (nerve.edgeMk f).edge)) :
    IsIso ((localFunctor i).map f) := by
  have := E.property
  exact (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map i.hom)).1 h

/-- The value of the functor to the homotopy category at an image, read on vertices. -/
theorem mk_app_nerveQCatMap {E : SSet.QCat.{max u v}} (i : nerveQCat B ⟶ E) (F : A ⥤ B) (a : A) :
    (toHo.obj (nerveQCatMap F ≫ i)).obj (Truncated.HomotopyCategory.mk (qcatVertex a)) =
      (localFunctor i).obj (F.obj a) :=
  congrArg (fun z => (HoCat.functor i).obj (Truncated.HomotopyCategory.mk z))
    (nerveQCatMap_app_qcatVertex F a)

/-- A natural transformation between composites to the homotopy category is *realised* if it is
given by a 2-cell. -/
def IsRealised {E : SSet.QCat.{max u v}} (i : nerveQCat A ⟶ E) {F G : A ⥤ A}
    (θ : F ⋙ localFunctor i ⟶ G ⋙ localFunctor i) : Prop :=
  ∃ m : nerveQCatMap F ≫ i ⟶ nerveQCatMap G ≫ i, ∀ a,
    (toHo.map m).app (Truncated.HomotopyCategory.mk (qcatVertex a)) =
      eqToHom (mk_app_nerveQCatMap i F a) ≫ θ.app a ≫ eqToHom (mk_app_nerveQCatMap i G a).symm

/-- Transformations of functors of categories are realised. -/
theorem IsRealised.map {E : SSet.QCat.{max u v}} (i : nerveQCat A ⟶ E) {F G : A ⥤ A}
    (η : F ⟶ G) : IsRealised i (Functor.whiskerRight η (localFunctor i)) := by
  have := E.property
  refine ⟨Bicategory.whiskerRight (nerveTwoCell η) i, fun a => ?_⟩
  refine (toHo_whiskerRight_app (nerveTwoCell η) i (qcatVertex a)).trans
    ((congrArg (HoCat.functor i).map (toHo_nerveTwoCell_app η (qcatVertex a))).trans ?_)
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  exact (eqToHom_homMk_eqToHom _ _
    (congrArg (fun z => i.hom.app _ z) (component_nerveHomotopy η a)).symm _ _).symm

/-- Composites of realised transformations are realised. -/
theorem IsRealised.comp {E : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ E} {F G H : A ⥤ A}
    {θ : F ⋙ localFunctor i ⟶ G ⋙ localFunctor i}
    {θ' : G ⋙ localFunctor i ⟶ H ⋙ localFunctor i} (h : IsRealised i θ) (h' : IsRealised i θ') :
    IsRealised i (θ ≫ θ') := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  exact ⟨m ≫ m', fun a => ((toHo_comp_app m m' _).trans
    (congrArg₂ (· ≫ ·) (hm a) (hm' a))).trans (by simp)⟩

/-- Inverses of realised transformations are realised. -/
theorem IsRealised.inv {E : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ E} {F G : A ⥤ A}
    {θ : F ⋙ localFunctor i ⟶ G ⋙ localFunctor i} [IsIso θ] (h : IsRealised i θ) :
    IsRealised i (CategoryTheory.inv θ) := by
  obtain ⟨m, hm⟩ := h
  have : IsIso m := (isIso_iff_forall_app m).2 fun k => by
    obtain ⟨a, rfl⟩ := qcatVertex_surjective k
    exact (Iff.of_eq (congrArg (fun z => IsIso z) (hm a))).mpr inferInstance
  refine ⟨@CategoryTheory.inv _ _ _ _ m ‹IsIso m›, fun a => ?_⟩
  let n := (toHo.map (@CategoryTheory.inv _ _ _ _ m ‹IsIso m›)).app
    (Truncated.HomotopyCategory.mk (qcatVertex a))
  have key : (eqToHom (mk_app_nerveQCatMap i F a) ≫ θ.app a ≫
      eqToHom (mk_app_nerveQCatMap i G a).symm) ≫ n = 𝟙 _ :=
    ((congrArg (· ≫ n) (hm a)).symm.trans (toHo_comp_app m _ _).symm).trans
      (((congrArg (fun z => (toHo.map z).app _) (@IsIso.hom_inv_id _ _ _ _ m ‹IsIso m›))).trans
        (congrArg (fun z : toHo.obj (nerveQCatMap F ≫ i) ⟶ toHo.obj (nerveQCatMap F ≫ i) =>
          z.app (Truncated.HomotopyCategory.mk (qcatVertex a))) (toHo.map_id _)))
  change n = _
  rw [← cancel_epi (eqToHom (mk_app_nerveQCatMap i F a) ≫ θ.app a ≫
    eqToHom (mk_app_nerveQCatMap i G a).symm), key]
  simp

section

variable {V W : Type*} [Category V] [Category W] (L : V ⥤ W) (R : W ⥤ V)

/-- The first triangle composite reduces to its middle part. -/
theorem isIso_left_composite {x₀ x₂ : V} {y y' z₂ z₄ : W} {b : x₀ ⟶ x₂}
    {t : R.obj y ≅ x₂} {s : y' ≅ y} {s' : L.obj x₂ ≅ z₂} {γ : z₂ ⟶ z₄}
    {u : x₀ ⟶ R.obj y'} {c : L.obj (R.obj y) ⟶ z₄}
    (hu : u = b ≫ t.inv ≫ R.map s.inv) (hc : c = L.map t.hom ≫ s'.hom ≫ γ)
    (h : IsIso (L.map b ≫ s'.hom ≫ γ)) :
    IsIso (L.map u ≫ L.map (R.map s.hom) ≫ c) := by
  subst hu hc
  simp only [Functor.map_comp, Category.assoc]
  rw [← L.map_comp_assoc (R.map s.inv), ← R.map_comp, s.inv_hom_id, R.map_id, L.map_id,
    Category.id_comp, ← L.map_comp_assoc t.inv, t.inv_hom_id, L.map_id, Category.id_comp]
  exact h

/-- The second triangle composite reduces to its middle part. -/
theorem isIso_right_composite {x₀ x₂ x₃ w : V} {y z₂ : W} {b : x₀ ⟶ x₂}
    {t : R.obj y ≅ x₂} {s' : L.obj x₃ ≅ y} {t' : w ≅ x₃} {γ : y ⟶ z₂}
    {u : x₀ ⟶ R.obj (L.obj x₃)} {c : L.obj w ⟶ z₂}
    (hu : u = b ≫ t.inv ≫ R.map s'.inv) (hc : c = L.map t'.hom ≫ s'.hom ≫ γ)
    (h : IsIso (b ≫ t.inv ≫ R.map γ)) :
    IsIso (u ≫ R.map (L.map t'.inv) ≫ R.map c) := by
  subst hu hc
  simp only [Functor.map_comp, Category.assoc]
  rw [← R.map_comp_assoc (L.map t'.inv), ← L.map_comp, t'.inv_hom_id, L.map_id, R.map_id,
    Category.id_comp, ← R.map_comp_assoc s'.inv, s'.inv_hom_id, R.map_id, Category.id_comp]
  exact h

end

/-- The components of a composite of five 2-cells. -/
theorem toHo_comp₅_app {X Y : SSet.QCat.{w}} {f₀ f₁ f₂ f₃ f₄ f₅ : X ⟶ Y} (a : f₀ ⟶ f₁)
    (b : f₁ ⟶ f₂) (c : f₂ ⟶ f₃) (d : f₃ ⟶ f₄) (e : f₄ ⟶ f₅) (Z) :
    (toHo.map (a ≫ b ≫ c ≫ d ≫ e)).app Z = (toHo.map a).app Z ≫ (toHo.map b).app Z ≫
      (toHo.map c).app Z ≫ (toHo.map d).app Z ≫ (toHo.map e).app Z := by
  rw [toHo_comp_app, toHo_comp_app, toHo_comp_app, toHo_comp_app]

/-- Identities drop out of a composite of five morphisms. -/
theorem comp₅_eq_of_id {V : Type*} [Category V] {x y z : V} {a : x ⟶ x} {p : x ⟶ y} {c : y ⟶ y}
    {q : y ⟶ z} {e : z ⟶ z} (ha : a = 𝟙 x) (hc : c = 𝟙 y) (he : e = 𝟙 z) {p' : x ⟶ y}
    {q' : y ⟶ z} (hp : p = p') (hq : q = q') : a ≫ p ≫ c ≫ q ≫ e = p' ≫ q' := by
  subst ha hc he hp hq
  simp

section

open Truncated.HomotopyCategory

variable {NA NB LA LB : SSet.QCat.{w}} {i : NA ⟶ LA} {j : NB ⟶ LB} (nl : NA ⟶ NB) (nr : NB ⟶ NA)
  {L' : LA ⟶ LB} {R' : LB ⟶ LA} (sσ : i ≫ L' ≅ nl ≫ j) (sτ : j ≫ R' ≅ nr ≫ i)

/-- The components of the comparison at the end of the unit zigzag. -/
theorem unitComparison_app (k : NA.obj _⦋0⦌) :
    (toHo.map ((Bicategory.associator nl nr i).hom ≫ Bicategory.whiskerLeft nl sτ.inv ≫
      (Bicategory.associator nl j R').inv ≫ Bicategory.whiskerRight sσ.inv R' ≫
      (Bicategory.associator i L' R').hom)).app (mk k) =
    (toHo.map sτ.inv).app (mk (nl.hom.app _ k)) ≫
      (HoCat.functor R').map ((toHo.map sσ.inv).app (mk k)) :=
  (toHo_comp₅_app (Bicategory.associator nl nr i).hom (Bicategory.whiskerLeft nl sτ.inv)
    (Bicategory.associator nl j R').inv (Bicategory.whiskerRight sσ.inv R')
    (Bicategory.associator i L' R').hom (mk k)).trans
  (comp₅_eq_of_id (toHo_associator_app nl nr i (mk k)).1 (toHo_associator_app nl j R' (mk k)).2
    (toHo_associator_app i L' R' (mk k)).1 (toHo_whiskerLeft_app nl sτ.inv k)
    (toHo_whiskerRight_app sσ.inv R' k))

/-- The components of the comparison at the start of the counit zigzag. -/
theorem counitComparison_app (k : NB.obj _⦋0⦌) :
    (toHo.map ((Bicategory.associator j R' L').inv ≫ Bicategory.whiskerRight sτ.hom L' ≫
      (Bicategory.associator nr i L').hom ≫ Bicategory.whiskerLeft nr sσ.hom ≫
      (Bicategory.associator nr nl j).inv)).app (mk k) =
    (HoCat.functor L').map ((toHo.map sτ.hom).app (mk k)) ≫
      (toHo.map sσ.hom).app (mk (nr.hom.app _ k)) :=
  (toHo_comp₅_app (Bicategory.associator j R' L').inv (Bicategory.whiskerRight sτ.hom L')
    (Bicategory.associator nr i L').hom (Bicategory.whiskerLeft nr sσ.hom)
    (Bicategory.associator nr nl j).inv (mk k)).trans
  (comp₅_eq_of_id (toHo_associator_app j R' L' (mk k)).2 (toHo_associator_app nr i L' (mk k)).1
    (toHo_associator_app nr nl j (mk k)).2 (toHo_whiskerRight_app sτ.hom L' k)
    (toHo_whiskerLeft_app nr sσ.hom k))

end

open Truncated.HomotopyCategory in
/-- **Adjunctions from comparisons on the sources.**  The data are functors on the sources with
their squares to functors of the localisations and the 2-cells of a unit and a counit. -/
theorem exists_adjunction_of_squares {NA NB LA LB : SSet.QCat.{w}} {i : NA ⟶ LA} {j : NB ⟶ LB}
    {S : NA.obj _⦋1⦌ → Prop} {T : NB.obj _⦋1⦌ → Prop}
    (hi : IsLocalizationAt S i.hom) (hj : IsLocalizationAt T j.hom) {nl : NA ⟶ NB} {nr : NB ⟶ NA}
    {L' : LA ⟶ LB} {R' : LB ⟶ LA} (sσ : i ≫ L' ≅ nl ≫ j) (sτ : j ≫ R' ≅ nr ≫ i)
    (mu : 𝟙 NA ≫ i ⟶ (nl ≫ nr) ≫ i) (mc : (nr ≫ nl) ≫ j ⟶ 𝟙 NB ≫ j)
    (hl : ∀ k, IsIso ((HoCat.functor L').map ((toHo.map mu).app (mk k)) ≫
      (toHo.map sσ.hom).app (mk (nr.hom.app _ (nl.hom.app _ k))) ≫
        (toHo.map mc).app (mk (nl.hom.app _ k))))
    (hr : ∀ k, IsIso ((toHo.map mu).app (mk (nr.hom.app _ k)) ≫
      (toHo.map sτ.inv).app (mk (nl.hom.app _ (nr.hom.app _ k))) ≫
        (HoCat.functor R').map ((toHo.map mc).app (mk k)))) :
    Nonempty (InfinityCat.Adjunction L' R') := by
  let ν : (nl ≫ nr) ≫ i ⟶ i ≫ L' ≫ R' :=
    (Bicategory.associator nl nr i).hom ≫ Bicategory.whiskerLeft nl sτ.inv ≫
      (Bicategory.associator nl j R').inv ≫ Bicategory.whiskerRight sσ.inv R' ≫
      (Bicategory.associator i L' R').hom
  let μ : j ≫ R' ≫ L' ⟶ (nr ≫ nl) ≫ j :=
    (Bicategory.associator j R' L').inv ≫ Bicategory.whiskerRight sτ.hom L' ≫
      (Bicategory.associator nr i L').hom ≫ Bicategory.whiskerLeft nr sσ.hom ≫
      (Bicategory.associator nr nl j).inv
  let u₀ : i ⟶ i ≫ L' ≫ R' := eqToHom (Category.id_comp i).symm ≫ mu ≫ ν
  let c₀ : j ≫ R' ≫ L' ⟶ j := μ ≫ mc ≫ eqToHom (Category.id_comp j)
  let σ' := fun k => ((toHo.mapIso sσ).app (mk k))
  let τ' := fun k => ((toHo.mapIso sτ).app (mk k))
  have hu : ∀ k, (toHo.map u₀).app (mk k) = (toHo.map mu).app (mk k) ≫
      (τ' (nl.hom.app _ k)).inv ≫ (HoCat.functor R').map (σ' k).inv := fun k =>
    ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
      (toHo_eqToHom_app (Category.id_comp i).symm (mk k))
      ((toHo_comp_app mu ν _).trans
        (congrArg ((toHo.map mu).app (mk k) ≫ ·) (unitComparison_app nl nr sσ sτ k))))).trans
      (Category.id_comp _)
  have hc : ∀ k, (toHo.map c₀).app (mk k) = (HoCat.functor L').map (τ' k).hom ≫
      (σ' (nr.hom.app _ k)).hom ≫ (toHo.map mc).app (mk k) := fun k =>
    ((toHo_comp_app μ _ _).trans (congrArg₂ (· ≫ ·) (counitComparison_app nl nr sσ sτ k)
      ((toHo_comp_app mc _ _).trans ((congrArg ((toHo.map mc).app (mk k) ≫ ·)
        (toHo_eqToHom_app (Category.id_comp j) (mk k))).trans (Category.comp_id _))))).trans
      (Category.assoc _ _ _)
  refine exists_adjunction_of_isLocalizationAt hi hj u₀ c₀ (nl.hom.app _)
    (nr.hom.app _) σ' τ' (fun k => ?_) (fun k => ?_)
  · exact isIso_left_composite (HoCat.functor L') (HoCat.functor R')
      (y := (toHo.obj (nl ≫ j)).obj (mk k))
      (t := τ' (nl.hom.app _ k)) (s := σ' k) (s' := σ' (nr.hom.app _ (nl.hom.app _ k)))
      (b := (toHo.map mu).app (mk k)) (γ := (toHo.map mc).app (mk (nl.hom.app _ k)))
      (hu k) (hc (nl.hom.app _ k)) (hl k)
  · exact isIso_right_composite (HoCat.functor L') (HoCat.functor R')
      (y := (toHo.obj (nl ≫ j)).obj (mk (nr.hom.app _ k)))
      (x₃ := (toHo.obj (nr ≫ i)).obj (mk k))
      (t := τ' (nl.hom.app _ (nr.hom.app _ k))) (s' := σ' (nr.hom.app _ k)) (t' := τ' k)
      (b := (toHo.map mu).app (mk (nr.hom.app _ k))) (γ := (toHo.map mc).app (mk k))
      (hu (nr.hom.app _ k)) (hc k) (hr k)

/-- A naturality square read between equal objects. -/
theorem square_read {W : Type*} [Category W] {x y x' y' p q : W} {f f' : x ⟶ y} {g : x' ⟶ y'}
    {g' : p ⟶ q} (σ : x ⟶ x') (σ' : y ⟶ y') (e : x' = p) (e' : y' = q) (hf : f = f')
    (hg : g = eqToHom e ≫ g' ≫ eqToHom e'.symm) (key : f ≫ σ' = σ ≫ g) :
    f' ≫ σ' ≫ eqToHom e' = (σ ≫ eqToHom e) ≫ g' := by
  subst e e' hf hg
  simpa using key

/-- The first triangle composite read at equal vertices. -/
theorem isIso_left_read {V W : Type*} [Category V] [Category W] (L : V ⥤ W) {ι ι' : Type*}
    {u : ι → V} {g : ι → W} {g' : ι' → W} (ρ : ι' → ι) (z : ∀ b, L.obj (u b) ⟶ g b)
    (z' : ∀ c, g (ρ c) ⟶ g' c) {k k' : ι'} (w₁ : k = k') {j' : ι} (w₂ : ρ k' = j') {p q : V}
    {m : p ⟶ u (ρ k)} {e₁ : p = q} {θ : q ⟶ u j'} {e₂ : u j' = u (ρ k)}
    (hm : m = eqToHom e₁ ≫ θ ≫ eqToHom e₂) {x y : W} {θ' : x ⟶ y} {e₃ : g (ρ k') = x}
    {e₄ : y = g' k'} (hm' : z' k' = eqToHom e₃ ≫ θ' ≫ eqToHom e₄) {e₅ : g j' = x}
    {s : L.obj (u j') ⟶ x} (hs : s = z j' ≫ eqToHom e₅) (h : IsIso (L.map θ ≫ s ≫ θ')) :
    IsIso (L.map m ≫ z (ρ k) ≫ z' k) := by
  subst w₁ w₂ e₁ hm hs e₃ e₄
  simpa [hm'] using h

/-- The second triangle composite read at equal vertices. -/
theorem isIso_right_read {V W : Type*} [Category V] [Category W] (R : W ⥤ V) {ι ι' : Type*}
    {u : ι → V} {u' : ι' → V} {g : ι → W} (ρ : ι' → ι) (z : ∀ b, u b ⟶ R.obj (g b))
    (z' : ∀ c, u' c ⟶ u (ρ c)) {k k' : ι'} (w₁ : k = k') {j' : ι} (w₂ : ρ k' = j') {p x : V}
    {θ : p ⟶ x} {e₁ : u' k' = p} {e₂ : x = u (ρ k')}
    (hm' : z' k' = eqToHom e₁ ≫ θ ≫ eqToHom e₂) {y y' : W} {θ' : g j' ⟶ y}
    {m : g (ρ k) ⟶ y'} {e₃ : g (ρ k) = g j'} {e₄ : y = y'}
    (hm : m = eqToHom e₃ ≫ θ' ≫ eqToHom e₄) {e₅ : x = u j'} {s : x ⟶ R.obj (g j')}
    (hs : s = eqToHom e₅ ≫ z j') (h : IsIso (θ ≫ s ≫ R.map θ')) :
    IsIso (z' k ≫ z (ρ k) ≫ R.map m) := by
  subst w₁ w₂ e₄ hm hs e₁ e₂
  simpa [hm'] using h

/-- An extension of a functor of categories to targets of the nerves, on homotopy categories. -/
def squareIso {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA} {j : nerveQCat B ⟶ LB}
    {l : A ⥤ B} {L : LA ⟶ LB} (sσ : i ≫ L ≅ nerveQCatMap l ≫ j) :
    localFunctor i ⋙ HoCat.functor L ≅ l ⋙ localFunctor j :=
  NatIso.ofComponents
    (fun a => (toHo.mapIso sσ).app (Truncated.HomotopyCategory.mk (qcatVertex a)) ≪≫
      eqToIso (mk_app_nerveQCatMap j l a)) fun {a b} f => by
    have := LA.property
    have := LB.property
    have key := (toHo.map sσ.hom).naturality
      (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)
    have h₁ : ((toHo.obj (i ≫ L)).map
        (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)) =
        (HoCat.functor L).map ((localFunctor i).map f) :=
      (functor_comp_map i L _).trans
        (congrArg (HoCat.functor L).map (Truncated.mapHomotopyCategory_homMk _ _))
    have h₂ : ((toHo.obj (nerveQCatMap l ≫ j)).map
        (Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)) =
        eqToHom (mk_app_nerveQCatMap j l a) ≫ (localFunctor j).map (l.map f) ≫
          eqToHom (mk_app_nerveQCatMap j l b).symm :=
      ((Truncated.mapHomotopyCategory_homMk _ _).trans
        (eqToHom_homMk_eqToHom _ _ (congrArg (fun z => j.hom.app _ z)
          (show (nerve.edgeMk (l.map f)).edge = (nerveMap l).app _ (nerve.edgeMk f).edge from
            ComposableArrows.ext₁ rfl rfl
              ((Category.id_comp _).trans (Category.comp_id _)).symm)) _ _).symm)
    exact square_read _ _ (mk_app_nerveQCatMap j l a) (mk_app_nerveQCatMap j l b) h₁ h₂ key

open CobordismGeneral.Localisation in
/-- **Adjunctions of localisations.**  Two functors of relative categories with a realised unit
and counit whose triangle composites are invertible, whatever the extensions to the homotopy
categories, induce adjoint functors of the localisations. -/
theorem exists_adjunction_of_realised {S : MorphismProperty A} {T : MorphismProperty B}
    {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA} {j : nerveQCat B ⟶ LB}
    (hi : IsLocalizationAt (nerveEdges S) i.hom) (hj : IsLocalizationAt (nerveEdges T) j.hom)
    (l : A ⥤ B) (r : B ⥤ A)
    (hlS : ∀ ⦃x y : A⦄ (f : x ⟶ y), S f →
      LB.obj.IsInvertibleEdge (j.hom.app _ (nerve.edgeMk (l.map f)).edge))
    (hrT : ∀ ⦃x y : B⦄ (f : x ⟶ y), T f →
      LA.obj.IsInvertibleEdge (i.hom.app _ (nerve.edgeMk (r.map f)).edge))
    {θu : 𝟭 A ⋙ localFunctor i ⟶ (l ⋙ r) ⋙ localFunctor i} (hθu : IsRealised i θu)
    {θc : (r ⋙ l) ⋙ localFunctor j ⟶ 𝟭 B ⋙ localFunctor j} (hθc : IsRealised j θc)
    (hl : ∀ (Λ : ((truncation 2).obj LA.obj).HomotopyCategory ⥤
        ((truncation 2).obj LB.obj).HomotopyCategory)
      (s : localFunctor i ⋙ Λ ≅ l ⋙ localFunctor j) (a : A),
      IsIso (Λ.map (θu.app a) ≫ s.hom.app (r.obj (l.obj a)) ≫ θc.app (l.obj a)))
    (hr : ∀ (Λ : ((truncation 2).obj LB.obj).HomotopyCategory ⥤
        ((truncation 2).obj LA.obj).HomotopyCategory)
      (t : localFunctor j ⋙ Λ ≅ r ⋙ localFunctor i) (b : B),
      IsIso (θu.app (r.obj b) ≫ t.inv.app (l.obj (r.obj b)) ≫ Λ.map (θc.app b))) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap l ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap r ≫ i.hom) ∧
          Nonempty (InfinityCat.Adjunction L R) := by
  have := LA.property
  have := LB.property
  obtain ⟨L, hL⟩ := exists_extension hi LB.property (nerveMap l ≫ j.hom) fun e he => by
    refine (congrArg (fun z => LB.obj.IsInvertibleEdge (j.hom.app _ z)) ?_).mp (hlS _ he)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨R, hR⟩ := exists_extension hj LA.property (nerveMap r ≫ i.hom) fun e he => by
    refine (congrArg (fun z => LA.obj.IsInvertibleEdge (i.hom.app _ z)) ?_).mp (hrT _ he)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let L' : LA ⟶ LB := ObjectProperty.homMk L
  let R' : LB ⟶ LA := ObjectProperty.homMk R
  have eL := areNaturallyEquivalent_of_natEquiv hL
  have eR := areNaturallyEquivalent_of_natEquiv hR
  refine ⟨L', R', eL, eR, ?_⟩
  obtain ⟨sσ⟩ := nonempty_iso_of_areNaturallyEquivalent (f := i ≫ L') (g := nerveQCatMap l ≫ j) eL
  obtain ⟨sτ⟩ := nonempty_iso_of_areNaturallyEquivalent (f := j ≫ R') (g := nerveQCatMap r ≫ i) eR
  obtain ⟨mu, hmu⟩ := hθu
  obtain ⟨mc, hmc⟩ := hθc
  refine exists_adjunction_of_squares (nl := nerveQCatMap l) (nr := nerveQCatMap r)
    hi hj sσ sτ mu mc (fun k => ?_) (fun k => ?_)
  · obtain ⟨a, rfl⟩ := qcatVertex_surjective k
    exact isIso_left_read (HoCat.functor L') (fun c => (nerveQCatMap r).hom.app _ c)
      (u := fun c => (HoCat.functor i).obj (Truncated.HomotopyCategory.mk c))
      (g := fun c => (toHo.obj (nerveQCatMap l ≫ j)).obj (Truncated.HomotopyCategory.mk c))
      (g' := fun c => (toHo.obj (nerveQCatMap (𝟭 B) ≫ j)).obj (Truncated.HomotopyCategory.mk c))
      (e₅ := mk_app_nerveQCatMap j l (r.obj (l.obj a)))
      (fun c => (toHo.map sσ.hom).app (Truncated.HomotopyCategory.mk c))
      (fun c => (toHo.map mc).app (Truncated.HomotopyCategory.mk c))
      (nerveQCatMap_app_qcatVertex l a) (nerveQCatMap_app_qcatVertex r (l.obj a))
      (hmu a) (hmc (l.obj a)) rfl (hl (HoCat.functor L') (squareIso sσ) a)
  · obtain ⟨b, rfl⟩ := qcatVertex_surjective k
    exact isIso_right_read (HoCat.functor R') (fun c => (nerveQCatMap l).hom.app _ c)
      (u := fun c => (toHo.obj (nerveQCatMap r ≫ i)).obj (Truncated.HomotopyCategory.mk c))
      (u' := fun c => (toHo.obj (nerveQCatMap (𝟭 A) ≫ i)).obj (Truncated.HomotopyCategory.mk c))
      (g := fun c => (HoCat.functor j).obj (Truncated.HomotopyCategory.mk c))
      (e₅ := (mk_app_nerveQCatMap i r (l.obj (r.obj b))).symm)
      (fun c => (toHo.map sτ.inv).app (Truncated.HomotopyCategory.mk c))
      (fun c => (toHo.map mu).app (Truncated.HomotopyCategory.mk c))
      (nerveQCatMap_app_qcatVertex r b) (nerveQCatMap_app_qcatVertex l (r.obj b))
      (hmu (r.obj b)) (hmc b) rfl (hr (HoCat.functor R') (squareIso sτ) b)

end InfinityCat
