import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Reflection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centred
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Classes
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Contractible
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Contraction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OverMaps
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# Coherent sections of multifusion 2-categories

The coherent sections of a diagram of multifusion 2-categories and weak equivalences over a
contractible category form a multifusion 2-category.

## Main definitions

* `centredSections hP F`: the multifusion 2-category of coherent sections;
* `sections θ hθ`: coherent sections as sections of the diagrams on contractible categories.
-/

universe v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open MultifusionClassification ShortProofs.WeakEquivalence

/-- A linear Gray monoid with an equivalence to a multifusion 2-category is multifusion. -/
theorem isMultifusion_of_isEquivalence {k : Type v} [Field k]
    {C C' : LinearGrayCat.{v, u} k (Fin 1)} (Φ : C' ⟶ C) (hΦ : (Φ.fn 0 0).IsEquivalence)
    (h : C.IsMultifusion) : C'.IsMultifusion where
  isFiniteSemisimpleTwoCategory := by
    let F := toPseudofunctor (Φ.fn 0 0)
    have h₁ (x y) : (F.mapFunctor x y).Additive := ((Φ.fn 0 0).linear x y).1
    have h₂ (x y) : (F.mapFunctor x y).Linear k := ((Φ.fn 0 0).linear x y).2
    exact ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence F hΦ.1 hΦ.2
      h.isFiniteSemisimpleTwoCategory
  hasDuals {i j} x := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have hΦ' (i j) (x y : C'.hom i j) : ((Φ.fn i j).map x y).IsEquivalence := by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact hΦ.1 x y
    obtain ⟨⟨y, hy⟩, z, hz⟩ := h.hasDuals (Φ.obj 0 0 x)
    obtain ⟨y', ⟨e⟩⟩ := hΦ.2 y
    obtain ⟨z', ⟨e'⟩⟩ := hΦ.2 z
    let := monoidalClasses C 0
    obtain ⟨p⟩ := (isDualPair_iff C).1 hy
    obtain ⟨p'⟩ := (isDualPair_iff C).1 hz
    exact ⟨⟨y', isDualPair_of_map Φ hΦ' ((isDualPair_iff C).2
        ⟨exactPairingCongrRight (StatementNotions.HomotopyOneCategory.isoOfEquivalence e)⟩)⟩,
      z', isDualPair_of_map Φ hΦ' ((isDualPair_iff C).2
        ⟨exactPairingCongrLeft (StatementNotions.HomotopyOneCategory.isoOfEquivalence e')⟩)⟩

/-- An equivalence of linear Gray monoids is a weak equivalence. -/
theorem isWeakEquivalence_of_isEquivalence {k : Type v} [Field k]
    {C C' : LinearGrayCat.{v, u} k (Fin 1)} (Φ : C' ⟶ C) (hΦ : (Φ.fn 0 0).IsEquivalence) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ where
  isEquivalence i j x y := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hΦ.1 x y
  generates i j y := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨x, ⟨e⟩⟩ := hΦ.2 y
    exact ⟨1, fun _ => x, fun _ => e.inv, fun _ => e.hom, fun _ => e.counit.inv,
      fun _ => e.counit.hom, (Fin.sum_univ_one _).trans e.counit.inv_hom_id⟩

variable {k : Type u} [Field k] {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

variable (k E) in
/-- Multifusion 2-categories over `E` without their properties. -/
def underlyingCentral : Centred k E ⥤ CentralCat.{u, u} k (Fin 1) E where
  obj X := X.toCentralCat
  map Φ := Φ.1

variable {P Q R : Type u} [SmallCategory P] [SmallCategory Q] [SmallCategory R]

/-- A category that is contractible by natural transformations is connected. -/
theorem finite_connectedComponents (hP : Contracts P) : Finite (ConnectedComponents P) := by
  obtain ⟨r, h⟩ := hP
  refine @Finite.of_subsingleton _ ⟨fun a b => ?_⟩
  have e (p : P) : Zigzag p r :=
    zigzag_obj_of_zigzag ((CategoryTheory.evaluation P P).obj p) h
  induction a using Quotient.inductionOn with | _ a
  induction b using Quotient.inductionOn with | _ b
  exact Quotient.sound ((e a).trans (e b).symm)

/-- Weak equivalences are faithful. -/
theorem faithful_centred (F : P ⥤ Centred k E) {p q : P} (u : p ⟶ q) (i j : Fin 1)
    (x y : (F.obj p).toCentralCat.toGrayCat.hom i j) :
    (((F.map u).1.functor.fn i j).map x y).Faithful :=
  ((F.map u).2.isEquivalence i j x y).faithful

section Object

variable (hP : Contracts P) (F : P ⥤ Centred k E)

/-- The coherent sections of a diagram of multifusion 2-categories over a contractible category. -/
def centredCat : CentralCat.{u, u} k (Fin 1) E :=
  have := finite_connectedComponents hP
  sectionsOver (F ⋙ underlyingCentral k E) fun u => faithful_centred F u

/-- The value of coherent sections at an object. -/
def centredValue (p : P) : centredCat hP F ⟶ (F.obj p).toCentralCat :=
  have := finite_connectedComponents hP
  valueOver (F ⋙ underlyingCentral k E) (fun u => faithful_centred F u) p

/-- Weak equivalences of multifusion 2-categories are equivalences of 2-categories. -/
theorem isEquivalence_fn {X Y : Centred k E} (Φ : X ⟶ Y) : (Φ.1.functor.fn 0 0).IsEquivalence :=
  ⟨Φ.2.isEquivalence 0 0, fun y => exists_equivalence_of_generates (Φ.1.functor.fn 0 0)
    (Φ.2.isEquivalence 0 0) X.isMultifusion.isFiniteSemisimpleTwoCategory
    Y.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
    (fun f => Y.isMultifusion.isFiniteSemisimpleTwoCategory.hasAdjoints f)
    (Φ.2.generates 0 0 y)⟩

theorem isEquivalence_centredValue (p : P) :
    ((centredValue hP F p).functor.fn 0 0).IsEquivalence :=
  have := finite_connectedComponents hP
  TwoDiagram.isEquivalence_evaluation (fun u => isEquivalence_fn (F.map u)) hP p

/-- The multifusion 2-category of coherent sections of a diagram over a contractible category. -/
def centredSections : Centred k E where
  toCentralCat := centredCat hP F
  isMultifusion := by
    obtain ⟨p, -⟩ := id hP
    exact isMultifusion_of_isEquivalence _ (isEquivalence_centredValue hP F p)
      (F.obj p).isMultifusion
  isEquivalence_lift := by
    obtain ⟨p, -⟩ := id hP
    exact isEquivalence_lift_of_target (centredValue hP F p)
      (isWeakEquivalence_of_isEquivalence _ (isEquivalence_centredValue hP F p))
      (F.obj p).isEquivalence_lift

/-- The value at an object as a weak equivalence. -/
def valueCentred (p : P) : centredSections hP F ⟶ F.obj p :=
  ⟨centredValue hP F p, isWeakEquivalence_of_isEquivalence _ (isEquivalence_centredValue hP F p)⟩

end Object

variable (hP : Contracts P) (hQ : Contracts Q) (hR : Contracts R) {F : P ⥤ Centred k E}
  {G : Q ⥤ Centred k E} {H : R ⥤ Centred k E}

/-- The morphism over `E` of a natural transformation from a restriction. -/
def centredMor (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : centredCat hP F ⟶ centredCat hQ G :=
  have := finite_connectedComponents hP
  have := finite_connectedComponents hQ
  overMap (F := F ⋙ underlyingCentral k E) (G := G ⋙ underlyingCentral k E)
    (fun u => faithful_centred F u) (fun u => faithful_centred G u) r
    (Functor.whiskerRight η (underlyingCentral k E))

theorem centredMor_value (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (q : Q) :
    centredMor hP hQ r η ≫ centredValue hQ G q = centredValue hP F (r.obj q) ≫ (η.app q).1 :=
  have := finite_connectedComponents hP
  have := finite_connectedComponents hQ
  overMap_value (F := F ⋙ underlyingCentral k E) (G := G ⋙ underlyingCentral k E)
    (fun u => faithful_centred F u) (fun u => faithful_centred G u) r
    (Functor.whiskerRight η (underlyingCentral k E)) q

/-- A weak equivalence of coherent sections from a natural transformation of a restriction. -/
def centredMap (r : Q ⥤ P) (η : r ⋙ F ⟶ G) : centredSections hP F ⟶ centredSections hQ G :=
  ⟨centredMor hP hQ r η, by
    obtain ⟨q, -⟩ := id hQ
    refine isWeakEquivalence_of_comp_right (valueCentred hQ G q).2 ?_
    exact (congrArg (fun Φ => LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
      (centredMor_value hP hQ r η q)).mpr (valueCentred hP F (r.obj q) ≫ η.app q).2⟩

/-- The morphism over `E` to constant coherent sections of a cone. -/
def centredCone {X : Centred k E} (c : (Functor.const P).obj X ⟶ F) :
    X.toCentralCat ⟶ centredCat hP F :=
  have := finite_connectedComponents hP
  overConst (F := F ⋙ underlyingCentral k E) (fun u => faithful_centred F u)
    (Functor.whiskerRight c (underlyingCentral k E))

theorem centredCone_value {X : Centred k E} (c : (Functor.const P).obj X ⟶ F) (p : P) :
    centredCone hP c ≫ centredValue hP F p = (c.app p).1 :=
  have := finite_connectedComponents hP
  overConst_value (F := F ⋙ underlyingCentral k E) (X := X.toCentralCat)
    (fun u => faithful_centred F u)
    (Functor.whiskerRight c (underlyingCentral k E)) p

/-- The weak equivalence to constant coherent sections of a cone. -/
def centredConst {X : Centred k E} (c : (Functor.const P).obj X ⟶ F) : X ⟶ centredSections hP F :=
  ⟨centredCone hP c, by
    obtain ⟨p, -⟩ := id hP
    refine isWeakEquivalence_of_comp_right (valueCentred hP F p).2 ?_
    exact (congrArg (fun Φ => LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
      (centredCone_value hP c p)).mpr (c.app p).2⟩

theorem centredMap_id : centredMap hP hP (𝟭 P) F.leftUnitor.hom = 𝟙 (centredSections hP F) :=
  have := finite_connectedComponents hP
  Subtype.ext (overMap_id (F := F ⋙ underlyingCentral k E) fun u => faithful_centred F u)

theorem centredMap_comp (r : Q ⥤ P) (η : r ⋙ F ⟶ G) (s : R ⥤ Q) (ζ : s ⋙ G ⟶ H) :
    centredMap hP hQ r η ≫ centredMap hQ hR s ζ = centredMap hP hR (s ⋙ r)
      ((Functor.associator s r F).hom ≫ Functor.whiskerLeft s η ≫ ζ) :=
  have := finite_connectedComponents hP
  have := finite_connectedComponents hQ
  have := finite_connectedComponents hR
  Subtype.ext (overMap_comp (F := F ⋙ underlyingCentral k E) (G := G ⋙ underlyingCentral k E)
    (H := H ⋙ underlyingCentral k E) (fun u => faithful_centred F u)
    (fun u => faithful_centred G u) (fun u => faithful_centred H u) r
    (Functor.whiskerRight η (underlyingCentral k E)) s
    (Functor.whiskerRight ζ (underlyingCentral k E)))

theorem comp_centredConst {X Y : Centred k E} (f : Y ⟶ X) (c : (Functor.const P).obj X ⟶ F) :
    f ≫ centredConst hP c = centredConst hP ((Functor.const P).map f ≫ c) :=
  have := finite_connectedComponents hP
  Subtype.ext (comp_overConst (F := F ⋙ underlyingCentral k E) (X := X.toCentralCat)
    (fun u => faithful_centred F u) f.1 (Functor.whiskerRight c (underlyingCentral k E)))

theorem centredConst_map {X : Centred k E} (c : (Functor.const P).obj X ⟶ F) (r : Q ⥤ P)
    (η : r ⋙ F ⟶ G) :
    centredConst hP c ≫ centredMap hP hQ r η = centredConst hQ (Functor.whiskerLeft r c ≫ η) :=
  have := finite_connectedComponents hP
  have := finite_connectedComponents hQ
  Subtype.ext (overConst_map (F := F ⋙ underlyingCentral k E) (G := G ⋙ underlyingCentral k E)
    (X := X.toCentralCat) (fun u => faithful_centred F u) (fun u => faithful_centred G u)
    (Functor.whiskerRight c (underlyingCentral k E)) r
    (Functor.whiskerRight η (underlyingCentral k E)))

theorem centredMap_onFunctor {θ : IdInvolution (Centred k E)}
    (hθ : ∀ X, (θ.app X).1.functor = 𝟙 X.toCentralCat.toGrayCat) :
    centredMap hP hP (𝟭 P) (F.leftUnitor.hom ≫ onFunctor θ F) = θ.app (centredSections hP F) := by
  have := finite_connectedComponents hP
  refine Subtype.ext (over_ext (F := F ⋙ underlyingCentral k E) (fun u => faithful_centred F u)
    ?_ fun p => ?_)
  · let U := underlyingCentral k E ⋙ underlying k (Fin 1) E
    have h : Functor.whiskerRight (F.leftUnitor.hom ≫ onFunctor θ F) U = (F ⋙ U).leftUnitor.hom :=
      NatTrans.ext (funext fun p => (Category.id_comp _).trans (hθ (F.obj p)))
    have hF {p q : P} (u : p ⟶ q) (i j : Fin 1) (x y : ((F ⋙ U).obj p).hom i j) :
      ((((F ⋙ U).map u).fn i j).map x y).Faithful := faithful_centred F u i j x y
    exact ((congrArg (sectionsMap hF hF (𝟭 P)) h).trans (sectionsMap_id hF)).trans
      (hθ (centredSections hP F)).symm
  · refine (centredMor_value hP hP _ _ p).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val (θ.naturality (valueCentred hP F p)))
    exact congrArg (centredValue hP F p ≫ ·) (Category.id_comp (θ.app (F.obj p)).1)

/-- **Coherent sections of multifusion 2-categories.** -/
def sections (θ : IdInvolution (Centred k E))
    (hθ : ∀ X, (θ.app X).1.functor = 𝟙 X.toCentralCat.toGrayCat) : Sections.{u} θ where
  obj hP F := centredSections hP F
  map hP hQ _ _ r η := centredMap hP hQ r η
  const hP _ _ c := centredConst hP c
  map_id hP _ := centredMap_id hP
  map_comp hP hQ hR _ _ _ r η s ζ := centredMap_comp hP hQ hR r η s ζ
  comp_const hP _ _ _ f c := comp_centredConst hP f c
  const_map hP hQ _ _ _ c r η := centredConst_map hP hQ c r η
  map_onFunctor hP _ := centredMap_onFunctor hP hθ

end FurtherProofs.CoherentSections
