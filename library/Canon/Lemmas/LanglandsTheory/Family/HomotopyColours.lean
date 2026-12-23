import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Pullbacks of colours along homotopic maps of spaces

Maps of spaces over the base with a homotopy between them that is constant in the base have
isomorphic pullbacks of sections, naturally in the source of the homotopy.  For colours of
sections this gives universal arrows in squares that commute up to homotopy from universal
arrows in strict squares.

## Main definitions and results

* `LanglandsTheory.colourSections`: pullback of colours of sections.
* `LanglandsTheory.homotopyIso`, with `LanglandsTheory.map_homotopyIso`: its naturality.
* `LanglandsTheory.colourSquare`: the square of pullbacks of a square up to homotopy.
* `LanglandsTheory.isUniversalArrowTo_colourSquare`: base change in such squares.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

section General

variable {C D T C₁ D₁ T₁ : Type*} [Category* C] [Category* D] [Category* T] [Category* C₁]
  [Category* D₁] [Category* T₁] (F : C ⥤ D) [F.IsEquivalence] (F₁ : C₁ ⥤ D₁) [F₁.IsEquivalence]
  {G G' : D ⥤ T} {H H' : D₁ ⥤ T₁} (U : T ⥤ T₁) (V : D ⥤ D₁) (V₀ : C ⥤ C₁)

/-- The isomorphisms of functors that agree after equivalences are natural in the equivalences. -/
theorem map_isoOfCompEq_square (h : F ⋙ G = F ⋙ G') (h₁ : F₁ ⋙ H = F₁ ⋙ H')
    (hV : F ⋙ V = V₀ ⋙ F₁) (hG : G ⋙ U = V ⋙ H) (hG' : G' ⋙ U = V ⋙ H') (Z : D) :
    U.map ((isoOfCompEq F h).hom.app Z) = eqToHom (Functor.congr_obj hG Z) ≫
      (isoOfCompEq F₁ h₁).hom.app (V.obj Z) ≫ eqToHom (Functor.congr_obj hG' Z).symm := by
  let i := F.objObjPreimageIso Z
  rw [← cancel_epi ((G ⋙ U).map i.hom)]
  have e₀ : ∀ X, U.map ((isoOfCompEq F h).hom.app (F.obj X)) =
      eqToHom (Functor.congr_obj hG (F.obj X)) ≫ (isoOfCompEq F₁ h₁).hom.app (V.obj (F.obj X)) ≫
        eqToHom (Functor.congr_obj hG' (F.obj X)).symm := by
    intro X
    have hx : V.obj (F.obj X) = F₁.obj (V₀.obj X) := Functor.congr_obj hV X
    rw [NatTrans.congr (isoOfCompEq F₁ h₁).hom hx, isoOfCompEq_app, isoOfCompEq_app]
    simp [eqToHom_map]
  have n₁ : (G ⋙ U).map i.hom ≫ U.map ((isoOfCompEq F h).hom.app Z) =
      U.map ((isoOfCompEq F h).hom.app (F.obj (F.objPreimage Z))) ≫ (G' ⋙ U).map i.hom := by
    rw [Functor.comp_map, ← U.map_comp, (isoOfCompEq F h).hom.naturality, U.map_comp]
    rfl
  rw [n₁, e₀, Functor.congr_hom hG i.hom, Functor.congr_hom hG' i.hom]
  simp

/-- A universal arrow to a value of an equivalence is universal along the composite. -/
theorem isUniversalArrowTo_comp_equivalence {E : Type*} [Category* E] {R : E ⥤ D}
    [R.IsEquivalence] {M : T} {N : E} {η : M ⟶ G.obj (R.obj N)}
    (hη : G.IsUniversalArrowTo η) : (R ⋙ G).IsUniversalArrowTo (N := N) η :=
  fun W => (hη (R.obj W)).comp ⟨R.map_injective, R.map_surjective⟩

/-- The inverse of an isomorphism over identities lies over identities. -/
theorem exists_map_inv_app {W : Type*} [Category* W] {P : T ⥤ W} (τ : G ≅ G') (Z : D)
    (h : ∃ e, P.map (τ.hom.app Z) = eqToHom e) :
    ∃ e, P.map (τ.inv.app Z) = eqToHom e := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi (P.map (τ.hom.app Z)), ← P.map_comp, Iso.hom_inv_id_app, P.map_id, he]
  simp

/-- An equivalence carries a universal arrow to a universal arrow. -/
theorem isUniversalArrowTo_map_equivalence [U.IsEquivalence] {M : T} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) : (G ⋙ U).IsUniversalArrowTo (N := N) (U.map η) := by
  intro W
  have h : (fun φ : N ⟶ W => U.map η ≫ (G ⋙ U).map φ) =
      U.map ∘ fun φ => η ≫ G.map φ := funext fun φ => (U.map_comp _ _).symm
  rw [h]
  exact Function.Bijective.comp ⟨U.map_injective, U.map_surjective⟩ (hη W)

/-- Comparison of two composites of images of conjugated arrows. -/
theorem map_conj_eq {S S' P K : Type*} [Category* S] [Category* S'] [Category* P] [Category* K]
    (Fc : S ⥤ P) (Ft : S' ⥤ P) (Fl : P ⥤ K) {F₀ : S ⥤ K} {F₂ : S' ⥤ K} (h₀ : Fc ⋙ Fl = F₀)
    (h₂ : Ft ⋙ Fl = F₂) {x v : S} (u : x ⟶ v) {n n' : S'} (τ₀ : n ⟶ n') {k k' : K} (τ : k ⟶ k')
    (a : F₂.obj n = k) (b : k' = F₂.obj n') (hnat : F₂.map τ₀ = eqToHom a ≫ τ ≫ eqToHom b)
    {z' : K} {m m' : S'} (e₁ : Fl.obj (Fc.obj x) = F₀.obj x) (e₂ : F₀.obj v = k) (e₃ : k' = z')
    (d₁ : m = n) (d₂ : n' = m') (e₄ : Fl.obj (Fc.obj v) = Fl.obj (Ft.obj m))
    (e₅ : Fl.obj (Ft.obj m') = z') :
    eqToHom e₁ ≫ F₀.map u ≫ eqToHom e₂ ≫ τ ≫ eqToHom e₃ =
      ((Fl.map (Fc.map u) ≫ eqToHom e₄) ≫
        Fl.map (Ft.map (eqToHom d₁ ≫ τ₀ ≫ eqToHom d₂))) ≫ eqToHom e₅ := by
  subst h₀ h₂ d₁ d₂ a b
  simp only [Functor.comp_map] at hnat
  simp [hnat]

end General

variable {B E K K' L X Y Z : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}}
  (hq : IsCoCartesianFamily p) {a : K ⟶ B} {a' : K' ⟶ B}

/-- Pullback of colours of sections along a map of spaces over the base. -/
abbrev colourSections (f : K ⟶ K') (hf : f ≫ a' = a) :
    Colours (isOperatorCategory_sectionsIndex hq a') ⥤
      Colours (isOperatorCategory_sectionsIndex hq a) :=
  colourFunctor (isOperatorCategory_sectionsIndex hq a') (isOperatorCategory_sectionsIndex hq a)
    (sectionsOperatorMap hq f hf)

/-- The arrow of sections of the pullback of an arrow of colours. -/
theorem colourSections_map_val (f : K ⟶ K') (hf : f ≫ a' = a)
    {A A' : Colours (isOperatorCategory_sectionsIndex hq a')} (u : A ⟶ A') :
    ((colourSections hq f hf).map u).1 = (sectionsFunctor p f hf).map u.1 :=
  rfl

/-- Composites of arrows of colours of sections are composites of arrows of sections. -/
theorem colourHom_comp_val {A A' A'' : Colours (isOperatorCategory_sectionsIndex hq a)}
    (u : A ⟶ A') (v : A' ⟶ A'') : (u ≫ v).1 = u.1 ≫ v.1 :=
  rfl

/-- Identifications of colours of sections are identifications of sections. -/
theorem colourHom_eqToHom_val {A A' : Colours (isOperatorCategory_sectionsIndex hq a)}
    (h : A = A') : (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by
  subst h
  rfl

section Homotopy

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

omit [Quasicategory B] in
include hp in
/-- The pullbacks along homotopic maps are isomorphic by the isomorphism of functors that agree
after pullback along the projection of the homotopy. -/
theorem exists_homotopyIso {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K')
    (hr : r ≫ a' = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a)
    (hf₁ : f₁ ≫ a' = a) :
    ∃ e : sectionsFunctor p f₀ hf₀ ≅ sectionsFunctor p f₁ hf₁,
      ∀ [(sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)).IsEquivalence],
        e = factorsIso (sectionsFunctor p (fst K Δ[1]) rfl) (sectionsFunctor p r hr)
          (sectionsFunctor_fst_ends p _)
          ((sectionsFunctor_comp p r hr ι₀ (ι₀_fst_assoc (X := K) a)).trans
            (sectionsFunctor_congr p h₀ _ _))
          ((sectionsFunctor_comp p r hr ι₁ (ι₁_fst_assoc (X := K) a)).trans
            (sectionsFunctor_congr p h₁ _ _)) :=
  have := isEquivalence_sectionsFunctor_fst hp a
  ⟨factorsIso (sectionsFunctor p (fst K Δ[1]) rfl) (sectionsFunctor p r hr)
    (sectionsFunctor_fst_ends p _)
    ((sectionsFunctor_comp p r hr ι₀ (ι₀_fst_assoc (X := K) a)).trans
      (sectionsFunctor_congr p h₀ _ _))
    ((sectionsFunctor_comp p r hr ι₁ (ι₁_fst_assoc (X := K) a)).trans
      (sectionsFunctor_congr p h₁ _ _)), rfl⟩

/-- **Homotopic maps have isomorphic pullbacks.**  The isomorphism is determined by
`homotopyIso_def`. -/
def homotopyIso {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K')
    (hr : r ≫ a' = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a)
    (hf₁ : f₁ ≫ a' = a) : sectionsFunctor p f₀ hf₀ ≅ sectionsFunctor p f₁ hf₁ :=
  (exists_homotopyIso hp r hr h₀ h₁ hf₀ hf₁).choose

omit [Quasicategory B] in
/-- It is the isomorphism of the functors that agree after pullback along the projection. -/
theorem homotopyIso_def {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K')
    (hr : r ≫ a' = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a)
    (hf₁ : f₁ ≫ a' = a)
    [(sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)).IsEquivalence] :
    homotopyIso hp r hr h₀ h₁ hf₀ hf₁ = factorsIso (sectionsFunctor p (fst K Δ[1]) rfl)
      (sectionsFunctor p r hr) (sectionsFunctor_fst_ends p _)
      ((sectionsFunctor_comp p r hr ι₀ (ι₀_fst_assoc (X := K) a)).trans
        (sectionsFunctor_congr p h₀ _ _))
      ((sectionsFunctor_comp p r hr ι₁ (ι₁_fst_assoc (X := K) a)).trans
        (sectionsFunctor_congr p h₁ _ _)) :=
  (exists_homotopyIso hp r hr h₀ h₁ hf₀ hf₁).choose_spec

omit [Quasicategory B] in
/-- It lies over identities of pointed sets. -/
theorem index_map_homotopyIso {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K')
    (hr : r ≫ a' = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a)
    (hf₁ : f₁ ≫ a' = a) (V : SectionsHo p a') :
    ∃ e, (sectionsIndex p a).map ((homotopyIso hp r hr h₀ h₁ hf₀ hf₁).hom.app V) = eqToHom e :=
  have := isEquivalence_sectionsFunctor_fst hp a
  map_factorsIso (sectionsFunctor p (fst K Δ[1]) rfl) (sectionsFunctor p r hr)
    (sectionsFunctor_fst_ends p _)
    ((sectionsFunctor_comp p r hr ι₀ (ι₀_fst_assoc (X := K) a)).trans
      (sectionsFunctor_congr p h₀ _ _))
    ((sectionsFunctor_comp p r hr ι₁ (ι₁_fst_assoc (X := K) a)).trans
      (sectionsFunctor_congr p h₁ _ _)) (sectionsIndex p a)
    ((sectionsFunctor_index p _ _).trans (sectionsFunctor_index p _ _).symm)
    (homotopyIso hp r hr h₀ h₁ hf₀ hf₁) (by rw [homotopyIso_def]) V

omit [Quasicategory B] in
/-- **The isomorphisms of homotopic maps are natural** in the source. -/
theorem map_homotopyIso {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K')
    (hr : r ≫ a' = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a)
    (hf₁ : f₁ ≫ a' = a) {aL : L ⟶ B} (g : L ⟶ K) (hg : g ≫ a = aL) {g₀ g₁ : L ⟶ K'}
    (r' : L ⊗ (Δ[1] : SSet.{w}) ⟶ K') (hr' : g ▷ (Δ[1] : SSet.{w}) ≫ r = r')
    (hrb : r' ≫ a' = fst _ _ ≫ aL) (k₀ : ι₀ ≫ r' = g₀) (k₁ : ι₁ ≫ r' = g₁) (hg₀ : g₀ ≫ a' = aL)
    (hg₁ : g₁ ≫ a' = aL) (V : SectionsHo p a')
    (e₀ : (sectionsFunctor p g hg).obj ((sectionsFunctor p f₀ hf₀).obj V) =
      (sectionsFunctor p g₀ hg₀).obj V)
    (e₁ : (sectionsFunctor p g hg).obj ((sectionsFunctor p f₁ hf₁).obj V) =
      (sectionsFunctor p g₁ hg₁).obj V) :
    (sectionsFunctor p g hg).map ((homotopyIso hp r hr h₀ h₁ hf₀ hf₁).hom.app V) =
      eqToHom e₀ ≫ (homotopyIso hp r' hrb k₀ k₁ hg₀ hg₁).hom.app V ≫ eqToHom e₁.symm := by
  subst h₀ h₁ k₀ k₁ hr'
  have := isEquivalence_sectionsFunctor_fst hp a
  have := isEquivalence_sectionsFunctor_fst hp aL
  have hgΔ : g ▷ (Δ[1] : SSet.{w}) ≫ fst _ _ ≫ a = fst _ _ ≫ aL := by
    rw [whiskerRight_fst_assoc, hg]
  have hRV : sectionsFunctor p r hr ⋙ sectionsFunctor p (g ▷ Δ[1]) hgΔ =
      sectionsFunctor p (g ▷ Δ[1] ≫ r) hrb := sectionsFunctor_comp p _ _ _ _
  have key := map_isoOfCompEq_square (sectionsFunctor p (fst K Δ[1]) rfl)
    (sectionsFunctor p (fst L Δ[1]) rfl) (sectionsFunctor p g hg)
    (sectionsFunctor p (g ▷ Δ[1]) hgΔ) (sectionsFunctor p g hg)
    (sectionsFunctor_fst_ends p a) (sectionsFunctor_fst_ends p aL)
    ((sectionsFunctor_comp p _ _ _ _).trans
      ((sectionsFunctor_congr p (whiskerRight_fst g _) _ _).trans
        (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor_comp p _ _ _ _).trans
      ((sectionsFunctor_congr p (by ext : 1 <;> simp) _ _).trans
        (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor_comp p _ _ _ _).trans
      ((sectionsFunctor_congr p (by ext : 1 <;> simp) _ _).trans
        (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor p r hr).obj V)
  have hv : (sectionsFunctor p (g ▷ Δ[1]) hgΔ).obj ((sectionsFunctor p r hr).obj V) =
      (sectionsFunctor p (g ▷ Δ[1] ≫ r) hrb).obj V := Functor.congr_obj hRV V
  simp only [homotopyIso_def, factorsIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.map_comp, eqToHom_map,
    key,
    NatTrans.congr (isoOfCompEq (sectionsFunctor p (fst L Δ[1]) rfl)
      (sectionsFunctor_fst_ends p aL)).hom hv]
  simp

end Homotopy

variable {ax : X ⟶ B} {ay : Y ⟶ B} {az : Z ⟶ B}

/-- An arrow of sections between identified objects. -/
def conjHom {x x' y y' : SectionsHo p a} (u : x ⟶ y) (e₀ : x' = x) (e₁ : y = y') : x' ⟶ y' :=
  eqToHom e₀ ≫ u ≫ eqToHom e₁

omit [Quasicategory B] in
/-- Conjugating by identifications keeps lying over identities. -/
theorem exists_index_map_conj {x x' y y' : SectionsHo p a} (u : x ⟶ y)
    (hu : ∃ e, (sectionsIndex p a).map u = eqToHom e) (e₀ : x' = x) (e₁ : y = y') :
    ∃ e, (sectionsIndex p a).map (conjHom u e₀ e₁) = eqToHom e := by
  subst e₀ e₁
  simpa [conjHom] using hu

/-- An arrow over identities between the sections of two colours is an arrow of colours. -/
def colourConj {A A' : Colours (isOperatorCategory_sectionsIndex hq a)} {x y : SectionsHo p a}
    (u : x ⟶ y) (hA : A.1 = x) (hA' : y = A'.1)
    (hu : ∃ e, (sectionsIndex p a).map u = eqToHom e) : A ⟶ A' :=
  ⟨conjHom u hA hA', IsHomLift.of_fac' _ _ _ A.2 A'.2 (by
    subst hA hA'
    obtain ⟨e, he⟩ := hu
    simp [conjHom, he])⟩

omit [Quasicategory B] in
/-- Pullback along a composite is the composite of the pullbacks. -/
theorem sectionsFunctor_comp_eq {g : Y ⟶ Z} (hg : g ≫ az = ay) {f : K ⟶ Y} (hf : f ≫ ay = a)
    {h : K ⟶ Z} (e : f ≫ g = h) (hh : h ≫ az = a) :
    sectionsFunctor p g hg ⋙ sectionsFunctor p f hf = sectionsFunctor p h hh := by
  subst e
  exact sectionsFunctor_comp p g hg f hf

omit [Quasicategory B] in
/-- Pullbacks of an object along composable maps. -/
theorem sectionsFunctor_obj_comp {g : Y ⟶ Z} (hg : g ≫ az = ay) {f : K ⟶ Y} (hf : f ≫ ay = a)
    {h : K ⟶ Z} (e : f ≫ g = h) (hh : h ≫ az = a) (v : SectionsHo p az) :
    (sectionsFunctor p f hf).obj ((sectionsFunctor p g hg).obj v) =
      (sectionsFunctor p h hh).obj v :=
  Functor.congr_obj (sectionsFunctor_comp_eq hg hf e hh) v

/-- The arrow of colours of a homotopy between the maps along which two colours are pulled
back. -/
def homotopyColour [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) {f₀ f₁ : K ⟶ Z}
    (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr : r ≫ az = fst _ _ ≫ a) (h₀ : ι₀ ≫ r = f₀)
    (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ az = a) (hf₁ : f₁ ≫ az = a) (v : SectionsHo p az)
    {A A' : Colours (isOperatorCategory_sectionsIndex hq a)}
    (hA : A.1 = (sectionsFunctor p f₀ hf₀).obj v) (hA' : (sectionsFunctor p f₁ hf₁).obj v = A'.1) :
    A ⟶ A' :=
  colourConj hq ((homotopyIso hp r hr h₀ h₁ hf₀ hf₁).hom.app v) hA hA'
    (index_map_homotopyIso hp r hr h₀ h₁ hf₀ hf₁ v)

/-- The arrow of sections of the arrow of colours of a homotopy. -/
theorem homotopyColour_val [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    {f₀ f₁ : K ⟶ Z} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr : r ≫ az = fst _ _ ≫ a)
    (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ az = a) (hf₁ : f₁ ≫ az = a)
    (v : SectionsHo p az) {A A' : Colours (isOperatorCategory_sectionsIndex hq a)}
    (hA : A.1 = (sectionsFunctor p f₀ hf₀).obj v) (hA' : (sectionsFunctor p f₁ hf₁).obj v = A'.1) :
    (homotopyColour hq hp r hr h₀ h₁ hf₀ hf₁ v hA hA').1 =
      eqToHom hA ≫ (homotopyIso hp r hr h₀ h₁ hf₀ hf₁).hom.app v ≫ eqToHom hA' :=
  rfl

/-- The arrow of colours of a homotopy is invertible. -/
theorem isIso_homotopyColour [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    {f₀ f₁ : K ⟶ Z} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr : r ≫ az = fst _ _ ≫ a)
    (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ az = a) (hf₁ : f₁ ≫ az = a)
    (v : SectionsHo p az) {A A' : Colours (isOperatorCategory_sectionsIndex hq a)}
    (hA : A.1 = (sectionsFunctor p f₀ hf₀).obj v) (hA' : (sectionsFunctor p f₁ hf₁).obj v = A'.1) :
    IsIso (homotopyColour hq hp r hr h₀ h₁ hf₀ hf₁ v hA hA') := by
  refine ⟨colourConj hq ((homotopyIso hp r hr h₀ h₁ hf₀ hf₁).inv.app v) hA'.symm hA.symm
    (exists_map_inv_app _ v (index_map_homotopyIso hp r hr h₀ h₁ hf₀ hf₁ v)), ?_, ?_⟩ <;>
  · refine Subtype.ext ?_
    change conjHom _ _ _ ≫ conjHom _ _ _ = 𝟙 _
    simp [conjHom]

section Square

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) {f₀ : K ⟶ X} {f : X ⟶ Z}
  {f₁ : K ⟶ Y} {g : Y ⟶ Z} (hf₀ : f₀ ≫ ax = a) (hf : f ≫ az = ax) (hf₁ : f₁ ≫ ay = a)
  (hg : g ≫ az = ay) (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr : r ≫ az = fst _ _ ≫ a)
  (h₀ : ι₀ ≫ r = f₀ ≫ f) (h₁ : ι₁ ≫ r = f₁ ≫ g)

/-- The square of pullbacks of colours of a square of spaces that commutes up to homotopy. -/
def colourSquareApp (V : Colours (isOperatorCategory_sectionsIndex hq az)) :
    (colourSections hq f₀ hf₀).obj ((colourSections hq f hf).obj V) ⟶
      (colourSections hq f₁ hf₁).obj ((colourSections hq g hg).obj V) :=
  homotopyColour hq hp r hr h₀ h₁ (by rw [Category.assoc, hf, hf₀])
    (by rw [Category.assoc, hg, hf₁]) V.1
    (sectionsFunctor_obj_comp hf hf₀ rfl (by rw [Category.assoc, hf, hf₀]) V.1)
    (sectionsFunctor_obj_comp hg hf₁ rfl (by rw [Category.assoc, hg, hf₁]) V.1).symm

/-- The arrow of sections of the square. -/
theorem colourSquareApp_val (V : Colours (isOperatorCategory_sectionsIndex hq az)) :
    (colourSquareApp hq hp hf₀ hf hf₁ hg r hr h₀ h₁ V).1 =
      eqToHom (sectionsFunctor_obj_comp hf hf₀ rfl (by rw [Category.assoc, hf, hf₀]) V.1) ≫
        (homotopyIso hp r hr h₀ h₁ (by rw [Category.assoc, hf, hf₀])
          (by rw [Category.assoc, hg, hf₁])).hom.app V.1 ≫
        eqToHom (sectionsFunctor_obj_comp hg hf₁ rfl (by rw [Category.assoc, hg, hf₁]) V.1).symm :=
  homotopyColour_val hq hp r hr h₀ h₁ _ _ V.1 _ _

end Square

/-- Pullback of colours along a composite is the composite. -/
theorem colourSections_obj_comp {g : Y ⟶ Z} (hg : g ≫ az = ay) {f : K ⟶ Y} (hf : f ≫ ay = a)
    {h : K ⟶ Z} (e : f ≫ g = h) (hh : h ≫ az = a)
    (A : Colours (isOperatorCategory_sectionsIndex hq az)) :
    (colourSections hq g hg ⋙ colourSections hq f hf).obj A = (colourSections hq h hh).obj A := by
  exact Subtype.ext (sectionsFunctor_obj_comp hg hf e hh A.1)

/-- The isomorphism of the pullback along a composite with the composite. -/
def colourSectionsComp {g : Y ⟶ Z} (hg : g ≫ az = ay) {f : K ⟶ Y} (hf : f ≫ ay = a)
    {h : K ⟶ Z} (e : f ≫ g = h) (hh : h ≫ az = a) :
    colourSections hq g hg ⋙ colourSections hq f hf ≅ colourSections hq h hh :=
  (colourFunctorComp (isOperatorCategory_sectionsIndex hq az)
      (isOperatorCategory_sectionsIndex hq ay) (isOperatorCategory_sectionsIndex hq a) _ _).symm ≪≫
    colourFunctorCongr _ _ (OperatorMap.ext' (sectionsFunctor_comp_eq hg hf e hh))

/-- Its components are identifications of objects. -/
theorem colourSectionsComp_app {g : Y ⟶ Z} (hg : g ≫ az = ay) {f : K ⟶ Y} (hf : f ≫ ay = a)
    {h : K ⟶ Z} (e : f ≫ g = h) (hh : h ≫ az = a)
    (A : Colours (isOperatorCategory_sectionsIndex hq az)) :
    (colourSectionsComp hq hg hf e hh).hom.app A =
      eqToHom (colourSections_obj_comp hq hg hf e hh A) := by
  subst e
  simp only [colourSectionsComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    colourFunctorCongr_app]
  dsimp [colourFunctorComp]
  exact Category.id_comp _

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
  {P Q : SSet.{w}} {aP : P ⟶ B} {aQ : Q ⟶ B}

set_option maxHeartbeats 1600000 in
include hp in
/-- **Base change in a square up to homotopy.**  If a strict square has base change at an arrow,
so does every square obtained from it by an equivalence into its corner and a homotopy of a side
to a map through an equivalence. -/
theorem isUniversalArrowTo_colourSquare {f : X ⟶ Z} (hf : f ≫ az = ax) {g : Y ⟶ Z}
    (hg : g ≫ az = ay) {c : P ⟶ X} (hc : c ≫ ax = aP) {t : P ⟶ Q} (ht : t ≫ aQ = aP) {q : Q ⟶ Z}
    (hqz : q ≫ az = aQ) (hs : c ≫ f = t ≫ q) {pr : Q ⟶ Y} (hpr : pr ≫ ay = aQ)
    (r₀ : Q ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr₀ : r₀ ≫ az = fst _ _ ≫ aQ) (q₀ : ι₀ ≫ r₀ = q)
    (q₁ : ι₁ ≫ r₀ = pr ≫ g) {l : K ⟶ P} (hl : l ≫ aP = a)
    [(colourSections hq l hl).IsEquivalence] [(colourSections hq pr hpr).IsEquivalence]
    {f₀ : K ⟶ X} (hf₀ : f₀ ≫ ax = a) (hlc : l ≫ c = f₀) {f₁ : K ⟶ Y} (hf₁ : f₁ ≫ ay = a)
    (hlt : (l ≫ t) ≫ pr = f₁) (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ Z) (hr : r ≫ az = fst _ _ ≫ a)
    (h₀ : ι₀ ≫ r = f₀ ≫ f) (h₁ : ι₁ ≫ r = f₁ ≫ g)
    (hlr : (l ≫ t) ▷ (Δ[1] : SSet.{w}) ≫ r₀ = r)
    {A : Colours (isOperatorCategory_sectionsIndex hq ax)}
    {V : Colours (isOperatorCategory_sectionsIndex hq az)}
    (θ : A ⟶ (colourSections hq f hf).obj V)
    (e : (colourSections hq c hc).obj ((colourSections hq f hf).obj V) =
      (colourSections hq t ht).obj ((colourSections hq q hqz).obj V))
    (hθ : (colourSections hq t ht).IsUniversalArrowTo
      ((colourSections hq c hc).map θ ≫ eqToHom e)) :
    (colourSections hq f₁ hf₁).IsUniversalArrowTo
      ((colourSections hq f₀ hf₀).map θ ≫
        colourSquareApp hq hp hf₀ hf hf₁ hg r hr h₀ h₁ V) := by
  subst hlc hlt
  have hlt' : (l ≫ t) ≫ aQ = a := by rw [Category.assoc, ht, hl]
  let κ : (colourSections hq q hqz).obj V ⟶
      (colourSections hq pr hpr).obj ((colourSections hq g hg).obj V) :=
    homotopyColour hq hp r₀ hr₀ q₀ q₁ hqz (by rw [Category.assoc, hg, hpr]) V.1 rfl
      (sectionsFunctor_obj_comp hg hpr rfl (by rw [Category.assoc, hg, hpr]) V.1).symm
  have : IsIso κ := isIso_homotopyColour hq hp r₀ hr₀ q₀ q₁ hqz _ V.1 _ _
  have h' := isUniversalArrowTo_map_equivalence (colourSections hq l hl)
    (isUniversalArrowTo_comp_equivalence (R := colourSections hq pr hpr)
      ((Functor.IsUniversalArrowTo.postcomp_iff κ _).2 hθ))
  have hlp : l ≫ t ≫ pr = (l ≫ t) ≫ pr := (Category.assoc _ _ _).symm
  let J := (Functor.isoWhiskerRight (colourSectionsComp hq hpr ht rfl (by
      rw [Category.assoc, hpr, ht])) (colourSections hq l hl)) ≪≫
    colourSectionsComp hq (by rw [Category.assoc, hpr, ht]) hl hlp hf₁
  let I := colourSectionsComp hq hc hl rfl hf₀
  have h'' := (Functor.IsUniversalArrowTo.comp_iso_iff J _).2 h'
  refine (Functor.IsUniversalArrowTo.precomp_iff (I.hom.app A) _).1 ?_
  refine (congrArg (colourSections hq ((l ≫ t) ≫ pr) hf₁).IsUniversalArrowTo
    (Subtype.ext ?_)).mpr h''
  have hb₀ : (l ≫ t) ≫ q = (l ≫ c) ≫ f := by rw [Category.assoc, ← hs, Category.assoc]
  have hnat := map_homotopyIso hp r₀ hr₀ q₀ q₁ hqz (by rw [Category.assoc, hg, hpr]) (l ≫ t) hlt'
    r hlr hr h₀ h₁ (by rw [Category.assoc, hf, hf₀]) (by rw [Category.assoc, hg, hf₁]) V.1
    (sectionsFunctor_obj_comp hqz hlt' hb₀ _ V.1)
    (sectionsFunctor_obj_comp _ hlt' (Category.assoc _ _ _).symm _ V.1)
  simp only [I, J, κ, Iso.trans_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, colourSectionsComp_app, eqToHom_map, eqToHom_trans]
  simp only [Functor.map_comp, eqToHom_map]
  set_option backward.isDefEq.respectTransparency false in
  simp only [colourHom_comp_val hq, colourSquareApp_val hq, colourSections_map_val hq,
    homotopyColour_val hq, colourHom_eqToHom_val hq]
  exact map_conj_eq (sectionsFunctor p c hc) (sectionsFunctor p t ht) (sectionsFunctor p l hl)
    (sectionsFunctor_comp_eq hc hl rfl hf₀) (sectionsFunctor_comp_eq ht hl rfl hlt') θ.1 _ _ _ _
    hnat _ _ _ _ _ _ _

end LanglandsTheory
