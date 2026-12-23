import Canon.Lemmas.InfinityCat.FamilyTensor.InternalHom
import Canon.Lemmas.InfinityCat.Operators.ColourVertices
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# The arrows between the values of sections along edges of the parameters

The values of coCartesian sections over `h : K ⟶ P` at two vertices of `K` are read by the
monoidal restrictions to points, and an edge of `K` gives a natural arrow between them, the image
of the edge.  These arrows are compatible with restriction of the sections.

## Main definitions and results

* `InfinityCat.familyOver.pointValue`: a colour over a point, in the homotopy category.
* `InfinityCat.familyOver.valueArrow`: the natural arrow of an edge.
* `InfinityCat.familyOver.valueArrow_app`: at a section it is the image of the edge.
* `InfinityCat.familyOver.valueArrow_restriction`: restriction preserves it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

/-- The comparison of a composite of maps of categories of operators with an equal map consists
of identifications. -/
theorem comparison_app {E E' E'' : Type*} [Category E] [Category E'] [Category E'']
    {P : E ⥤ FinPtd.{u}} {P' : E' ⥤ FinPtd.{u}} {P'' : E'' ⥤ FinPtd.{u}}
    (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (hP'' : IsOperatorCategory P'')
    {R : OperatorMap P P'} {R' : OperatorMap P' P''} {R'' : OperatorMap P P''}
    (e : R.comp R' = R'') {T : Type*} [Category T] (F : Colours hP'' ⥤ T) (A : Colours hP) :
    F.map (((colourFunctorComp hP hP' hP'' R R').symm ≪≫ colourFunctorCongr hP hP'' e).hom.app A) =
      eqToHom (congrArg (fun R₀ => F.obj ((colourFunctor hP hP'' R₀).obj A)) e) := by
  subst e
  exact (congrArg F.map (Category.id_comp _)).trans (F.map_id _)

/-- Arrows of equal edges differ by identifications of their ends. -/
theorem homMk_eqToHom_conj {A : SSet.{u}} [Quasicategory A] {a b a' b' : A _⦋0⦌} (e : Edge a b)
    (e' : Edge a' b') (he : e.edge = e'.edge) :
    ∃ (ha : HomotopyCategory.mk (V := (truncation 2).obj A) a = HomotopyCategory.mk a')
      (hb : HomotopyCategory.mk (V := (truncation 2).obj A) b = HomotopyCategory.mk b'),
      HomotopyCategory.homMk e.toTruncated =
        eqToHom ha ≫ HomotopyCategory.homMk e'.toTruncated ≫ eqToHom hb.symm := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (A.δ 1) he).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (A.δ 0) he).trans e'.tgt_eq)
  obtain rfl := Edge.ext he
  exact ⟨rfl, rfl, by simp⟩

variable {X S P K L : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory P]

/-- The coCartesian sections over a point of the parameters. -/
abbrev pointSections (hq : IsCoCartesianFamily q) (f : P ⟶ S) (c : P _⦋0⦌) :
    SymmetricMonoidalInfinityCategory.{u} :=
  sectionsCategory hq f (SSet.const c : (Δ[0] : SSet.{u}) ⟶ P)

variable {hq : IsCoCartesianFamily q} {f : P ⟶ S}

variable (hq f) in
/-- A colour of the sections over a point, in the homotopy category of the family. -/
def pointValue (c : P _⦋0⦌) :
    Colours (isOperatorCategory_homotopyIndex (pointSections hq f c)) ⥤
      ((truncation 2).obj (familyOver q f (NFin.pt 1))).HomotopyCategory :=
  coloursToUnderlying _ ⋙ mapHo (evalSection q f (NFin.pt 1)
    (SSet.const c : (Δ[0] : SSet.{u}) ⟶ P) (stdSimplex.obj₀Equiv.symm 0))

variable (hq) in
/-- The values of sections along an edge. -/
def edgeValueHomotopy (h : K ⟶ P) {k k' : K _⦋0⦌} (t : Edge k k') :
    (underlying (sectionsCategory hq f h).proj : SSet.{u}) ⊗ Δ[1] ⟶
      familyOver q f (NFin.pt 1) :=
  CartesianMonoidalCategory.lift (snd _ _ ≫ SSet.yonedaEquiv.symm t.edge) (fst _ _) ≫
    sectionFamily q f (NFin.pt 1) h

/-- It starts at the values at the source. -/
theorem ι₀_edgeValueHomotopy (h : K ⟶ P) {k k' : K _⦋0⦌} (t : Edge k k') :
    ι₀ ≫ edgeValueHomotopy hq h t = evalSection q f (NFin.pt 1) h k := by
  rw [edgeValueHomotopy, evalSection, comp_lift_assoc, ι₀_fst, ← Category.assoc ι₀, ι₀_snd,
    const_comp, yonedaEquiv_symm_app_vertex_zero, t.src_eq]

/-- It ends at the values at the target. -/
theorem ι₁_edgeValueHomotopy (h : K ⟶ P) {k k' : K _⦋0⦌} (t : Edge k k') :
    ι₁ ≫ edgeValueHomotopy hq h t = evalSection q f (NFin.pt 1) h k' := by
  rw [edgeValueHomotopy, evalSection, comp_lift_assoc, ι₁_fst, ← Category.assoc ι₁, ι₁_snd,
    const_comp, yonedaEquiv_symm_app_vertex_one, t.tgt_eq]

variable {h : K ⟶ P} {k k' : K _⦋0⦌} {c c' : P _⦋0⦌}
  {r : (sectionsCategory hq f h).total ⟶ (pointSections hq f c).total}
  {r' : (sectionsCategory hq f h).total ⟶ (pointSections hq f c').total}

/-- The values of the restriction to a point are the values at the vertex. -/
theorem colourFunctor_comp_pointValue (hr : IsRestriction hq f h (SSet.const c) (SSet.const k) r)
    (hc : h.app _ k = c) :
    colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (ofSymMon hr.isSymmetricMonoidalFunctor) ⋙ pointValue hq f c =
      coloursToUnderlying (sectionsCategory hq f h) ⋙
        mapHo (evalSection q f (NFin.pt 1) h k) := by
  have he := hr.comp_evalSection ((const_comp k h).trans (congrArg _ hc))
    (stdSimplex.obj₀Equiv.symm 0)
  rw [pointValue, ← Functor.assoc, coloursToUnderlying_comp_functor, Functor.assoc]
  refine congrArg (coloursToUnderlying _ ⋙ ·) ((mapHo_comp _ _).symm.trans ?_)
  rw [he, const_app_vertex]

variable (hr : IsRestriction hq f h (SSet.const c) (SSet.const k) r)
  (hr' : IsRestriction hq f h (SSet.const c') (SSet.const k') r')
  (hc : h.app _ k = c) (hc' : h.app _ k' = c')

/-- **The natural arrow between the values along an edge.** -/
def valueArrow (t : Edge k k') :
    colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (ofSymMon hr.isSymmetricMonoidalFunctor) ⋙ pointValue hq f c ⟶
      colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (ofSymMon hr'.isSymmetricMonoidalFunctor) ⋙ pointValue hq f c' :=
  haveI : Quasicategory (familyOver q f (NFin.pt 1)) := (familyQCat hq.1 f (NFin.pt 1)).property
  eqToHom (colourFunctor_comp_pointValue hr hc) ≫
    Functor.whiskerLeft (coloursToUnderlying _)
      (homotopyHo (edgeValueHomotopy hq h t) (ι₀_edgeValueHomotopy h t)
        (ι₁_edgeValueHomotopy h t)) ≫
    eqToHom (colourFunctor_comp_pointValue hr' hc').symm

/-- **At a section it is the image of the edge.** -/
theorem valueArrow_app [Quasicategory (familyOver q f (NFin.pt 1))] (t : Edge k k')
    (A : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f h))) :
    ∃ p p', (valueArrow hr hr' hc hc' t).app A = eqToHom p ≫ HomotopyCategory.homMk
      (MapEdge.component (edgeValueHomotopy hq h t) (ι₀_edgeValueHomotopy h t)
        (ι₁_edgeValueHomotopy h t) ((underlyingObj _ A).as.as)).toTruncated ≫ eqToHom p' :=
  ⟨_, _, by
    rw [valueArrow, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    rfl⟩

/-- **Restriction preserves the arrows.** -/
theorem valueArrow_restriction {h' : L ⟶ P} {a : L ⟶ K}
    {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
    (hρ : IsRestriction hq f h h' a ρ) (ha : a ≫ h = h') {l l' : L _⦋0⦌}
    {s : (sectionsCategory hq f h').total ⟶ (pointSections hq f c).total}
    {s' : (sectionsCategory hq f h').total ⟶ (pointSections hq f c').total}
    (hs : IsRestriction hq f h' (SSet.const c) (SSet.const l) s)
    (hs' : IsRestriction hq f h' (SSet.const c') (SSet.const l') s')
    (hl : h'.app _ l = c) (hl' : h'.app _ l' = c')
    (e : (ofSymMon hρ.isSymmetricMonoidalFunctor).comp (ofSymMon hs.isSymmetricMonoidalFunctor) =
      ofSymMon hr.isSymmetricMonoidalFunctor)
    (e' : (ofSymMon hρ.isSymmetricMonoidalFunctor).comp (ofSymMon hs'.isSymmetricMonoidalFunctor) =
      ofSymMon hr'.isSymmetricMonoidalFunctor)
    (t : Edge k k') (t' : Edge l l') (ht : a.app _ t'.edge = t.edge)
    (A : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f h))) :
    (pointValue hq f c).map (((colourFunctorComp (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _) _ _).symm ≪≫
          colourFunctorCongr _ _ e).hom.app A) ≫ (valueArrow hr hr' hc hc' t).app A =
      (valueArrow hs hs' hl hl' t').app ((colourFunctor (isOperatorCategory_homotopyIndex _)
          (isOperatorCategory_homotopyIndex _) (ofSymMon hρ.isSymmetricMonoidalFunctor)).obj A) ≫
        (pointValue hq f c').map (((colourFunctorComp (isOperatorCategory_homotopyIndex _)
          (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _) _ _).symm ≪≫
            colourFunctorCongr _ _ e').hom.app A) := by
  have : Quasicategory (familyOver q f (NFin.pt 1)) := (familyQCat hq.1 f (NFin.pt 1)).property
  obtain ⟨p, p', hA⟩ := valueArrow_app hr hr' hc hc' t A
  obtain ⟨o, o', hB⟩ := valueArrow_app hs hs' hl hl' t' ((colourFunctor
    (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
      (ofSymMon hρ.isSymmetricMonoidalFunctor)).obj A)
  have hH : (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫
      edgeValueHomotopy hq h' t' = edgeValueHomotopy hq h t := by
    have h₁ : SSet.yonedaEquiv.symm t'.edge ≫ a = SSet.yonedaEquiv.symm t.edge := by
      rw [← ht, ← SSet.yonedaEquiv_symm_comp]
    rw [edgeValueHomotopy, edgeValueHomotopy, comp_lift_assoc, whiskerRight_fst,
      ← Category.assoc (_ ▷ _), whiskerRight_snd, ← h₁]
    rw [← Category.id_comp (snd _ _ ≫ SSet.yonedaEquiv.symm t'.edge)]
    rw [← lift_whiskerLeft_assoc, hρ.family_underlyingFunctor ha]
    rw [lift_whiskerRight_assoc]
    simp
  have he : (MapEdge.component (edgeValueHomotopy hq h t) (ι₀_edgeValueHomotopy h t)
        (ι₁_edgeValueHomotopy h t) ((underlyingObj _ A).as.as)).edge =
      (MapEdge.component (edgeValueHomotopy hq h' t') (ι₀_edgeValueHomotopy h' t')
        (ι₁_edgeValueHomotopy h' t') ((underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom.app _
          ((underlyingObj _ A).as.as))).edge := by
    refine (congrArg (fun H => SSet.yonedaEquiv (CartesianMonoidalCategory.lift
      (SSet.const _) (𝟙 Δ[1]) ≫ H)) hH.symm).trans ?_
    exact HoCat.component_whiskerRight _ _ _
  obtain ⟨w, w', hw⟩ := homMk_eqToHom_conj _ _ he
  rw [hA, hB, hw, comparison_app _ _ _ e (pointValue hq f c) A,
    comparison_app _ _ _ e' (pointValue hq f c') A]
  obtain ⟨⟨v⟩, hv⟩ := A
  have conj : ∀ {𝒳 : Type u} [Category.{u} 𝒳] {x₀ x₁ a a' b b' y₀ y₁ : 𝒳} (m : a ⟶ b)
      (p₀ : x₀ = x₁) (p : x₁ = a') (w : a' = a) (w' : b = b') (p' : b' = y₁) (o : x₀ = a)
      (o' : b = y₀) (u : y₀ = y₁),
      eqToHom p₀ ≫ eqToHom p ≫ (eqToHom w ≫ m ≫ eqToHom w') ≫ eqToHom p' =
        (eqToHom o ≫ m ≫ eqToHom o') ≫ eqToHom u := by
    intros
    subst_vars
    simp
  exact conj _ _ _ _ _ _ _ _ _

end InfinityCat.familyOver
