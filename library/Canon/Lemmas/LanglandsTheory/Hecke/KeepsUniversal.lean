import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.LanglandsTheory.Family.HomotopyColours
import Canon.Lemmas.LanglandsTheory.Hecke.FactorsIsoNatural
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.Hecke.TensorBaseChangeOne

/-!
# Base change and the projection formula at one index

A family of changes has base change with the projection formula at an index when it keeps
universal arrows of that index and the map changed satisfies the projection formula.  Both pass
along isomorphisms of spaces over the base.

## Main definitions and results

* `LanglandsTheory.Hecke.KeepsProjection`: the projection formula of a map of spaces.
* `LanglandsTheory.Hecke.ChangeFamily.KeepsUniversal`: base change at an index.
* `LanglandsTheory.Hecke.ChangeFamily.keepsTensor_of_keepsUniversal`
* `LanglandsTheory.Hecke.ChangeFamily.keepsUniversal_of_iso`,
  `LanglandsTheory.Hecke.keepsProjection_of_iso`: transfer along isomorphisms.
-/

universe w u u' v v'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LanglandsTheory.Hecke

/-- Along monoidal equivalences in a monoidal square, universal arrows tensored with values stay
universal when they do on the other side. -/
theorem isUniversalArrowTo_whiskerRight_of_square {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C']
    [MonoidalCategory D'] {Φ : C ⥤ D} {Φ' : C' ⥤ D'} {Q : C ⥤ C'} {Q' : D ⥤ D'} [Φ.Monoidal]
    [Φ'.Monoidal] [Q.Monoidal] [Q'.Monoidal] [Q.IsEquivalence] [Q'.IsEquivalence]
    (e : Φ ⋙ Q' ≅ Q ⋙ Φ') [NatTrans.IsMonoidal e.hom]
    (h : ∀ {A : D'} {R : C'} (v : A ⟶ Φ'.obj R), Φ'.IsUniversalArrowTo v →
      ∀ B, Φ'.IsUniversalArrowTo (v ▷ Φ'.obj B ≫ μ Φ' R B))
    {A : D} {R : C} {v : A ⟶ Φ.obj R} (hv : Φ.IsUniversalArrowTo v) (B : C) :
    Φ.IsUniversalArrowTo (v ▷ Φ.obj B ≫ μ Φ R B) := by
  have hv' : Φ'.IsUniversalArrowTo (Q'.map v ≫ e.hom.app R) :=
    (Functor.IsUniversalArrowTo.map_equivalence_iff e v).2 hv
  refine (Functor.IsUniversalArrowTo.map_equivalence_iff e _).1 ?_
  have key : Q'.map (v ▷ Φ.obj B ≫ μ Φ R B) ≫ e.hom.app (R ⊗ B) =
      (δ Q' A (Φ.obj B) ≫ Q'.obj A ◁ e.hom.app B) ≫
        ((Q'.map v ≫ e.hom.app R) ▷ Φ'.obj (Q.obj B) ≫ μ Φ' (Q.obj R) (Q.obj B)) ≫
          Φ'.map (μ Q R B) := by
    simp only [Functor.map_comp, Category.assoc, map_μ_comp_square e,
      MonoidalCategory.tensorHom_def]
    dsimp only [Functor.comp_obj]
    rw [← δ_natural_left_assoc]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
  rw [key, Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact h _ hv' _

/-- Universality in one face of a cube of equivalences gives it in the opposite one, for arrows
that correspond along the sides. -/
theorem isUniversalArrowTo_of_cube {K M K' M' T S : Type*} [Category* K] [Category* M]
    [Category* K'] [Category* M'] [Category* T] [Category* S] {G : M ⥤ K} {G' : M' ⥤ K'}
    {EK : K ⥤ K'} {EM : M ⥤ M'} [EK.IsEquivalence] [EM.IsEquivalence] (sB : G ⋙ EK ≅ EM ⋙ G')
    {R : T ⥤ M} {R' : S ⥤ M'} {ET : T ⥤ S} (sR : R ⋙ EM ≅ ET ⋙ R') {Z : T} {a : K} {b : K'}
    (iA : EK.obj a ≅ b) {θ : a ⟶ G.obj (R.obj Z)} {θ' : b ⟶ G'.obj (R'.obj (ET.obj Z))}
    (hu : G'.IsUniversalArrowTo θ')
    (e : (EK.map θ ≫ sB.hom.app (R.obj Z)) ≫ G'.map (sR.hom.app Z) = iA.hom ≫ θ') :
    G.IsUniversalArrowTo θ := by
  refine (Functor.IsUniversalArrowTo.map_equivalence_iff sB θ).1
    ((Functor.IsUniversalArrowTo.postcomp_iff (sR.hom.app Z) _).1 ?_)
  rw [e]
  exact (Functor.IsUniversalArrowTo.precomp_iff iA.hom _).2 hu

/-- A composite mapped along a strict square, read up to equalities of objects. -/
theorem val_eq_of_square {C₁ C₂ C₁' C₂' C₃' : Type*} [Category* C₁] [Category* C₂] [Category* C₁']
    [Category* C₂'] [Category* C₃'] {L : C₁ ⥤ C₂} {V : C₂ ⥤ C₂'} {S : C₁ ⥤ C₁'}
    {L' : C₁' ⥤ C₂'} {G : C₃' ⥤ C₂'} (hsq : L ⋙ V = S ⋙ L') {a b : C₁} (η : a ⟶ b) {d : C₂}
    (c : L.obj b ⟶ d) {θ : L.obj a ⟶ d} (hθ : θ = L.map η ≫ c) {b' : C₁'}
    (eP : S.obj b = b') {sP : S.obj b ⟶ b'} (hP : sP = eqToHom eP) {u v : C₃'} (eR : u = v)
    {sR : u ⟶ v} (hR : sR = eqToHom eR) (eB : V.obj d = G.obj u) {sB : V.obj d ⟶ G.obj u}
    (hB : sB = eqToHom eB) (eL : V.obj (L.obj a) = L'.obj (S.obj a))
    {sL : V.obj (L.obj a) ⟶ L'.obj (S.obj a)} (hL : sL = eqToHom eL)
    (c' : L'.obj b' ⟶ G.obj v) (e₀ : V.obj (L.obj b) = L'.obj b') (e₁ : G.obj v = V.obj d)
    (hc : V.map c = eqToHom e₀ ≫ c' ≫ eqToHom e₁) :
    (V.map θ ≫ sB) ≫ G.map sR = sL ≫ L'.map (S.map η ≫ sP) ≫ c' := by
  subst hθ hP hR hB hL eP eR
  have hn := Functor.congr_hom hsq η
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp [hc, hn]

/-- An arrow mapped to a composite with equalities, read along equal functors. -/
theorem map_eq_of_eq {T S A A' K K' M M' : Type*} [Category* T] [Category* S] [Category* A]
    [Category* A'] [Category* K] [Category* K'] [Category* M] [Category* M']
    {V fV : K ⥤ K'} {L fL : A ⥤ K} {P fP : T ⥤ A} {G fG : M ⥤ K} {R fR : T ⥤ M}
    {L' fL' : A' ⥤ K'} {P' fP' : S ⥤ A'} {G' fG' : M' ⥤ K'} {R' fR' : S ⥤ M'} {W fW : T ⥤ S}
    (hV : V = fV) (hL : L = fL) (hP : P = fP) (hG : G = fG) (hR : R = fR) (hL' : L' = fL')
    (hP' : P' = fP') (hG' : G' = fG') (hR' : R' = fR') (hW : W = fW) {Z : T}
    {c : L.obj (P.obj Z) ⟶ G.obj (R.obj Z)} {cf : fL.obj (fP.obj Z) ⟶ fG.obj (fR.obj Z)}
    (hc : c ≍ cf) {c' : L'.obj (P'.obj (W.obj Z)) ⟶ G'.obj (R'.obj (W.obj Z))}
    {cf' : fL'.obj (fP'.obj (fW.obj Z)) ⟶ fG'.obj (fR'.obj (fW.obj Z))} (hc' : c' ≍ cf')
    (h : ∀ e₀ e₁, fV.map cf = eqToHom e₀ ≫ cf' ≫ eqToHom e₁) :
    ∀ e₀ e₁, V.map c = eqToHom e₀ ≫ c' ≫ eqToHom e₁ := by
  subst hV hL hP hG hR hL' hP' hG' hR' hW hc hc'
  exact h

section Colours

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P')

/-- Maps of categories of operators inverse to each other give inverse functors of colours. -/
theorem isEquivalence_colourFunctor (R : OperatorMap P P') (R' : OperatorMap P' P)
    (h : R.comp R' = OperatorMap.id P) (h' : R'.comp R = OperatorMap.id P') :
    (colourFunctor hP hP' R).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (colourFunctor hP hP' R) (colourFunctor hP' hP R')
    ((colourFunctorId hP).symm ≪≫ colourFunctorCongr hP hP h.symm ≪≫
      colourFunctorComp hP hP' hP R R')
    ((colourFunctorComp hP' hP hP' R' R).symm ≪≫ colourFunctorCongr hP' hP' h' ≪≫
      colourFunctorId hP')).isEquivalence_functor

variable {EA : Type u} [Category.{v} EA] {PA : EA ⥤ FinPtd.{w}} {hA : IsOperatorCategory PA}
  {EM : Type u} [Category.{v} EM] {PM : EM ⥤ FinPtd.{w}} {hM : IsOperatorCategory PM}
  {EA' : Type u} [Category.{v} EA'] {PA' : EA' ⥤ FinPtd.{w}} {hA' : IsOperatorCategory PA'}
  {EM' : Type u} [Category.{v} EM'] {PM' : EM' ⥤ FinPtd.{w}} {hM' : IsOperatorCategory PM'}
  {ET : Type u} [Category.{v} ET] {PT : ET ⥤ FinPtd.{w}} {hT : IsOperatorCategory PT}
  {ET' : Type u} [Category.{v} ET'] {PT' : ET' ⥤ FinPtd.{w}} {hT' : IsOperatorCategory PT'}
  {EK : Type u} [Category.{v} EK] {PK : EK ⥤ FinPtd.{w}} {hK : IsOperatorCategory PK}
  {EK' : Type u} [Category.{v} EK'] {PK' : EK' ⥤ FinPtd.{w}} {hK' : IsOperatorCategory PK'}
  {L : OperatorMap PA PK} {V : OperatorMap PK PK'} {S : OperatorMap PA PA'}
  {L' : OperatorMap PA' PK'} {G : OperatorMap PM PK} {G' : OperatorMap PM' PK'}
  {U : OperatorMap PM PM'} {R : OperatorMap PT PM} {R' : OperatorMap PT' PM'}
  {W : OperatorMap PT PT'} {P₁ : OperatorMap PT PA} {P₁' : OperatorMap PT' PA'}

/-- **Universality passes through a cube of equivalences** from an arrow that is a pullback
followed by a correspondence to the one in the opposite face. -/
theorem isUniversalArrowTo_of_operator_cube [(colourFunctor hK hK' V).IsEquivalence]
    [(colourFunctor hM hM' U).IsEquivalence]
    (sL : colourFunctor hA hK L ⋙ colourFunctor hK hK' V ≅
      colourFunctor hA hA' S ⋙ colourFunctor hA' hK' L')
    (sB : colourFunctor hM hK G ⋙ colourFunctor hK hK' V ≅
      colourFunctor hM hM' U ⋙ colourFunctor hM' hK' G')
    (sR : colourFunctor hT hM R ⋙ colourFunctor hM hM' U ≅
      colourFunctor hT hT' W ⋙ colourFunctor hT' hM' R')
    (sP : colourFunctor hT hA P₁ ⋙ colourFunctor hA hA' S ≅
      colourFunctor hT hT' W ⋙ colourFunctor hT' hA' P₁')
    (hsq : L.functor ⋙ V.functor = S.functor ⋙ L'.functor)
    {A : Colour PA} {Z : Colour PT} {η : A ⟶ P₁.colour Z}
    {θ : L.colour A ⟶ G.colour (R.colour Z)}
    {θ' : L'.colour ((colourFunctor hA hA' S).obj A) ⟶
      G'.colour (R'.colour ((colourFunctor hT hT' W).obj Z))}
    (hu : (colourFunctor hM' hK' G').IsUniversalArrowTo
      (M := L'.colour ((colourFunctor hA hA' S).obj A))
      (N := R'.colour ((colourFunctor hT hT' W).obj Z)) θ')
    {c : L.functor.obj (P₁.functor.obj Z.1) ⟶ G.functor.obj (R.functor.obj Z.1)}
    (hθ : θ.1 = L.functor.map η.1 ≫ c)
    {c' : L'.functor.obj (P₁'.functor.obj (W.functor.obj Z.1)) ⟶
      G'.functor.obj (R'.functor.obj (W.functor.obj Z.1))}
    (hθ' : θ'.1 = L'.functor.map
      ((colourFunctor hA hA' S).map (X := A) (Y := P₁.colour Z) η ≫ sP.hom.app Z).1 ≫ c')
    (hP : ∃ e, (sP.hom.app Z).1 = eqToHom e) (hR : ∃ e, (sR.hom.app Z).1 = eqToHom e)
    (hB : ∃ e, (sB.hom.app (R.colour Z)).1 = eqToHom e)
    (hL : ∃ e, (sL.hom.app A).1 = eqToHom e)
    (hc : ∀ e₀ e₁, V.functor.map c = eqToHom e₀ ≫ c' ≫ eqToHom e₁) :
    (colourFunctor hM hK G).IsUniversalArrowTo (M := L.colour A) (N := R.colour Z) θ := by
  obtain ⟨eP, hP⟩ := hP
  obtain ⟨eR, hR⟩ := hR
  obtain ⟨eB, hB⟩ := hB
  obtain ⟨eL, hL⟩ := hL
  refine isUniversalArrowTo_of_cube sB sR (Z := Z) (sL.app A) hu (Subtype.ext ?_)
  change (V.functor.map θ.1 ≫ (sB.hom.app (R.colour Z)).1) ≫ G'.functor.map (sR.hom.app Z).1 =
    (sL.hom.app A).1 ≫ θ'.1
  rw [hθ']
  exact val_eq_of_square hsq η.1 c hθ eP hP eR hR eB hB eL hL c'
    ((Functor.congr_obj hsq _).trans (congrArg L'.functor.obj eP))
    ((congrArg G'.functor.obj eR.symm).trans eB.symm) (hc _ _)

end Colours

variable {B K M E : SSet.{w}} {k : K ⟶ B} {m : M ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]
  [Quasicategory (B ⊗ NFin.{w})]

/-- The projection formula of a map of spaces: universal arrows to pullback along it stay
universal after tensoring with pullbacks. -/
def KeepsProjection (hq : IsCoCartesianFamily p) (t : K ⟶ M) (ht : t ≫ m = k) : Prop :=
  ∀ {A : Colours (isOperatorCategory_sectionsIndex hq k)}
    {Z : Colours (isOperatorCategory_sectionsIndex hq m)} (u : A ⟶ (colourSections hq t ht).obj Z),
    (colourSections hq t ht).IsUniversalArrowTo u →
      ∀ W, (colourSections hq t ht).IsUniversalArrowTo
        (u ▷ (colourSections hq t ht).obj W ≫ μ (colourSections hq t ht) Z W)

variable (hq : IsCoCartesianFamily p)

section Squares

variable {K₁ K₂ K₃ K₄ : SSet.{w}} {a₁ : K₁ ⟶ B} {a₂ : K₂ ⟶ B} {a₃ : K₃ ⟶ B} {a₄ : K₄ ⟶ B}
  {f : K₂ ⟶ K₁} {hf : f ≫ a₁ = a₂} {g : K₄ ⟶ K₂} {hg : g ≫ a₂ = a₄} {f' : K₄ ⟶ K₃}
  {hf' : f' ≫ a₃ = a₄} {g' : K₃ ⟶ K₁} {hg' : g' ≫ a₁ = a₃}

/-- A commutative square of spaces gives equal composites of pullbacks. -/
theorem sectionsOperatorMap_square (h : g ≫ f = f' ≫ g') :
    (sectionsOperatorMap hq f hf).comp (sectionsOperatorMap hq g hg) =
      (sectionsOperatorMap hq g' hg').comp (sectionsOperatorMap hq f' hf') :=
  OperatorMap.ext' ((sectionsFunctor_comp p _ _ _ _).trans
    ((sectionsFunctor_congr p h _ _).trans (sectionsFunctor_comp p _ _ _ _).symm))

/-- The isomorphism of colours of a commutative square of spaces. -/
def coloursSquare (h : g ≫ f = f' ≫ g') :
    colourSections hq f hf ⋙ colourSections hq g hg ≅
      colourSections hq g' hg' ⋙ colourSections hq f' hf' :=
  (colourFunctorComp _ _ _ _ _).symm ≪≫
    colourFunctorCongr _ _ (sectionsOperatorMap_square hq h) ≪≫ colourFunctorComp _ _ _ _ _

/-- Its components are equalities. -/
theorem coloursSquare_app (h : g ≫ f = f' ≫ g')
    (x : Colours (isOperatorCategory_sectionsIndex hq a₁)) :
    ∃ e, ((coloursSquare hq (hf := hf) (hg := hg) (hg' := hg') (hf' := hf') h).hom.app x).1 =
      eqToHom e := by
  refine ⟨congrArg (fun R : OperatorMap (sectionsIndex p a₁) (sectionsIndex p a₄) =>
    R.functor.obj x.1) (sectionsOperatorMap_square hq h), ?_⟩
  refine Eq.trans ?_ (colourHom_eqToHom_val hq
    (congrArg (fun R => (colourFunctor (isOperatorCategory_sectionsIndex hq a₁)
      (isOperatorCategory_sectionsIndex hq a₄) R).obj x) (sectionsOperatorMap_square hq h)))
  refine congrArg Subtype.val ?_
  rw [← colourFunctorCongr_app (h := sectionsOperatorMap_square hq h)]
  exact (Category.id_comp _).trans (Category.comp_id _)

instance (h : g ≫ f = f' ≫ g') :
    NatTrans.IsMonoidal (coloursSquare hq (hf := hf) (hg := hg) (hg' := hg') (hf' := hf') h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp _ _ _ _ _).inv ≫
    (colourFunctorCongr _ _ _).hom ≫ (colourFunctorComp _ _ _ _ _).hom))

end Squares

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- Pullback to an isomorphic space is an equivalence of colours. -/
theorem isEquivalence_colourSections_of_iso {K K' : SSet.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
    (e : K' ≅ K) (he : e.hom ≫ a = a') : (colourSections hq e.hom he).IsEquivalence :=
  isEquivalence_colourFunctor _ _ _ (sectionsOperatorMap hq e.inv (iso_inv_base e he))
    (OperatorMap.ext' (sectionsFunctor_hom_inv p e he))
    (OperatorMap.ext' (sectionsFunctor_inv_hom p e he))

variable {hq} in
/-- **The projection formula passes along isomorphisms of spaces.** -/
theorem keepsProjection_of_iso {K' M' : SSet.{w}} {k' : K' ⟶ B} {m' : M' ⟶ B} {t : K ⟶ M}
    {ht : t ≫ m = k} (i : K' ≅ K) (hi : i.hom ≫ k = k') (j : M' ≅ M) (hj : j.hom ≫ m = m')
    {t' : K' ⟶ M'} {ht' : t' ≫ m' = k'} (h : i.hom ≫ t = t' ≫ j.hom)
    (hP : KeepsProjection hq t' ht') : KeepsProjection hq t ht := by
  have := isEquivalence_colourSections_of_iso hq i hi
  have := isEquivalence_colourSections_of_iso hq j hj
  intro A Z u hu W
  exact isUniversalArrowTo_whiskerRight_of_square
    (coloursSquare hq (hf := ht) (hg := hi) (hg' := hj) (hf' := ht') h) (fun v hv => hP v hv) hu W

omit [Quasicategory B] in
/-- The component of the isomorphism of a change, unfolded. -/
theorem ChangeFamily.compare_def {n : ℕ} (F : ChangeFamily k m n) (hp : IsCoCartesianFibration p)
    (i : Fin n) (z : SectionsHo p (F.tgtBase i)) :
    F.compare hp i z = (F.iso hp i).hom.app z := by
  unfold ChangeFamily.compare
  rfl

/-- At an index of a family of changes universal arrows, pulled back along the square, are
universal: base change. -/
def ChangeFamily.KeepsUniversal {n : ℕ} (F : ChangeFamily k m n) (hq : IsCoCartesianFamily p)
    (i : Fin n) : Prop :=
  ∀ (A : Colour (sectionsIndex p (F.srcBase i))) (Z : Colour (sectionsIndex p (F.tgtBase i)))
    (η : A ⟶ (sectionsOperatorMap hq (F.push i) (F.push_over i)).colour Z),
    (colourSections hq (F.push i) (F.push_over i)).IsUniversalArrowTo (M := A) (N := Z) η →
    ∀ η' : (sectionsOperatorMap hq (F.left i) (F.left_over i)).colour A ⟶
        (sectionsOperatorMap hq F.base F.base_over).colour
          ((sectionsOperatorMap hq (F.right i) (F.right_over i)).colour Z),
      η'.1 = (sectionsFunctor p (F.left i) (F.left_over i)).map η.1 ≫ F.compare hq.1 i Z.1 →
      (colourSections hq F.base F.base_over).IsUniversalArrowTo η'

variable {hq}

/-- **Base change with the projection formula** from base change and the projection formula. -/
theorem ChangeFamily.keepsTensor_of_keepsUniversal {n : ℕ} {F : ChangeFamily k m n} {i : Fin n}
    (hU : F.KeepsUniversal hq i) (hP : KeepsProjection hq F.base F.base_over) :
    F.KeepsTensor hq i :=
  fun A Z η hη η' h' W => hP η' (hU A Z η hη η' h') W

variable {K' M' : SSet.{w}} {k' : K' ⟶ B} {m' : M' ⟶ B} {n n' : ℕ}

omit [Quasicategory B] in
/-- The isomorphism of a change, pulled back along isomorphisms of spaces, is that of the
isomorphic change. -/
theorem ChangeFamily.map_compare {F : ChangeFamily k m n} {i : Fin n} {F' : ChangeFamily k' m' n'}
    {i' : Fin n'} (eK : K' ≅ K) (hk : eK.hom ≫ k = k') (eT : F'.tgt i' ≅ F.tgt i)
    (ht : eT.hom ≫ F.tgtBase i = F'.tgtBase i')
    (hpath : eK.hom ▷ Δ[1] ≫ F.path i = F'.path i' ≫ eT.hom)
    (Z : SectionsHo p (F.tgtBase i))
    (e₀ : (sectionsFunctor p eK.hom hk).obj ((sectionsFunctor p (F.left i) (F.left_over i)).obj
        ((sectionsFunctor p (F.push i) (F.push_over i)).obj Z)) =
      (sectionsFunctor p (F'.left i') (F'.left_over i')).obj
        ((sectionsFunctor p (F'.push i') (F'.push_over i')).obj
          ((sectionsFunctor p eT.hom ht).obj Z)))
    (e₁ : (sectionsFunctor p F'.base F'.base_over).obj
        ((sectionsFunctor p (F'.right i') (F'.right_over i')).obj
          ((sectionsFunctor p eT.hom ht).obj Z)) =
      (sectionsFunctor p eK.hom hk).obj ((sectionsFunctor p F.base F.base_over).obj
        ((sectionsFunctor p (F.right i) (F.right_over i)).obj Z))) :
    (sectionsFunctor p eK.hom hk).map (F.compare hq.1 i Z) =
      eqToHom e₀ ≫ F'.compare hq.1 i' ((sectionsFunctor p eT.hom ht).obj Z) ≫ eqToHom e₁ := by
  have := isEquivalence_sectionsFunctor_fst hq.1 k
  have := isEquivalence_sectionsFunctor_fst hq.1 k'
  have hb : eK.hom ▷ Δ[1] ≫ fst _ _ ≫ k = fst _ _ ≫ k' := by
    rw [whiskerRight_fst_assoc, hk]
  have hι₀ : eK.hom ≫ ι₀ = ι₀ ≫ eK.hom ▷ Δ[1] := (ι₀_comp _).symm
  have hι₁ : eK.hom ≫ ι₁ = ι₁ ≫ eK.hom ▷ Δ[1] := (ι₁_comp _).symm
  exact map_comp_factorsIso_natural (sectionsFunctor_fst_ends p k) (sectionsFunctor_fst_ends p k')
    (S₁ := sectionsFunctor p eK.hom hk) (S := sectionsFunctor p (eK.hom ▷ Δ[1]) hb)
    (S₂ := sectionsFunctor p eT.hom ht) (V := sectionsFunctor p eK.hom hk)
    ((sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p (whiskerRight_fst _ _) _ _
      ).trans (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p hι₀ _ _).trans
      (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p hι₁ _ _).trans
      (sectionsFunctor_comp p _ _ _ _).symm))
    ((sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p hpath _ _).trans
      (sectionsFunctor_comp p _ _ _ _).symm))
    (F.path_comp_left p i) (F.path_comp_right p i) (F'.path_comp_left p i')
    (F'.path_comp_right p i') (F.iso hq.1 i) (F.iso_def hq.1 i) (F'.iso hq.1 i')
    (F'.iso_def hq.1 i') Z (F.compare hq.1 i Z) (F.compare_def hq.1 i Z)
    (F'.compare hq.1 i' _) (F'.compare_def hq.1 i' _) e₀ e₁

/-- **Base change passes along isomorphisms of spaces.** -/
theorem ChangeFamily.keepsUniversal_of_iso {F : ChangeFamily k m n} {i : Fin n}
    {F' : ChangeFamily k' m' n'} {i' : Fin n'} (eK : K' ≅ K) (hk : eK.hom ≫ k = k')
    (eM : M' ≅ M) (hm : eM.hom ≫ m = m') (eS : F'.src i' ≅ F.src i)
    (hs : eS.hom ≫ F.srcBase i = F'.srcBase i') (eT : F'.tgt i' ≅ F.tgt i)
    (ht : eT.hom ≫ F.tgtBase i = F'.tgtBase i') (hbase : eK.hom ≫ F.base = F'.base ≫ eM.hom)
    (hleft : eK.hom ≫ F.left i = F'.left i' ≫ eS.hom)
    (hpush : eS.hom ≫ F.push i = F'.push i' ≫ eT.hom)
    (hright : eM.hom ≫ F.right i = F'.right i' ≫ eT.hom)
    (hpath : eK.hom ▷ Δ[1] ≫ F.path i = F'.path i' ≫ eT.hom)
    (h : F'.KeepsUniversal hq i') : F.KeepsUniversal hq i := by
  have := isEquivalence_colourSections_of_iso hq eK hk
  have := isEquivalence_colourSections_of_iso hq eM hm
  have := isEquivalence_colourSections_of_iso hq eS hs
  have := isEquivalence_colourSections_of_iso hq eT ht
  intro A Z η hη η' h'
  let sP := coloursSquare hq (hf := F.push_over i) (hg := hs) (hg' := ht)
    (hf' := F'.push_over i') hpush
  let sB := coloursSquare hq (hf := F.base_over) (hg := hk) (hg' := hm) (hf' := F'.base_over) hbase
  let sR := coloursSquare hq (hf := F.right_over i) (hg := hm) (hg' := ht)
    (hf' := F'.right_over i') hright
  let sL := coloursSquare hq (hf := F.left_over i) (hg := hk) (hg' := hs)
    (hf' := F'.left_over i') hleft
  let η₁ : (colourSections hq eS.hom hs).obj A ⟶ (colourSections hq (F'.push i')
      (F'.push_over i')).obj ((colourSections hq eT.hom ht).obj Z) :=
    (colourSections hq eS.hom hs).map η ≫ sP.hom.app Z
  have hη₁ : (colourSections hq (F'.push i') (F'.push_over i')).IsUniversalArrowTo η₁ :=
    (Functor.IsUniversalArrowTo.map_equivalence_iff sP η).2 hη
  have hl := LanglandsTheory.Hecke.isHomLift_map
    (sectionsFunctor_index p (F'.left i') (F'.left_over i')) η₁.2
  let η₁' : (sectionsOperatorMap hq (F'.left i') (F'.left_over i')).colour
      ((colourSections hq eS.hom hs).obj A) ⟶
      (sectionsOperatorMap hq F'.base F'.base_over).colour
        ((sectionsOperatorMap hq (F'.right i') (F'.right_over i')).colour
          ((colourSections hq eT.hom ht).obj Z)) :=
    ⟨_, isHomLift_comp_id (sectionsIndex p k') hl
      (F'.isHomLift_iso (hq := hq) i' ((colourSections hq eT.hom ht).obj Z))⟩
  have hu := h _ _ η₁ hη₁ η₁' rfl
  exact isUniversalArrowTo_of_operator_cube sL sB sR sP
    (congrArg OperatorMap.functor (sectionsOperatorMap_square hq (hf := F.left_over i) (hg := hk)
      (hg' := hs) (hf' := F'.left_over i') hleft))
    (η := η) (c := F.compare hq.1 i Z.1) hu h' rfl (coloursSquare_app hq hpush Z) (coloursSquare_app hq hright Z)
    (coloursSquare_app hq hbase _) (coloursSquare_app hq hleft A)
    (map_eq_of_eq (sectionsOperatorMap_functor hq _ _) (sectionsOperatorMap_functor hq _ _)
      (sectionsOperatorMap_functor hq _ _) (sectionsOperatorMap_functor hq _ _)
      (sectionsOperatorMap_functor hq _ _) (sectionsOperatorMap_functor hq _ _)
      (sectionsOperatorMap_functor hq _ _) (sectionsOperatorMap_functor hq _ _)
      (sectionsOperatorMap_functor hq _ _) (sectionsOperatorMap_functor hq _ _)
      HEq.rfl HEq.rfl
      fun e₀ e₁ => ChangeFamily.map_compare (hq := hq) eK hk eT ht hpath Z.1 e₀ e₁)

end LanglandsTheory.Hecke
