import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Localizations followed by equivalences

An equivalence `e : L ⟶ C` of quasicategories gives equivalences between the homotopy categories
of `Fun(C, E)` and `Fun(L, E)`, so a localization followed by `e` is a localization at the same
class.

## Main results

* `InfinityCat.isLocalizationAt_comp_of_isEquivalence`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet

namespace InfinityCat.LocalizationExistence

variable {A B E : SSet.{u}}

/-- The homotopy category of maps from `A` to `B`. -/
abbrev hoFun (A B : SSet.{u}) : Cat.{u, u} := hoFunctor.obj ((ihom A).obj B)

/-- Restriction along `f` is composition with the vertex named by `f`. -/
theorem lift_const_comp_comp (f : A ⟶ B) :
    lift (SSet.const (diagramVertex f)) (𝟙 ((ihom B).obj E)) ≫ MonoidalClosed.comp A B E =
      (pre f).app E := by
  apply uncurry_injective
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry, compTranspose_eq, uncurry_pre]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app E) ?_
  have hc : (SSet.const (diagramVertex f) : (ihom B).obj E ⟶ (ihom A).obj B) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ curry (fst A Δ[0] ≫ f) := by
    rw [← SSet.yonedaEquiv.symm_apply_apply (curry (fst A Δ[0] ≫ f)),
      SSet.yonedaEquiv_symm_zero, comp_const]
    rfl
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  rw [hc, whiskerRight_fst, Category.assoc, whiskerRight_fst]
  have h1 : A ◁ lift (SSet.stdSimplex.isTerminalObj₀.from ((ihom B).obj E) ≫
        curry (fst A Δ[0] ≫ f)) (𝟙 ((ihom B).obj E)) ≫
      (α_ A ((ihom A).obj B) ((ihom B).obj E)).inv ≫ fst _ _ =
      A ◁ SSet.stdSimplex.isTerminalObj₀.from ((ihom B).obj E) ≫
        A ◁ curry (fst A Δ[0] ≫ f) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    ext1 <;> simp
  rw [Category.assoc]
  erw [reassoc_of% h1]

/-- Squares in a homotopy category may be read with other names for the vertices and edges. -/
theorem comp_eq_of_edge_eq {X : SSet.{u}} {a b c d a' b' c' d' : X _⦋0⦌} {p : Edge a b}
    {q : Edge b d} {r : Edge a c} {s : Edge c d} {p' : Edge a' b'} {q' : Edge b' d'}
    {r' : Edge a' c'} {s' : Edge c' d'}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) (hr : r.edge = r'.edge)
    (hs : s.edge = s'.edge)
    (h : Truncated.HomotopyCategory.homMk p'.toTruncated ≫
        Truncated.HomotopyCategory.homMk q'.toTruncated =
      Truncated.HomotopyCategory.homMk r'.toTruncated ≫
        Truncated.HomotopyCategory.homMk s'.toTruncated) :
    Truncated.HomotopyCategory.homMk p.toTruncated ≫
        Truncated.HomotopyCategory.homMk q.toTruncated =
      Truncated.HomotopyCategory.homMk r.toTruncated ≫
        Truncated.HomotopyCategory.homMk s.toTruncated := by
  obtain rfl : a = a' := p.src_eq.symm.trans ((congrArg _ hp).trans p'.src_eq)
  obtain rfl : b = b' := p.tgt_eq.symm.trans ((congrArg _ hp).trans p'.tgt_eq)
  obtain rfl : c = c' := r.tgt_eq.symm.trans ((congrArg _ hr).trans r'.tgt_eq)
  obtain rfl : d = d' := q.tgt_eq.symm.trans ((congrArg _ hq).trans q'.tgt_eq)
  obtain rfl := Edge.ext hp
  obtain rfl := Edge.ext hq
  obtain rfl := Edge.ext hr
  obtain rfl := Edge.ext hs
  exact h

/-- Naturally equivalent maps of quasicategories restrict in naturally isomorphic ways. -/
theorem nonempty_iso_hoFunctor_pre [Quasicategory A] [Quasicategory B] [Quasicategory E]
    {f g : A ⟶ B} (hfg : AreNaturallyEquivalent f g) :
    Nonempty ((hoFunctor.map ((pre f).app E)).toFunctor ≅
      (hoFunctor.map ((pre g).app E)).toFunctor) := by
  obtain ⟨h, h₀, h₁, hh⟩ := hfg
  let f' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let g' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk g
  let ε : Edge (X := (ihom A).obj B) (diagramVertex f) (diagramVertex g) :=
    TwoCells.edgeOf (f := f') (g := g') h h₀ h₁
  have hε : ((ihom A).obj B).IsInvertibleEdge ε.edge := by
    refine (isInvertibleEdge_iff_isIso_homMk ε).2 ?_
    have := TwoCells.isIso_twoCell (f := f') (g := g') h h₀ h₁ hh
    obtain ⟨k, hk, hk'⟩ := this.1
    exact ⟨CatEnrichedOrdinary.Hom.base k, congrArg CatEnrichedOrdinary.Hom.base hk,
      congrArg CatEnrichedOrdinary.Hom.base hk'⟩
  let K : (ihom A).obj B ⊗ (ihom B).obj E ⟶ (ihom A).obj E := MonoidalClosed.comp A B E
  have hK : ∀ (k : A ⟶ B) {m : SimplexCategoryᵒᵖ} (z : ((ihom B).obj E).obj m),
      K.app m ((SSet.const (diagramVertex k) :
        (ihom B).obj E ⟶ (ihom A).obj B).app m z, z) = ((pre k).app E).app m z := fun k m z =>
    congrArg (fun φ : (ihom B).obj E ⟶ (ihom A).obj E => φ.app m z) (lift_const_comp_comp k)
  have hσ : ∀ (k : A ⟶ B) (z : ((ihom B).obj E) _⦋1⦌),
      (SSet.const (diagramVertex k) : (ihom B).obj E ⟶ (ihom A).obj B).app (op ⦋1⦌) z =
        (Edge.id (diagramVertex k)).edge := fun k z => by
    change ((ihom A).obj B).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
      ((ihom A).obj B).map (SimplexCategory.σ (0 : Fin 1)).op _
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  have hv : ∀ (k : A ⟶ B) (w : ((ihom B).obj E) _⦋0⦌),
      K.app _ (diagramVertex k, w) = ((pre k).app E).app _ w := fun k w =>
    (congrArg (fun z => K.app _ (z, w)) (const_app_vertex (diagramVertex k) w).symm).trans
      (hK k w)
  let η : ∀ w : ((ihom B).obj E) _⦋0⦌,
      Edge (((pre f).app E).app _ w) (((pre g).app E).app _ w) := fun w =>
    ((pairEdge ε (Edge.id w)).map K).ofEq (hv f w) (hv g w)
  have hη : ∀ w, IsIso (Truncated.HomotopyCategory.homMk (η w).toTruncated) := fun w => by
    refine (isInvertibleEdge_iff_isIso_homMk (η w)).1 (isInvertibleEdge_app K ?_)
    obtain ⟨I⟩ := hε
    let I' : ε.InvStruct := I.ofEq rfl
    exact ⟨Edge.InvStruct.ofEq (hom := pairEdge ε (Edge.id w))
      { inv := pairEdge I'.inv (Edge.id w)
        homInvId := Edge.CompStruct.ofEq (pairCompStruct I'.homInvId (Edge.CompStruct.idCompId w))
          rfl rfl rfl
        invHomId := Edge.CompStruct.ofEq (pairCompStruct I'.invHomId (Edge.CompStruct.idCompId w))
          rfl rfl rfl } rfl⟩
  let comp : ∀ c : hoFun B E, (hoFunctor.map ((pre f).app E)).toFunctor.obj c ≅
      (hoFunctor.map ((pre g).app E)).toFunctor.obj c := fun c =>
    @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk (η c.as.as).toTruncated) (hη _)
  refine ⟨NatIso.ofComponents comp ?_⟩
  intro a b m
  obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
  obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
  obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq m
  refine comp_eq_of_edge_eq (p := p.map ((pre f).app E)) (q := η w') (r := η w)
    (s := p.map ((pre g).app E)) ?_ rfl rfl ?_ (homMk_square K ε p).symm
  · exact (hK f p.edge).symm.trans (congrArg (fun z => K.app (op ⦋1⦌) (z, p.edge)) (hσ f p.edge))
  · exact (hK g p.edge).symm.trans (congrArg (fun z => K.app (op ⦋1⦌) (z, p.edge)) (hσ g p.edge))

/-- Restriction along an equivalence of quasicategories is an equivalence of the homotopy
categories of maps. -/
theorem isEquivalence_hoFunctor_pre [Quasicategory E] {e : A ⟶ B} (he : InfinityCat.IsEquivalence e) :
    (hoFunctor.map ((pre e).app E)).toFunctor.IsEquivalence := by
  obtain ⟨hA, hB, G, h₁, h₂⟩ := he
  obtain ⟨η⟩ := nonempty_iso_hoFunctor_pre (E := E) h₁
  obtain ⟨θ⟩ := nonempty_iso_hoFunctor_pre (E := E) h₂
  have hcomp : ∀ {X Y Z : SSet.{u}} (k : X ⟶ Y) (l : Y ⟶ Z),
      (hoFunctor.map ((pre (k ≫ l)).app E)).toFunctor =
        (hoFunctor.map ((pre l).app E)).toFunctor ⋙ (hoFunctor.map ((pre k).app E)).toFunctor :=
    fun k l => by rw [MonoidalClosed.pre_map]; simp
  have hid : ∀ X : SSet.{u}, (hoFunctor.map ((pre (𝟙 X)).app E)).toFunctor = 𝟭 _ :=
    fun X => by rw [MonoidalClosed.pre_id]; simp
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map ((pre G).app E)).toFunctor
    ((eqToIso (hid B)).symm ≪≫ θ.symm ≪≫ eqToIso (hcomp G e))
    ((eqToIso (hcomp e G)).symm ≪≫ η.symm ≪≫ eqToIso (hid A))

end InfinityCat.LocalizationExistence

namespace InfinityCat

open LocalizationExistence in
/-- A localization followed by an equivalence of quasicategories is a localization at the same
class of edges. -/
theorem isLocalizationAt_comp_of_isEquivalence {X L C : SSet.{u}} {S : X _⦋1⦌ → Prop} {i : X ⟶ L}
    (hi : IsLocalizationAt S i) {e : L ⟶ C} (he : InfinityCat.IsEquivalence e) :
    IsLocalizationAt S (i ≫ e) := by
  refine ⟨fun s hs => isInvertibleEdge_app e (hi.1 s hs), fun E hE => ?_⟩
  obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
  have := isEquivalence_hoFunctor_pre (E := E) he
  have hQ : (hoFunctor.map ((pre (i ≫ e)).app E)).toFunctor =
      (hoFunctor.map ((pre e).app E)).toFunctor ⋙ (hoFunctor.map ((pre i).app E)).toFunctor := by
    rw [MonoidalClosed.pre_map]; simp
  rw [hQ]
  refine ⟨CategoryTheory.Functor.Full.comp _ _, CategoryTheory.Functor.Faithful.comp _ _,
    fun G => Iff.trans ?_ (hess G)⟩
  constructor
  · rintro ⟨Y, ⟨m⟩⟩
    exact ⟨_, ⟨m⟩⟩
  · rintro ⟨Y, ⟨m⟩⟩
    exact ⟨_, ⟨((hoFunctor.map ((pre i).app E)).toFunctor.mapIso
      ((hoFunctor.map ((pre e).app E)).toFunctor.objObjPreimageIso Y)) ≪≫ m⟩⟩

end InfinityCat
