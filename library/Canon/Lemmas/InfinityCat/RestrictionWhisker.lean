import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Restriction along a universal functor is bijective on 2-cells

A universal property of a functor `β : A ⟶ T` says that restriction along it is an equivalence
from a full subcategory of `Fun(T, E)` to one of `Fun(A, E)`.  Whiskering with `β` is then
bijective on the 2-cells of the homotopy 2-category between functors in the first subcategory,
as a full subcategory of a quasicategory is one of the homotopy category too.

## Main results

* `InfinityCat.bijective_map_ι_fullSubcomplex`: full subcategories are full on homotopy categories.
* `InfinityCat.TwoCells.bijective_whiskerLeft_of_isEquivalence`: the bijection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

namespace InfinityCat

open LocalizationExistence in
/-- The inclusion of a full subcategory is fully faithful on homotopy categories. -/
theorem bijective_map_ι_fullSubcomplex {X : SSet.{u}} [Quasicategory X] {P : Set (X _⦋0⦌)}
    (a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (fullSubcomplex X P : SSet.{u})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map (fullSubcomplex X P).ι)).map m := by
  refine ⟨fun m m' h => ?_, fun m => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    replace h := (mapHomotopyCategory_homMk _ e.toTruncated).symm.trans
      (h.trans (mapHomotopyCategory_homMk _ e'.toTruncated))
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fullSubcomplex X P).ι) (Edge.id b.1)
      (e'.map (fullSubcomplex X P).ι)).2 (by
        exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
          ((Category.comp_id _).trans h))
    obtain ⟨t⟩ : Nonempty (Edge.CompStruct e (Edge.id b) e') :=
      ⟨Edge.CompStruct.mk ⟨s.simplex, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
        (s.d₂ ▸ e.edge.2) (s.d₀ ▸ (Edge.id b).edge.2)⟩
        (Subtype.ext s.d₂) (Subtype.ext s.d₀) (Subtype.ext s.d₁)⟩
    have := (TwoCells.nonempty_compStruct_iff e (Edge.id b) e').1 ⟨t⟩
    exact ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)).trans this
  · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := X) (x := a.1) (y := b.1) m
    refine ⟨HomotopyCategory.homMk (Edge.mk (X := (fullSubcomplex X P : SSet.{u})) ⟨e.edge,
      mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 a.2)
        ((vertex_mem_fullSubcomplex_iff _).1 b.2)⟩ (Subtype.ext e.src_eq)
          (Subtype.ext e.tgt_eq)).toTruncated, ?_⟩
    exact (mapHomotopyCategory_homMk _ _).trans he

namespace TwoCells

attribute [local instance] homCategoryQCat

/-- The simplex of a map is its transpose. -/
theorem funSimplex_eq_yonedaEquiv_curry {X Y : SSet.{u}} {n : ℕ} (h : X ⊗ Δ[n] ⟶ Y) :
    funSimplex h = SSet.yonedaEquiv (MonoidalClosed.curry h) := by
  apply Functor.functorHom_ext
  intro d f
  ext x
  simp [funSimplex, MonoidalClosed.curry, SSet.yonedaEquiv, Adjunction.homEquiv, ihom.adjunction,
    Closed.adj, FunctorToTypes.adj, uliftYonedaEquiv, FunctorToTypes.rightAdj]
  refine congrArg (h.app d) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  exact (Category.comp_id f.unop).symm

/-- Restriction sends the simplex of a map to that of the restricted map. -/
theorem pre_app_funSimplex {X X' Y : SSet.{u}} {n : ℕ} (k : X' ⟶ X) (h : X ⊗ Δ[n] ⟶ Y) :
    ((pre k).app Y).app _ (funSimplex h) = funSimplex ((k ▷ Δ[n]) ≫ h) :=
  ((congrArg _ (funSimplex_eq_yonedaEquiv_curry h)).trans
    (SSet.pre_app_yonedaEquiv_curry k h)).trans (funSimplex_eq_yonedaEquiv_curry _).symm

/-- The class of the image of an edge under two maps, read between equal vertices. -/
theorem conj_map_map_homMk {X Y Z : SSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) {x y : X _⦋0⦌}
    (e : SSet.Edge x y) {z z' : Z _⦋0⦌} (p : z = ψ.app _ (φ.app _ x))
    (q : ψ.app _ (φ.app _ y) = z') (e' : SSet.Edge z z')
    (h : ψ.app _ (φ.app _ e.edge) = e'.edge) :
    eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj Z)) p) ≫
        (mapHomotopyCategory ((truncation 2).map ψ)).map
          ((mapHomotopyCategory ((truncation 2).map φ)).map
            (HomotopyCategory.homMk e.toTruncated)) ≫
        eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj Z)) q) =
      HomotopyCategory.homMk e'.toTruncated := by
  subst p q
  obtain rfl : e' = (e.map φ).map ψ := SSet.Edge.ext h.symm
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((congrArg _ (mapHomotopyCategory_homMk _ _)).trans (mapHomotopyCategory_homMk _ _)))

/-- **Whiskering with a universal functor is bijective.**  If restriction along `β` is an
equivalence from the full subcategory of `Fun(T, E)` on `P` to that of `Fun(A, E)` on `Q`, then
whiskering with `β` is bijective on 2-cells between functors in `P`. -/
theorem bijective_whiskerLeft_of_isEquivalence {A T E : SSet.QCat.{u}} (β : A ⟶ T)
    {P : Set (((ihom T.obj).obj E.obj) _⦋0⦌)} {Q : Set (((ihom A.obj).obj E.obj) _⦋0⦌)}
    (R : (fullSubcomplex _ P : SSet.{u}) ⟶ fullSubcomplex _ Q)
    (hR : R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre β.hom).app E.obj)
    (hRe : IsEquivalence R) {f g : T ⟶ E} (hf : vertex f ∈ P) (hg : vertex g ∈ P) :
    Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft β m := by
  have : Quasicategory E.obj := E.property
  let a : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌ :=
    ⟨vertex f, (vertex_mem_fullSubcomplex_iff _).2 hf⟩
  let b : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌ :=
    ⟨vertex g, (vertex_mem_fullSubcomplex_iff _).2 hg⟩
  have hR₀ : Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
      (fullSubcomplex _ P : SSet.{u})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map R)).map m := by
    have : (mapHomotopyCategory ((truncation 2).map R)).IsEquivalence :=
      isEquivalence_hoFunctor_map hRe
    exact ⟨(mapHomotopyCategory ((truncation 2).map R)).map_injective,
      (mapHomotopyCategory ((truncation 2).map R)).map_surjective⟩
  have hι := bijective_map_ι_fullSubcomplex (R.app _ a) (R.app _ b)
  let lift' (e : SSet.Edge (X := (ihom T.obj).obj E.obj) (vertex f) (vertex g)) : SSet.Edge a b :=
    Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e hf hg⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  have hpre : ∀ (k : T ⟶ E) (v : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌), v.1 = vertex k →
      (fullSubcomplex _ Q).ι.app _ (R.app _ v) = vertex (β ≫ k) := by
    intro k v hv
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply,
      show (fullSubcomplex _ P).ι.app _ v = vertex k from hv, vertex_eq, pre_app_funSimplex,
      whiskerRight_fst_assoc]
    exact (vertex_eq _).symm
  have key : ∀ (c : T.obj ⊗ Δ[1] ⟶ E.obj) (c₀ : ι₀ ≫ c = f.hom) (c₁ : ι₁ ≫ c = g.hom),
      eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj))) (hpre f a rfl).symm) ≫
        (mapHomotopyCategory ((truncation 2).map (fullSubcomplex _ Q).ι)).map
          ((mapHomotopyCategory ((truncation 2).map R)).map
            (HomotopyCategory.homMk (lift' (edgeOf c c₀ c₁)).toTruncated)) ≫
          eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj))) (hpre g b rfl)) =
        CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft β (twoCell c c₀ c₁)) := by
    intro c c₀ c₁
    rw [whiskerLeft_twoCell c c₀ c₁ β
      (by rw [← Category.assoc, ι₀_comp, Category.assoc, c₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]; rfl)]
    refine conj_map_map_homMk R (fullSubcomplex _ Q).ι (lift' (edgeOf c c₀ c₁))
      (hpre f a rfl).symm (hpre g b rfl) (edgeOf (f := β ≫ f) (g := β ≫ g) _ _ _) ?_
    change _ = funSimplex _
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply,
      show (fullSubcomplex _ P).ι.app _ (lift' (edgeOf c c₀ c₁)).edge = funSimplex c from rfl,
      pre_app_funSimplex]
  have hbij : ∀ {x y x' y' : ((truncation 2).obj ((ihom A.obj).obj E.obj)).HomotopyCategory}
      (p : x' = x) (q : y = y'), Function.Bijective fun m : x ⟶ y => eqToHom p ≫ m ≫ eqToHom q := by
    rintro x y _ _ rfl rfl
    simpa using! Function.bijective_id
  have hall := (hbij (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj))) (hpre f a rfl).symm) (congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom A.obj).obj E.obj))) (hpre g b rfl))).comp
    (hι.comp hR₀)
  have hlift : ∀ m : HomotopyCategory.mk (V := (truncation 2).obj
      (fullSubcomplex _ P : SSet.{u})) a ⟶ HomotopyCategory.mk b, ∃ c c₀ c₁,
      m = HomotopyCategory.homMk (lift' (edgeOf c c₀ c₁)).toTruncated := by
    intro m
    obtain ⟨e, rfl⟩ := exists_homMk_eq m
    obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (f := f) (g := g)
      (CatEnrichedOrdinary.Hom.mk (HomotopyCategory.homMk
        (e.map (fullSubcomplex _ P).ι).toTruncated))
    refine ⟨c, c₀, c₁, (bijective_map_ι_fullSubcomplex a b).1 ?_⟩
    refine Eq.trans ?_ (mapHomotopyCategory_homMk ((truncation 2).map (fullSubcomplex _ P).ι)
      (lift' (edgeOf c c₀ c₁)).toTruncated).symm
    exact (mapHomotopyCategory_homMk _ _).trans (congrArg CatEnrichedOrdinary.Hom.base hc).symm
  refine ⟨fun m m' h => ?_, fun n => ?_⟩
  · obtain ⟨c, c₀, c₁, rfl⟩ := exists_twoCell_eq m
    obtain ⟨c', c₀', c₁', rfl⟩ := exists_twoCell_eq m'
    refine CatEnrichedOrdinary.Hom.ext _ _ ?_
    have := hall.1 ((key c c₀ c₁).trans
      ((congrArg CatEnrichedOrdinary.Hom.base h).trans (key c' c₀' c₁').symm))
    exact ((mapHomotopyCategory_homMk _ _).symm.trans (congrArg (mapHomotopyCategory
      ((truncation 2).map (fullSubcomplex _ P).ι)).map this)).trans (mapHomotopyCategory_homMk _ _)
  · obtain ⟨m, hm⟩ := hall.2 (CatEnrichedOrdinary.Hom.base n)
    obtain ⟨c, c₀, c₁, rfl⟩ := hlift m
    exact ⟨twoCell c c₀ c₁, CatEnrichedOrdinary.Hom.ext _ _ ((key c c₀ c₁).symm.trans hm)⟩

end TwoCells

end InfinityCat
