import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.HigherFusion.Pants.HomotopyFunctors
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Operators.GammaOperations
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The homotopy category of a symmetric monoidal infinity-category over Segal's category

The sections of a symmetric monoidal infinity-category over the pointed maps out of `⟨m⟩` have
coCartesian edges from their value at the identity to the other values.  These are operations in the
homotopy category, so the homotopy categories of the sections have the monoidal category of objects
over `{*, 1}` at `⟨1⟩`.

## Main results

* `InfinityCat.Operators.sectionOperations`: the operations.
* `InfinityCat.Operators.segalDiagram_sectionHo`: the Segal condition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open HigherCat HigherCat.SegalDiagram
open FurtherTheory (identityArrow gammaSectionsEval uncurry_gammaSectionsMap)
open SSet.Truncated.HomotopyCategory (homMk)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)

noncomputable section

namespace InfinityCat.Operators

section Families

variable {J : Type u} [Category.{0} J] {S V : SSet.{u}} (F : nerve J ⊗ S ⟶ V)

/-- The edge of values of a family along an arrow. -/
abbrev famEdge {i j : J} (a : i ⟶ j) (σ : S _⦋0⦌) :
    Edge (F.app (op ⦋0⦌) (nerveEquiv.symm i, σ)) (F.app (op ⦋0⦌) (nerveEquiv.symm j, σ)) :=
  (pairEdge (nerve.edgeMk a) (Edge.id σ)).map F

/-- The edges along composable arrows compose. -/
theorem homMk_famEdge_comp {i j l : J} (a : i ⟶ j) (b : j ⟶ l) (σ : S _⦋0⦌) :
    homMk (famEdge F a σ).toTruncated ≫ homMk (famEdge F b σ).toTruncated =
      homMk (famEdge F (a ≫ b) σ).toTruncated :=
  Truncated.HomotopyCategory.homMk_comp_homMk
    ((pairCompStruct ((nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl).some
      (Edge.CompStruct.idComp (Edge.id σ))).map F).toTruncated

/-- Two families that agree after a change of parameters. -/
theorem app_eq_of_whisker {A B S T : SSet.{u}} {g : S ⟶ T} {F : A ⊗ T ⟶ V} {h : A ⟶ B}
    {G : B ⊗ S ⟶ V} (w : A ◁ g ≫ F = h ▷ S ≫ G) (d : SimplexCategoryᵒᵖ) (x : A.obj d)
    (s : S.obj d) : F.app d (x, g.app d s) = G.app d (h.app d x, s) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app w d) ((x, s) : (A ⊗ S).obj d)

/-- The edges of a family over a functor lie over its arrows. -/
theorem app_famEdge {D : Type u} [Category.{0} D] {q : V ⟶ nerve D} {P : J ⥤ D}
    (w : F ≫ q = fst _ _ ≫ nerveMap P) {i j : J} (a : i ⟶ j) (σ : S _⦋0⦌) :
    q.app _ (famEdge F a σ).edge = ComposableArrows.mk₁ (P.map a) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋1⦌))
    (pairEdge (nerve.edgeMk a) (Edge.id σ)).edge).trans ?_
  exact ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (P.map a)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Arrows from an initial object to equal ones are equal. -/
theorem mk₁_eq_of_isInitial {i j j' : J} (hi : Limits.IsInitial i) (h : j = j') (a : i ⟶ j)
    (a' : i ⟶ j') : ComposableArrows.mk₁ a = ComposableArrows.mk₁ a' := by
  subst h
  exact congrArg ComposableArrows.mk₁ (hi.hom_ext _ _)

/-- A composite of classes only depends on the edges. -/
theorem homMk_comp_eq_eqToHom {a b c a' b' c' d : V _⦋0⦌} {e : Edge a b} {r : Edge b c}
    {l : Edge a c} (t : homMk e.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated)
    {e' : Edge a' b'} {r' : Edge b' c'} {l' : Edge a' d} (he : e.edge = e'.edge)
    (hr : r.edge = r'.edge) (hl : l.edge = l'.edge) (hd : d = c') :
    homMk e'.toTruncated ≫ homMk r'.toTruncated = homMk l'.toTruncated ≫ eqToHom (congrArg
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj V)) hd) := by
  subst hd
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  obtain rfl : c = d := r.tgt_eq.symm.trans ((congrArg _ hr).trans r'.tgt_eq)
  obtain rfl := Edge.ext he
  obtain rfl := Edge.ext hr
  obtain rfl := Edge.ext hl
  exact t.trans (Category.comp_id _).symm

/-- The image of the class of an edge under two maps. -/
theorem map_map_homMk {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {a b : X _⦋0⦌} (e : Edge a b) :
    (mapHo g).map ((hoFunctor.map f).toFunctor.map (homMk e.toTruncated)) =
      homMk ((e.map f).map g).toTruncated :=
  (congrArg (mapHo g).map (Truncated.mapHomotopyCategory_homMk _ _)).trans
    (Truncated.mapHomotopyCategory_homMk _ _)

/-- The image of the class of an edge under three maps. -/
theorem map_map_map_homMk {X Y Z W : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {a b : X _⦋0⦌} (e : Edge a b) :
    (mapHo h).map ((hoFunctor.map g).toFunctor.map
      ((hoFunctor.map f).toFunctor.map (homMk e.toTruncated))) =
        homMk (((e.map f).map g).map h).toTruncated :=
  (congrArg (fun t => (mapHo h).map ((hoFunctor.map g).toFunctor.map t))
    (Truncated.mapHomotopyCategory_homMk _ _)).trans (map_map_homMk g h (e.map f))

/-- Natural classes of edges give a natural transformation of functors on homotopy categories. -/
def homotopyTrans {X Y Z W U : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (f₁ : X ⟶ W) (g₁ : W ⟶ U)
    (h₁ : U ⟶ Z)
    (c : ∀ x : X _⦋0⦌, Edge (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
      (h₁.app (op ⦋0⦌) (g₁.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) x))))
    (hc : ∀ {x y : X _⦋0⦌} (e : Edge x y),
      homMk ((e.map f).map g).toTruncated ≫ homMk (c y).toTruncated =
        homMk (c x).toTruncated ≫ homMk (((e.map f₁).map g₁).map h₁).toTruncated) :
    (hoFunctor.map f).toFunctor ⋙ mapHo g ⟶
      (hoFunctor.map f₁).toFunctor ⋙ (hoFunctor.map g₁).toFunctor ⋙ mapHo h₁ :=
  Truncated.HomotopyCategory.mkNatTrans (fun x => homMk (c x).toTruncated) fun x y e =>
    (congrArg (· ≫ homMk (c y).toTruncated) (map_map_homMk f g (Edge.ofTruncated e))).trans
      ((hc (Edge.ofTruncated e)).trans (congrArg (homMk (c x).toTruncated ≫ ·)
        (map_map_map_homMk f₁ g₁ h₁ (Edge.ofTruncated e)).symm))

/-- Composites of natural classes of edges. -/
theorem homotopyTrans_comp {X Y Z A B D U : SSet.{u}} {r : X ⟶ Y} {s : Y ⟶ Z} {t : X ⟶ Z}
    {f : X ⟶ A} {f' : A ⟶ U} {g : Y ⟶ B} {g' : B ⟶ U} {h : Z ⟶ D} {h' : D ⟶ U}
    {c : ∀ x : X _⦋0⦌, Edge (f'.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
      (g'.app (op ⦋0⦌) (g.app (op ⦋0⦌) (r.app (op ⦋0⦌) x)))}
    {d : ∀ y : Y _⦋0⦌, Edge (g'.app (op ⦋0⦌) (g.app (op ⦋0⦌) y))
      (h'.app (op ⦋0⦌) (h.app (op ⦋0⦌) (s.app (op ⦋0⦌) y)))}
    {e : ∀ x : X _⦋0⦌, Edge (f'.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
      (h'.app (op ⦋0⦌) (h.app (op ⦋0⦌) (t.app (op ⦋0⦌) x)))}
    (hc : ∀ {x y : X _⦋0⦌} (i : Edge x y),
      homMk ((i.map f).map f').toTruncated ≫ homMk (c y).toTruncated =
        homMk (c x).toTruncated ≫ homMk (((i.map r).map g).map g').toTruncated)
    (hd : ∀ {x y : Y _⦋0⦌} (i : Edge x y),
      homMk ((i.map g).map g').toTruncated ≫ homMk (d y).toTruncated =
        homMk (d x).toTruncated ≫ homMk (((i.map s).map h).map h').toTruncated)
    (he : ∀ {x y : X _⦋0⦌} (i : Edge x y),
      homMk ((i.map f).map f').toTruncated ≫ homMk (e y).toTruncated =
        homMk (e x).toTruncated ≫ homMk (((i.map t).map h).map h').toTruncated)
    (hx : ∀ x, h'.app (op ⦋0⦌) (h.app (op ⦋0⦌) (t.app (op ⦋0⦌) x)) =
      h'.app (op ⦋0⦌) (h.app (op ⦋0⦌) (s.app (op ⦋0⦌) (r.app (op ⦋0⦌) x))))
    (H : ∀ x, homMk (c x).toTruncated ≫ homMk (d (r.app (op ⦋0⦌) x)).toTruncated =
      homMk (e x).toTruncated ≫ eqToHom (congrArg
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj U)) (hx x)))
    (W : hoFunctor.obj X) (hW : (hoFunctor.map t).toFunctor.obj W =
      (hoFunctor.map s).toFunctor.obj ((hoFunctor.map r).toFunctor.obj W)) :
    (homotopyTrans f f' r g g' c hc).app W ≫
        (homotopyTrans g g' s h h' d hd).app ((hoFunctor.map r).toFunctor.obj W) =
      (homotopyTrans f f' t h h' e he).app W ≫ eqToHom (congrArg (fun z =>
        (mapHo h').obj ((hoFunctor.map h).toFunctor.obj z)) hW) := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  exact H x

end Families

section Values

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) {m k l : SegalGamma}

/-- The values of the sections over the pointed maps out of `⟨m⟩`. -/
def sectionFam (m : SegalGamma) :
    nerve (Under (FinPtd.ofGamma.{u}.obj m)) ⊗ (gammaSections q).obj m ⟶ V :=
  MonoidalClosed.uncurry ((coCartesianSections q (gammaUnderTarget m)).ι ≫ fst _ _)

variable {q}

/-- The value at the identity. -/
theorem gammaSectionsEval_zero (σ : ((gammaSections q).obj m) _⦋0⦌) :
    ((gammaSectionsEval q m).app (op ⦋0⦌) σ).1 =
      (sectionFam q m).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 _)), σ) :=
  congrArg (fun z => (sectionFam q m).app (op ⦋0⦌) (z, σ))
    (DisjointCopies.const_app_zero (X := (gammaSections q).obj m) (identityArrow m) σ)

/-- The value of an edge at the identity. -/
theorem gammaSectionsEval_one (e : ((gammaSections q).obj m) _⦋1⦌) :
    ((gammaSectionsEval q m).app (op ⦋1⦌) e).1 =
      (sectionFam q m).app (op ⦋1⦌) ((nerve (Under (FinPtd.ofGamma.{u}.obj m))).σ 0
        (nerveEquiv.symm (Under.mk (𝟙 _))), e) :=
  congrArg (fun z => (sectionFam q m).app (op ⦋1⦌) (z, e))
    (const_app_one (identityArrow m) e)

/-- The values of restricted sections. -/
theorem whiskerLeft_comp_sectionFam (f : m ⟶ k) :
    _ ◁ (gammaSections q).map f ≫ sectionFam q k =
      nerveMap (Under.map (FinPtd.ofGamma.{u}.map f)) ▷ _ ≫ sectionFam q m :=
  (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm).trans
      (uncurry_gammaSectionsMap f))

/-- The values of a restricted section. -/
theorem sectionFam_map (f : m ⟶ k) (d : SimplexCategoryᵒᵖ)
    (x : (nerve (Under (FinPtd.ofGamma.{u}.obj k))).obj d) (s : ((gammaSections q).obj m).obj d) :
    (sectionFam q k).app d (x, ((gammaSections q).map f).app d s) =
      (sectionFam q m).app d ((nerveMap (Under.map (FinPtd.ofGamma.{u}.map f))).app d x, s) :=
  app_eq_of_whisker (whiskerLeft_comp_sectionFam f) d x s

/-- A pointed map out of `⟨m⟩` to `⟨k⟩`, as an object under `⟨m⟩`. -/
abbrev underMap (f : m ⟶ k) : Under (FinPtd.ofGamma.{u}.obj m) :=
  (Under.map (FinPtd.ofGamma.{u}.map f)).obj (Under.mk (𝟙 _))

/-- The value of a section at a pointed map is that of the restricted section at the identity. -/
theorem sectionFam_underMap (f : m ⟶ k) (σ : ((gammaSections q).obj m) _⦋0⦌) :
    (sectionFam q m).app (op ⦋0⦌) (nerveEquiv.symm (underMap f), σ) =
      ((gammaSectionsEval q k).app (op ⦋0⦌) (((gammaSections q).map f).app _ σ)).1 :=
  (congrArg (fun z => (sectionFam q m).app (op ⦋0⦌) (z, σ)) (ComposableArrows.ext₀ rfl)).trans
    ((sectionFam_map f (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 _))) σ).symm.trans
      (gammaSectionsEval_zero _).symm)

/-- The edge from the value of a section at the identity to that of a restricted section. -/
def changeEdge (f : m ⟶ k) (σ : ((gammaSections q).obj m) _⦋0⦌) :
    Edge ((gammaSectionsEval q m).app (op ⦋0⦌) σ).1
      ((gammaSectionsEval q k).app (op ⦋0⦌) (((gammaSections q).map f).app _ σ)).1 :=
  Edge.mk (famEdge (sectionFam q m) (Under.mkIdInitial.to (underMap f)) σ).edge
    ((famEdge (sectionFam q m) (Under.mkIdInitial.to (underMap f)) σ).src_eq.trans
      (gammaSectionsEval_zero σ).symm)
    ((famEdge (sectionFam q m) (Under.mkIdInitial.to (underMap f)) σ).tgt_eq.trans
      (sectionFam_underMap f σ))

/-- The edge is coCartesian. -/
theorem isCoCartesianEdge_changeEdge (f : m ⟶ k) (σ : ((gammaSections q).obj m) _⦋0⦌) :
    IsCoCartesianEdge q (changeEdge f σ).edge := by
  have h := isCoCartesianEdge_uncurry_coCartesianSections (q := q) (g := gammaUnderTarget m)
    (𝟙 (coCartesianSections q (gammaUnderTarget m) : SSet.{u}))
      (ComposableArrows.mk₁ (Under.mkIdInitial.to (underMap.{u} f))) σ
  rw [Category.id_comp] at h
  exact h

/-- The values lie over the targets of the pointed maps. -/
theorem sectionFam_comp (m : SegalGamma) :
    sectionFam q m ≫ q = fst _ _ ≫ nerveMap (Under.forget (FinPtd.ofGamma.{u}.obj m)) := by
  have h := uncurry_coCartesianSections_comp (q := q) (g := gammaUnderTarget m)
    (𝟙 (coCartesianSections q (gammaUnderTarget m) : SSet.{u}))
  simp only [Category.id_comp] at h
  exact h.trans (whiskerLeft_fst_assoc _ _ _)

/-- The edge lies over the pointed map. -/
theorem app_changeEdge (f : m ⟶ k) (σ : ((gammaSections q).obj m) _⦋0⦌) :
    q.app _ (changeEdge f σ).edge = ComposableArrows.mk₁ (FinPtd.ofGamma.{u}.map f) :=
  (app_famEdge _ (sectionFam_comp m) (Under.mkIdInitial.to (underMap f)) σ).trans
    (congrArg ComposableArrows.mk₁ ((Category.id_comp _).symm.trans
      ((Under.w (Under.mkIdInitial.to (underMap.{u} f))).trans (Category.comp_id _))))

/-- Restriction twice is restriction along the composite. -/
theorem gammaSectionsEval_map_comp (f : m ⟶ k) (g : k ⟶ l)
    (σ : ((gammaSections q).obj m) _⦋0⦌) :
    ((gammaSectionsEval q l).app (op ⦋0⦌) (((gammaSections q).map (f ≫ g)).app _ σ)).1 =
      ((gammaSectionsEval q l).app (op ⦋0⦌)
        (((gammaSections q).map g).app _ (((gammaSections q).map f).app _ σ))).1 := by
  rw [Functor.map_comp, NatTrans.comp_app_apply]

/-- The edges compose. -/
theorem homMk_changeEdge_comp (f : m ⟶ k) (g : k ⟶ l)
    (σ : ((gammaSections q).obj m) _⦋0⦌) :
    homMk (changeEdge f σ).toTruncated ≫
        homMk (changeEdge g (((gammaSections q).map f).app _ σ)).toTruncated =
      homMk (changeEdge (f ≫ g) σ).toTruncated ≫ eqToHom (congrArg
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj V))
          (gammaSectionsEval_map_comp f g σ)) := by
  have h : (Under.map (FinPtd.ofGamma.{u}.map f)).obj (underMap g) = underMap (f ≫ g) :=
    congrArg Under.mk (by
      rw [Functor.map_comp]
      exact (Category.assoc _ _ _).symm)
  refine homMk_comp_eq_eqToHom (homMk_famEdge_comp (sectionFam q m)
    (Under.mkIdInitial.to (underMap f)) ((Under.map (FinPtd.ofGamma.{u}.map f)).map
      (Under.mkIdInitial.to (underMap.{u} g))) σ) rfl ?_ ?_ (gammaSectionsEval_map_comp f g σ)
  · refine Eq.trans ?_ ((sectionFam_map f (op ⦋1⦌) (ComposableArrows.mk₁
      (Under.mkIdInitial.to (underMap.{u} g))) (((gammaSections q).obj m).σ 0 σ)).symm.trans ?_)
    · exact congrArg (fun z => (sectionFam q m).app (op ⦋1⦌) (z, ((gammaSections q).obj m).σ 0 σ))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · exact congrArg (fun z => (sectionFam q k).app (op ⦋1⦌) (ComposableArrows.mk₁
        (Under.mkIdInitial.to (underMap.{u} g)), z)) (σ_naturality_apply _ _ _)
  · exact congrArg (fun z => (sectionFam q m).app (op ⦋1⦌) (z, ((gammaSections q).obj m).σ 0 σ))
      (mk₁_eq_of_isInitial Under.mkIdInitial h _ _)

/-- The value of an edge of sections at the identity. -/
abbrev valueEdge {σ τ : ((gammaSections q).obj m) _⦋0⦌} (e : Edge σ τ) :
    Edge ((gammaSectionsEval q m).app (op ⦋0⦌) σ).1 ((gammaSectionsEval q m).app (op ⦋0⦌) τ).1 :=
  (e.map (gammaSectionsEval q m)).map (fibre q (NFin.pt.{u} m)).ι

/-- The value of an edge of sections at a pointed map is that of the restricted edge. -/
theorem sectionFam_edge (f : m ⟶ k) (e : ((gammaSections q).obj m) _⦋1⦌) :
    (sectionFam q m).app (op ⦋1⦌) ((nerve (Under (FinPtd.ofGamma.{u}.obj m))).σ 0
      (nerveEquiv.symm (underMap f)), e) =
        ((gammaSectionsEval q k).app (op ⦋1⦌) (((gammaSections q).map f).app _ e)).1 := by
  have h₀ : nerveEquiv.symm (underMap.{u} f) =
      (nerveMap (Under.map (FinPtd.ofGamma.{u}.map f))).app (op ⦋0⦌)
        (nerveEquiv.symm (Under.mk (𝟙 _))) := ComposableArrows.ext₀ rfl
  have h₁ := (congrArg ((nerve (Under (FinPtd.ofGamma.{u}.obj m))).σ 0) h₀).trans
    (σ_naturality_apply (nerveMap (Under.map (FinPtd.ofGamma.{u}.map f))) 0 _).symm
  exact (congrArg (fun z => (sectionFam q m).app (op ⦋1⦌) (z, e)) h₁).trans
    ((sectionFam_map f (op ⦋1⦌) _ e).symm.trans (gammaSectionsEval_one _).symm)

/-- The edges from the value at the identity are natural. -/
theorem homMk_changeEdge_naturality [Quasicategory V] (f : m ⟶ k)
    {σ τ : ((gammaSections q).obj m) _⦋0⦌} (e : Edge σ τ) :
    homMk (valueEdge e).toTruncated ≫ homMk (changeEdge f τ).toTruncated =
      homMk (changeEdge f σ).toTruncated ≫
        homMk (valueEdge (e.map ((gammaSections q).map f))).toTruncated :=
  (homMk_square_congr (e₁ := changeEdge f σ) (r₁ := valueEdge (e.map ((gammaSections q).map f)))
    (l₁ := valueEdge e) (e₁' := changeEdge f τ)
    (e := famEdge (sectionFam q m) (Under.mkIdInitial.to (underMap f)) σ)
    (r := (pairEdge (Edge.id (nerveEquiv.symm (underMap.{u} f))) e).map (sectionFam q m))
    (l := (pairEdge (Edge.id (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))))) e).map
      (sectionFam q m))
    (e' := famEdge (sectionFam q m) (Under.mkIdInitial.to (underMap f)) τ) rfl
    (sectionFam_edge f e.edge) (by exact (gammaSectionsEval_one e.edge).symm) rfl
    (homMk_square (sectionFam q m)
      (nerve.edgeMk (Under.mkIdInitial.to (underMap.{u} f))) e)).symm

end Values

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The homotopy categories of the sections. -/
abbrev sectionHo : SegalGamma ⥤ Cat.{u, u} :=
  gammaSections C.proj ⋙ hoFunctor

/-- The Segal condition for the homotopy categories of the sections. -/
theorem segalDiagram_sectionHo : SegalDiagram (sectionHo C) := fun m => by
  let Y (_ : Fin m) : SSet.{u} := (gammaSections C.proj).obj ((1 : ℕ) : SegalGamma)
  let r (β : Fin m) : (gammaSections C.proj).obj (m : SegalGamma) ⟶ Y β :=
    (gammaSections C.proj).map (SegalGamma.segalMorphism m β)
  have h₁ := InfinityCat.isEquivalence_hoFunctor_map
    (FurtherTheory.isEquivalence_segal_gammaSections C.isSymmetricMonoidal m)
  have (β : Fin m) : Quasicategory (Y β) := FurtherTheory.quasicategory_gammaSections
    C.isSymmetricMonoidal.isCoCartesianFibration _
  have h₂ := HigherFusion.Pants.isEquivalence_pi'_hoFunctor Y
  have h : (hoFunctor.map (Limits.Pi.lift r)).toFunctor ⋙
      Functor.pi' (fun i => (hoFunctor.map (Limits.Pi.π Y i)).toFunctor) =
        gammaSegal (sectionHo C) m := Functor.pi_ext _ _ fun i =>
    (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (Limits.Pi.lift r) (Limits.Pi.π Y i))).symm.trans
      (congrArg (fun f => (hoFunctor.map f).toFunctor) (Limits.Pi.lift_π r i))
  exact h ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- The value at the identity, on homotopy categories. -/
abbrev sectionSource (m : ℕ) :
    gammaLevel (sectionHo C) m ⥤ ((truncation 2).obj C.total).HomotopyCategory :=
  (hoFunctor.map (gammaSectionsEval C.proj (m : SegalGamma))).toFunctor ⋙
    mapHo (fibre C.proj (NFin.pt.{u} m)).ι

/-- The value at the identity of `⟨1⟩`. -/
def sectionColour : gammaLevel (sectionHo C) 1 ⥤ Colour (homotopyIndex C.proj) :=
  Functor.Fiber.inducedFunctor (F := sectionSource C 1) (congrArg
    ((hoFunctor.map (gammaSectionsEval C.proj ((1 : ℕ) : SegalGamma))).toFunctor ⋙ ·)
      (indexFunctor_fibre (projNerve C) (NFin.pt 1)))

/-- The value at the identity is an equivalence. -/
theorem isEquivalence_sectionColour : (sectionColour C).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_hoFunctor_map
    (FurtherTheory.isEquivalence_gammaSectionsEval C.isSymmetricMonoidal.isCoCartesianFibration
      ((1 : ℕ) : SegalGamma))) (isEquivalence_underlyingToColours C)

/-- The edges from the value at the identity, on homotopy categories. -/
def changeTrans {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    sectionSource C m ⟶ gammaPr (sectionHo C) f ⋙ sectionSource C k :=
  homotopyTrans (gammaSectionsEval C.proj (m : SegalGamma)) (fibre C.proj (NFin.pt.{u} m)).ι
    ((gammaSections C.proj).map f) (gammaSectionsEval C.proj (k : SegalGamma))
      (fibre C.proj (NFin.pt.{u} k)).ι (changeEdge f) (homMk_changeEdge_naturality f)

/-- The edges from the value of a section at the identity. -/
theorem changeTrans_app {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (σ : ((gammaSections C.proj).obj (m : SegalGamma)) _⦋0⦌) :
    (changeTrans C f).app (Truncated.HomotopyCategory.mk σ) =
      homMk (changeEdge f σ).toTruncated :=
  rfl

/-- The edges from the value at the identity are universal arrows. -/
theorem isUniversalArrow_changeTrans {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (W : gammaLevel (sectionHo C) m) :
    IsUniversalArrow (homotopyIndex C.proj) ((changeTrans C a).app W) := by
  obtain ⟨σ, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  exact isUniversalArrow_edgeClass C (isCoCartesianEdge_changeEdge a σ)

/-- The value at the identity lies over `⟨m⟩`. -/
theorem obj_sectionSource {m : ℕ} (W : gammaLevel (sectionHo C) m) :
    (homotopyIndex C.proj).obj ((sectionSource C m).obj W) =
      FinPtd.ofGamma.{u}.obj (m : SegalGamma) := by
  obtain ⟨σ, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  exact (mem_fibre_iff C _).1 ((gammaSectionsEval C.proj (m : SegalGamma)).app (op ⦋0⦌) σ).2

/-- The edges from the value at the identity lie over the pointed maps. -/
theorem isHomLift_changeTrans {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (W : gammaLevel (sectionHo C) m) :
    (homotopyIndex C.proj).IsHomLift (FinPtd.ofGamma.{u}.map a) ((changeTrans C a).app W) := by
  obtain ⟨σ, rfl⟩ := Truncated.HomotopyCategory.mk_surjective W
  exact isHomLift_homMk (projNerve C) (changeEdge a σ) _ (app_changeEdge a σ)

/-- The edges to the values compose. -/
theorem changeTrans_comp_app {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (a : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (W : gammaLevel (sectionHo C) m) :
    (changeTrans C f).app W ≫ (changeTrans C a).app ((gammaPr (sectionHo C) f).obj W) =
      (changeTrans C (f ≫ a)).app W ≫ eqToHom (congrArg (sectionSource C 1).obj
        (Functor.congr_obj (pr_comp f a rfl) W)) :=
  homotopyTrans_comp (r := (gammaSections C.proj).map f)
    (s := (gammaSections C.proj).map a) (t := (gammaSections C.proj).map (f ≫ a))
    (f := gammaSectionsEval C.proj (m : SegalGamma)) (f' := (fibre C.proj (NFin.pt.{u} m)).ι)
    (g := gammaSectionsEval C.proj (k : SegalGamma)) (g' := (fibre C.proj (NFin.pt.{u} k)).ι)
    (h := gammaSectionsEval C.proj ((1 : ℕ) : SegalGamma)) (h' := (fibre C.proj (NFin.pt.{u} 1)).ι)
    (c := changeEdge f) (d := changeEdge a) (e := changeEdge (f ≫ a))
    (homMk_changeEdge_naturality f) (homMk_changeEdge_naturality a)
    (homMk_changeEdge_naturality (f ≫ a)) (gammaSectionsEval_map_comp f a)
    (homMk_changeEdge_comp f a) W (Functor.congr_obj (pr_comp f a rfl) W)

/-- **The operations** from the value of a section at the identity to its other values. -/
def sectionOperations : GammaOperations (sectionHo C) (sectionColour C) :=
  .ofChange (sectionSource C) _ (changeTrans C) (obj_sectionSource C)
    (isUniversalArrow_changeTrans C) (isHomLift_changeTrans C) (changeTrans_comp_app C)

end InfinityCat.Operators

end
