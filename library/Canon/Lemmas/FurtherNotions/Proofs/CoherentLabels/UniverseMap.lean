/-
The homotopy 2-categories of Segal spaces of different universes.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Homotopy 2-categories of Segal spaces of different universes

A natural family of maps between n-fold Segal spaces of two universes induces a pseudofunctor
between their homotopy 2-categories, as a map of n-fold Segal spaces of one universe does.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.UTrans.firstHoCat`: the functor of homotopy categories.
* `BraidedDualizability.BrTensModel.Small.UTrans.homotopyBicategory`: the pseudofunctor.
* `BraidedDualizability.BrTensModel.Small.UTrans.bijective_homotopyBicategory_map₂`: when it is
  bijective on 2-morphisms.
-/

universe a b v u

open CategoryTheory Bicategory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

noncomputable section

namespace BraidedDualizability.BrTensModel.Small

/-- The map of path components of a family of maps. -/
def UHom.mapπ₀ {X : SSet.{a}} {Y : SSet.{b}} (S : UHom X Y) : SSet.π₀ X → SSet.π₀ Y :=
  SSet.π₀.lift (fun x => SSet.π₀.mk (S.app _ x)) fun _ _ e => S.π₀_mk_eq rfl rfl (SSet.π₀.sound e)

/-- The component of the image of a point. -/
theorem UHom.mapπ₀_mk {X : SSet.{a}} {Y : SSet.{b}} (S : UHom X Y) (x : X _⦋0⦌) :
    S.mapπ₀ (SSet.π₀.mk x) = SSet.π₀.mk (S.app _ x) :=
  rfl

namespace UTrans

section Tuple

variable {J : Type u} [Category.{v} J] {F P : J ⥤ SSet.{a}} {G Q : J ⥤ SSet.{b}}

/-- The powers of a family. -/
def tuple (S : UTrans F G) : ∀ N : ℕ, UTrans (tuplePow F N) (tuplePow G N)
  | 0 => S
  | N + 1 => S.tensor (S.tuple N)

/-- A power of a family commutes with the entries. -/
theorem commutes_tuplePr (S : UTrans F G) :
    ∀ {N : ℕ} (i : Fin (N + 1)), (S.tuple N).Commutes S (tuplePr F i) (tuplePr G i)
  | 0, _ => Commutes.id S
  | _ + 1, i => by
    refine Fin.cases (commutes_fst _ _) (fun j => ?_) i
    exact (commutes_snd _ _).comp (S.commutes_tuplePr j)

/-- A square of maps to powers commutes when it does on all entries. -/
theorem Commutes.tupleLift {R : UTrans P Q} {S : UTrans F G} :
    ∀ {N : ℕ} {f : Fin (N + 1) → (P ⟶ F)} {g : Fin (N + 1) → (Q ⟶ G)},
      (∀ i, R.Commutes S (f i) (g i)) →
        R.Commutes (S.tuple N) (CobordismLurie.tupleLift f) (CobordismLurie.tupleLift g)
  | 0, _, _, h => h 0
  | _ + 1, _, _, h => (h 0).lift (Commutes.tupleLift fun i => h i.succ)

end Tuple

variable {n : ℕ}

section Spaces

variable {X : NUpleSimplicialSpace.{a} (n + 1)} {Y : NUpleSimplicialSpace.{b} (n + 1)}
  (T : UTrans X Y)

/-- The family on the spaces of simplices over given objects. -/
def simplexSpace {N : ℕ} {x : Fin (N + 1) → X.Obj} {y : Fin (N + 1) → Y.Obj}
    (h : ∀ i, T.obj (x i) = y i) :
    UTrans (CobordismLurie.simplexSpace X x) (CobordismLurie.simplexSpace Y y) :=
  fibreProduct (Commutes.tupleLift fun _ => T.commutes_curry_map _)
    (Commutes.tupleLift fun i => T.commutes_objPoint (h i))

/-- The families commute with the operators of the first direction. -/
theorem commutes_simplexMap {M N : ℕ} {x : Fin (M + 1) → X.Obj} {y : Fin (M + 1) → Y.Obj}
    {x' : Fin (N + 1) → X.Obj} {y' : Fin (N + 1) → Y.Obj} (h : ∀ i, T.obj (x i) = y i)
    (h' : ∀ i, T.obj (x' i) = y' i) (f : (⟨M, x⟩ : LabelledSimplex X.Obj) ⟶ ⟨N, x'⟩)
    (g : (⟨M, y⟩ : LabelledSimplex Y.Obj) ⟶ ⟨N, y'⟩) (e : f.1 = g.1) :
    (T.simplexSpace h').Commutes (T.simplexSpace h) (simplexMap (s := ⟨M, x⟩) (t := ⟨N, x'⟩) X f)
      (simplexMap (s := ⟨M, y⟩) (t := ⟨N, y'⟩) Y g) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := e
  exact commutes_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (T.commutes_curry_map _) (Commutes.id _)
    (Commutes.tupleLift fun i => commutes_tuplePr _ _)

/-- The family on the spaces of arrows at the level `(0, …, 0)`. -/
def arrowHom (x y : X.Obj) : UHom (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))
    (mapSpace Y.zeroSlice (Y.objZero (T.obj x)) (Y.objZero (T.obj y))) :=
  (T.homSpace (x := x) (y := y) (x₁ := T.obj x) (y₁ := T.obj y) rfl rfl).app (op (zeroIndex n))

/-- The family between the spaces of arrows over equal objects. -/
theorem heq_arrowHom {x y : X.Obj} {x₁ y₁ : Y.Obj} (hx : T.obj x = x₁) (hy : T.obj y = y₁)
    (p : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌) :
    SSet.π₀.mk ((T.arrowHom x y).app (op ⦋0⦌) p) ≍
      SSet.π₀.mk (X := mapSpace Y.zeroSlice (Y.objZero x₁) (Y.objZero y₁))
        (((T.homSpace hx hy).app (op (zeroIndex n))).app (op ⦋0⦌) p) := by
  subst hx hy
  rfl

/-- The family on the spaces of composition witnesses at the level `(0, …, 0)` commutes with those
on the spaces of arrows. -/
theorem exists_witnessHom (x y z : X.Obj) :
    ∃ W : UHom (HigherCat.compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z))
      (HigherCat.compSpace Y.zeroSlice (Y.objZero (T.obj x)) (Y.objZero (T.obj y))
        (Y.objZero (T.obj z))),
      W.Commutes (T.arrowHom x y) (compSpace.first _ _ _ _) (compSpace.first _ _ _ _) ∧
      W.Commutes (T.arrowHom y z) (compSpace.second _ _ _ _) (compSpace.second _ _ _ _) ∧
      W.Commutes (T.arrowHom x z) (compSpace.composite _ _ _ _) (compSpace.composite _ _ _ _) :=
  ⟨(T.compSpace (x := x) (y := y) (z := z) (x₁ := T.obj x) (y₁ := T.obj y) (z₁ := T.obj z)
      rfl rfl rfl).app (op (zeroIndex n)),
    T.commutes_compFirst (x := x) (y := y) (z := z) rfl rfl rfl (op (zeroIndex n)),
    T.commutes_compSecond (x := x) (y := y) (z := z) rfl rfl rfl (op (zeroIndex n)),
    T.commutes_compComposite (x := x) (y := y) (z := z) rfl rfl rfl (op (zeroIndex n))⟩

/-- The family on the classes of arrows carries composites to composites. -/
theorem isComposite_mapπ₀ {x y z : X.Obj}
    {u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))}
    {v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))}
    {w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z))}
    (h : IsComposite X.zeroSlice u v w) :
    IsComposite Y.zeroSlice ((T.arrowHom x y).mapπ₀ u) ((T.arrowHom y z).mapπ₀ v)
      ((T.arrowHom x z).mapπ₀ w) := by
  obtain ⟨W, h₁, h₂, h₃⟩ := T.exists_witnessHom x y z
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact ⟨W.app _ t, congrArg SSet.π₀.mk (h₁ _ t).symm, congrArg SSet.π₀.mk (h₂ _ t).symm,
    congrArg SSet.π₀.mk (h₃ _ t).symm⟩

/-- The functor of homotopy categories of the first direction. -/
def firstHoCat {h : IsSegalSpace X.zeroSlice} {h' : IsSegalSpace Y.zeroSlice} :
    FirstHoCat X h ⥤ FirstHoCat Y h' where
  obj x := ⟨T.obj x.obj⟩
  map {x y} u := (T.arrowHom x.obj y.obj).mapπ₀ u
  map_id x := by
    rw [FirstHoCat.id_eq, FirstHoCat.id_eq]
    exact congrArg SSet.π₀.mk (T.obj_idHom rfl)
  map_comp {x y z} u v := (FirstHoCat.comp_eq (h := h') (a := ⟨T.obj x.obj⟩) (b := ⟨T.obj y.obj⟩)
    (c := ⟨T.obj z.obj⟩) (T.isComposite_mapπ₀ (FirstHoCat.isComposite_comp u v))).symm

end Spaces

section Square

variable {X X' : NUpleSimplicialSpace.{a} (n + 1)} {Y Y' : NUpleSimplicialSpace.{b} (n + 1)}

/-- The functors of homotopy categories of the families of a commuting square commute. -/
theorem map_comp_firstHoCat {S : UTrans X Y} {T : UTrans X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) {hX : IsSegalSpace X.zeroSlice} {hX' : IsSegalSpace X'.zeroSlice}
    {hY : IsSegalSpace Y.zeroSlice} {hY' : IsSegalSpace Y'.zeroSlice} :
    FirstHoCat.map (h := hX) (h' := hX') f ⋙ T.firstHoCat (h' := hY') =
      S.firstHoCat (h' := hY) ⋙ FirstHoCat.map g := by
  have hobj : ∀ x, T.obj (objMap f x) = objMap g (S.obj x) := obj_objMap h
  refine CategoryTheory.Functor.hext (fun x => congrArg FirstHoCat.mk (hobj x.obj)) fun x y u => ?_
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  exact (T.heq_arrowHom (hobj x.obj) (hobj y.obj)
    ((FirstHoCat.arrowMap f x.obj y.obj).app _ p)).trans
      (heq_of_eq (congrArg SSet.π₀.mk (h.homSpaceMap rfl rfl (hobj x.obj) (hobj y.obj)
        (op (zeroIndex n)) (op ⦋0⦌) p)))

end Square

section Diagram

variable {X : NUpleSimplicialSpace.{a} (n + 2)} {Y : NUpleSimplicialSpace.{b} (n + 2)}
  (T : UTrans X Y) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)

/-- The map of diagrams of homotopy categories of the spaces of simplices. -/
def simplexDiagramMap : StatementNotions.DiagramMap (simplexDiagram hX).toFunctor
    (simplexDiagram hY).toFunctor T.obj :=
  ⟨fun h => (T.simplexSpace h).firstHoCat, fun h h' f g e =>
    map_comp_firstHoCat (T.commutes_simplexMap h h' f g e)⟩

/-- The map of diagrams preserves the chosen objects over the 0-simplices. -/
theorem simplexDiagramMap_basePoint (x : X.Obj) :
    ((T.simplexDiagramMap hX hY).vertex x).obj (HomotopyBicategory.basePoint hX x) =
      HomotopyBicategory.basePoint hY (T.obj x) :=
  (Functor.congr_obj ((T.simplexDiagramMap hX hY).2 (StatementNotions.DiagramMap.image_point _ x)
    (StatementNotions.DiagramMap.image_pair _ x x) ((LabelledSimplex.pair x x).vertex 0)
    ((LabelledSimplex.pair (T.obj x) (T.obj x)).vertex 0) rfl) ⟨X.idHom x⟩).trans
    (congrArg (fun f => (pr (simplexDiagram hY).toFunctor
      ((LabelledSimplex.pair (T.obj x) (T.obj x)).vertex 0)).obj ⟨f⟩) (T.obj_idHom rfl))

/-- **The pseudofunctor of homotopy 2-categories** of a family of maps between n-fold Segal spaces
of two universes. -/
def homotopyBicategory : HomotopyBicategory X hX ⥤ᵖ HomotopyBicategory Y hY :=
  let θ := T.simplexDiagramMap hX hY
  let hP := isSegalDiagram_simplexDiagram hX
  let hQ := isSegalDiagram_simplexDiagram hY
  { obj x := ⟨T.obj x.obj⟩
    map {x y} f := (θ.edge x.obj y.obj).obj f
    map₂ {x y} _ _ η := (θ.edge x.obj y.obj).map η
    map₂_id {x y} f := (θ.edge x.obj y.obj).map_id f
    map₂_comp {x y} _ _ _ η ζ := (θ.edge x.obj y.obj).map_comp η ζ
    mapId x := eqToIso (θ.obj_unitObj (T.simplexDiagramMap_basePoint hX hY) x.obj)
    mapComp f g := (θ.compIso hP hQ f g).symm
    map₂_whisker_left f _ _ η := θ.map_compFunctor_left hP hQ f η
    map₂_whisker_right η f := θ.map_compFunctor_right hP hQ η f
    map₂_associator f g h := θ.map_assocIso hP hQ f g h
    map₂_left_unitor f := θ.map_leftIso hP hQ (T.simplexDiagramMap_basePoint hX hY) f
    map₂_right_unitor f := θ.map_rightIso hP hQ (T.simplexDiagramMap_basePoint hX hY) f }

/-- The family on the space of 1-simplices is that on the space of arrows. -/
theorem mapπ₀_arrowHom_simplexSpace (x y : X.Obj) (f g : (X.homSpace x y).Obj)
    (q : SSet.π₀ (mapSpace (X.homSpace x y).zeroSlice (objZero _ f) (objZero _ g))) :
    ((T.simplexSpace (x := ![x, y]) (y := ![T.obj x, T.obj y])
      (StatementNotions.DiagramMap.image_pair T.obj x y)).arrowHom f g).mapπ₀ q =
      ((T.homSpace (x₁ := T.obj x) (y₁ := T.obj y) rfl rfl).arrowHom f g).mapπ₀ q :=
  rfl

/-- The image of a 2-morphism, read in the space of 1-simplices. -/
theorem homotopyBicategory_map₂_eq {x y : HomotopyBicategory X hX} {f g : x ⟶ y} (q : f ⟶ g) :
    (T.homotopyBicategory hX hY).map₂ q =
      ((T.simplexSpace (x := ![x.obj, y.obj]) (y := ![T.obj x.obj, T.obj y.obj])
        (StatementNotions.DiagramMap.image_pair T.obj x.obj y.obj)).arrowHom
          (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g)).mapπ₀ q :=
  rfl

/-- The image of a 2-morphism is that of its class of arrows. -/
theorem homotopyBicategory_map₂ {x y : HomotopyBicategory X hX} {f g : x ⟶ y} (q : f ⟶ g) :
    (T.homotopyBicategory hX hY).map₂ q =
      ((T.homSpace (x₁ := T.obj x.obj) (y₁ := T.obj y.obj) rfl rfl).arrowHom
        (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g)).mapπ₀ q :=
  (T.homotopyBicategory_map₂_eq hX hY q).trans (T.mapπ₀_arrowHom_simplexSpace x.obj y.obj _ _ q)

variable {T} in
/-- The pseudofunctor of a family that is bijective on classes of arrows is bijective on
2-morphisms. -/
theorem bijective_homotopyBicategory_map₂ (h : ∀ (x y : X.Obj) (f g : (X.homSpace x y).Obj),
      Function.Bijective
        ((T.homSpace (x₁ := T.obj x) (y₁ := T.obj y) rfl rfl).arrowHom f g).mapπ₀)
    {x y : HomotopyBicategory X hX} {f g : x ⟶ y} :
    Function.Bijective ((T.homotopyBicategory hX hY).map₂ : (f ⟶ g) → _) := by
  have e : ((T.homotopyBicategory hX hY).map₂ : (f ⟶ g) → _) = _ :=
    funext fun q => T.homotopyBicategory_map₂ hX hY q
  rw [e]
  exact h x.obj y.obj _ _

end Diagram

end UTrans

end BraidedDualizability.BrTensModel.Small
