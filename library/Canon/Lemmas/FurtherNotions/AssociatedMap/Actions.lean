import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder

/-!
# Maps associated to strict diagrams

Let `G` be a functor from `I × {0 < 1}` to infinity-categories, for a small category `I`, and
`r : X ⟶ Y` a map of coCartesian fibrations over the nerve of `I`.  If the values of `G` at the two
ends act naturally on `X` and on `Y`, as in the classification of fibrations by strict diagrams, and
`r` commutes with the actions, then `r` is associated to the elements of `G`.

## Main definitions and results

* `FurtherNotions.AssociatedMap.StrictAction G q`: a natural action that classifies `q`.
* `FurtherNotions.AssociatedMap.isAssociatedMap_of_strictAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LeftStraighten

noncomputable section

namespace FurtherNotions.AssociatedMap

variable {I : Type u} [Category.{0} I]

/-- A natural action of the values of a strict functor `G` on the maps out of the indices, with
values in a fibration `q` over the nerve of the indices, which is an equivalence at the
identities. -/
structure StrictAction (G : I ⥤ CatObj.{u}) {X : SSet.{u}} (q : X ⟶ (nerve I : SSet.{u})) where
  /-- The objects of the value at `i` on the maps out of `i`. -/
  act (i : I) : (G.obj i).carrier ⊗ nerve (Under i) ⟶ X
  act_proj (i : I) : act i ≫ q = snd _ _ ≫ nerveMap (Under.forget i)
  act_natural {i j : I} (f : i ⟶ j) :
    (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ act j =
      (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ act i
  isCoCartesianEdge_act (i : I) (x : (G.obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌) :
    (G.obj i).carrier.IsInvertibleEdge x → IsCoCartesianEdge q ((act i).app _ (x, v))
  exists_isEquivalence (i : I) : ∃ J : (G.obj i).carrier ⟶
      (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u}),
    IsEquivalence J ∧ J ≫ (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌)).ι =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ act i

/-- An action lies over the maps out of the indices. -/
theorem StrictAction.proj_act {G : I ⥤ CatObj.{u}} {X : SSet.{u}} {q : X ⟶ (nerve I : SSet.{u})}
    (τ : StrictAction G q) {i : I} {d : SimplexCategoryᵒᵖ} (x : (G.obj i).carrier.obj d)
    (v : (nerve (Under i)).obj d) :
    q.app d ((τ.act i).app d (x, v)) = (nerveMap (Under.forget i)).app d v :=
  congrArg (fun φ : (G.obj i).carrier ⊗ nerve (Under i) ⟶ nerve I => φ.app d (x, v)) (τ.act_proj i)

/-- An action is natural. -/
theorem StrictAction.act_map {G : I ⥤ CatObj.{u}} {X : SSet.{u}} {q : X ⟶ (nerve I : SSet.{u})}
    (τ : StrictAction G q) {i j : I} (f : i ⟶ j) {d : SimplexCategoryᵒᵖ}
    (x : (G.obj i).carrier.obj d) (v : (nerve (Under j)).obj d) :
    (τ.act j).app d ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f).app d x, v) =
      (τ.act i).app d (x, (nerveMap (Under.map f)).app d v) :=
  congrArg (fun φ : (G.obj i).carrier ⊗ nerve (Under j) ⟶ X => φ.app d (x, v)) (τ.act_natural f)

variable {G : I × Fin 2 ⥤ CatObj.{u}} {X Y : SSet.{u}} {q : Y ⟶ (nerve I : SSet.{u})} {r : X ⟶ Y}

/-- The values of a functor at an end. -/
abbrev level (G : I × Fin 2 ⥤ CatObj.{u}) (ε : Fin 2) : I ⥤ CatObj.{u} :=
  CategoryTheory.Prod.sectL I ε ⋙ G

/-- The maps out of a pair as maps out of the index. -/
abbrev underIndex (p : I × Fin 2) : nerve (Under p) ⟶ nerve (Under p.1) :=
  nerveMap (Under.post (X := p) (CategoryTheory.Prod.fst I (Fin 2)))

/-- The level of a map out of a pair. -/
abbrev underLevel (p : I × Fin 2) : nerve (Under p) ⟶ (Δ[1] : SSet.{u}) :=
  nerveMap (Under.forget p) ≫ KanExtension.timesSplit I 1 ≫ snd _ _

/-- The action of the values on the cylinder. -/
def cylinderAct (τ₀ : StrictAction (level G 0) (r ≫ q)) (τ₁ : StrictAction (level G 1) q)
    (p : I × Fin 2) : (G.obj p).carrier ⊗ nerve (Under p) ⟶ mapCylinder q r :=
  match p with
  | (i, 0) => lift ((G.obj (i, 0)).carrier ◁ underIndex (i, 0) ≫ τ₀.act i)
      (snd _ _ ≫ underLevel (i, 0)) ≫ fromSource q r
  | (i, 1) => (G.obj (i, 1)).carrier ◁ underIndex (i, 1) ≫ τ₁.act i ≫ fromTarget q r

variable (τ₀ : StrictAction (level G 0) (r ≫ q)) (τ₁ : StrictAction (level G 1) q)

variable (q r) in
/-- The cylinder lies over the nerve of the pairs. -/
abbrev mapCylinder.projPairs : mapCylinder q r ⟶ (nerve (I × Fin 2) : SSet.{u}) :=
  mapCylinder.proj q r ≫ KanExtension.timesJoin I 1

/-- A map out of a pair is given by its index and its level. -/
theorem underIndex_join (p : I × Fin 2) :
    lift (underIndex p ≫ nerveMap (Under.forget p.1)) (underLevel p) ≫ KanExtension.timesJoin I 1 =
      nerveMap (Under.forget p) :=
  rfl

/-- The maps out of a pair in the last end stay there. -/
theorem underLevel_one (i : I) :
    underLevel (i, 1) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun v => SSet.stdSimplex.ext _ _ fun l =>
    le_antisymm (Fin.le_last _) (leOfHom ((show ComposableArrows (Under (i, (1 : Fin 2)))
      d.unop.len from v).obj l).hom.2)

/-- The action at the first end. -/
theorem cylinderAct_zero (i : I) : cylinderAct τ₀ τ₁ (i, 0) =
    lift ((G.obj (i, 0)).carrier ◁ underIndex (i, 0) ≫ τ₀.act i)
      (snd _ _ ≫ underLevel (i, 0)) ≫ fromSource q r :=
  rfl

/-- The action at the last end. -/
theorem cylinderAct_one (i : I) : cylinderAct τ₀ τ₁ (i, 1) =
    (G.obj (i, 1)).carrier ◁ underIndex (i, 1) ≫ τ₁.act i ≫ fromTarget q r :=
  rfl

/-- The actions lie over the maps out of the pairs. -/
theorem cylinderAct_proj (p : I × Fin 2) :
    cylinderAct τ₀ τ₁ p ≫ mapCylinder.projPairs q r = snd _ _ ≫ nerveMap (Under.forget p) := by
  obtain ⟨i, ε⟩ := p
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  match ε with
  | 0 =>
    exact congrArg (fun w => (KanExtension.timesJoin I 1).app d (w, (underLevel (i, 0)).app d x.2))
      (τ₀.proj_act x.1 ((underIndex (i, 0)).app d x.2))
  | 1 =>
    refine (congrArg
      (fun w => (KanExtension.timesJoin I 1).app d ((ι₁ : _ ⟶ nerve I ⊗ Δ[1]).app d w))
      (τ₁.proj_act x.1 ((underIndex (i, 1)).app d x.2))).trans ?_
    exact congrArg (fun w : (Δ[1] : SSet.{u}).obj d => (KanExtension.timesJoin I 1).app d
      ((nerveMap (Under.forget i)).app d ((underIndex (i, 1)).app d x.2), w))
      (congrArg (fun φ : nerve (Under (i, (1 : Fin 2))) ⟶ Δ[1] => φ.app d x.2)
        (underLevel_one i)).symm

/-- The map from the first end to the last one. -/
abbrev raise (i : I) : (i, (0 : Fin 2)) ⟶ (i, (1 : Fin 2)) :=
  Prod.mkHom (𝟙 i) (homOfLE (Fin.zero_le 1))

variable {τ₀ τ₁} (hτ : ∀ i : I, (show (G.obj (i, 0)).carrier ⟶ (G.obj (i, 1)).carrier from
  G.map (raise i)) ▷ nerve (Under i) ≫ τ₁.act i = τ₀.act i ≫ r)

include hτ in
/-- The actions are natural on the pairs. -/
theorem cylinderAct_natural {p p' : I × Fin 2} (f : p ⟶ p') :
    (show (G.obj p).carrier ⟶ (G.obj p').carrier from G.map f) ▷ nerve (Under p') ≫
        cylinderAct τ₀ τ₁ p' =
      (G.obj p).carrier ◁ nerveMap (Under.map f) ≫ cylinderAct τ₀ τ₁ p := by
  obtain ⟨i, ε⟩ := p
  obtain ⟨j, ε'⟩ := p'
  obtain ⟨f, h⟩ := f
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  match ε, ε', h with
  | 0, 0, h =>
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    exact congrArg (fun w => (fromSource q r).app d (w, (underLevel (j, 0)).app d x.2))
      (τ₀.act_map f x.1 ((underIndex (j, 0)).app d x.2))
  | 1, 1, h =>
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    exact congrArg ((fromTarget q r).app d) (τ₁.act_map f x.1 ((underIndex (j, 1)).app d x.2))
  | 0, 1, h =>
    let y := (underIndex (j, (1 : Fin 2))).app d x.2
    have hf : (⟨f, h⟩ : (i, (0 : Fin 2)) ⟶ (j, (1 : Fin 2))) =
        raise i ≫ (CategoryTheory.Prod.sectL I (1 : Fin 2)).map f :=
      Prod.ext (Category.id_comp f).symm (Subsingleton.elim _ _)
    have h₁ : (show (G.obj (i, 0)).carrier ⟶ (G.obj (j, 1)).carrier from
        G.map (⟨f, h⟩ : (i, (0 : Fin 2)) ⟶ (j, (1 : Fin 2)))).app d x.1 =
          (show ((level G 1).obj i).carrier ⟶ ((level G 1).obj j).carrier from
            (level G 1).map f).app d ((show (G.obj (i, 0)).carrier ⟶ (G.obj (i, 1)).carrier from
              G.map (raise i)).app d x.1) :=
      congrArg (fun φ : G.obj (i, 0) ⟶ G.obj (j, 1) =>
        (show (G.obj (i, 0)).carrier ⟶ (G.obj (j, 1)).carrier from φ).app d x.1)
          ((congrArg (fun φ => G.map φ) hf).trans (G.map_comp _ _))
    have h₂ : (τ₁.act j).app d ((show (G.obj (i, 0)).carrier ⟶ (G.obj (j, 1)).carrier from
        G.map (⟨f, h⟩ : (i, (0 : Fin 2)) ⟶ (j, (1 : Fin 2)))).app d x.1, y) =
          r.app d ((τ₀.act i).app d (x.1, (nerveMap (Under.map f)).app d y)) :=
      (congrArg (fun w => (τ₁.act j).app d (w, y)) h₁).trans ((τ₁.act_map f _ y).trans
        (congrArg (fun φ : (G.obj (i, 0)).carrier ⊗ nerve (Under i) ⟶ Y =>
          φ.app d (x.1, (nerveMap (Under.map f)).app d y)) (hτ i)))
    refine (congrArg ((fromTarget q r).app d) h₂).trans
      ((congrArg (fun φ : X ⟶ mapCylinder q r => φ.app d
        ((τ₀.act i).app d (x.1, (nerveMap (Under.map f)).app d y)))
          (ι₁_fromSource q r)).symm.trans ?_)
    exact congrArg (fun w : (Δ[1] : SSet.{u}).obj d => (fromSource q r).app d
      ((τ₀.act i).app d (x.1, (nerveMap (Under.map f)).app d y), w))
      (congrArg (fun φ : nerve (Under (j, (1 : Fin 2))) ⟶ Δ[1] => φ.app d x.2)
        (underLevel_one j)).symm
  | 1, 0, h => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)

/-- Splitting inverts joining. -/
theorem timesSplit_timesJoin :
    KanExtension.timesSplit I 1 ≫ KanExtension.timesJoin I 1 = 𝟙 (nerve (I × Fin 2) : SSet.{u}) :=
  rfl

instance isIso_timesJoin : IsIso (KanExtension.timesJoin I 1 : (nerve I : SSet.{u}) ⊗ Δ[1] ⟶ _) :=
  ⟨KanExtension.timesSplit I 1, KanExtension.timesJoin_timesSplit 1, timesSplit_timesJoin⟩

instance isIso_timesSplit : IsIso (KanExtension.timesSplit I 1 : _ ⟶ (nerve I : SSet.{u}) ⊗ Δ[1]) :=
  ⟨KanExtension.timesJoin I 1, timesSplit_timesJoin, KanExtension.timesJoin_timesSplit 1⟩

variable (q r) in
/-- The projection to the pairs is the projection of the cylinder. -/
theorem isPullback_projPairs :
    IsPullback (𝟙 _) (mapCylinder.proj q r) (mapCylinder.projPairs q r)
      (KanExtension.timesJoin I 1) :=
  IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩

variable (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration (r ≫ q))
  (hr : ∀ e, IsCoCartesianEdge (r ≫ q) e → IsCoCartesianEdge q (r.app _ e))

include hq hs hr

/-- The cylinder is a coCartesian fibration over the pairs. -/
theorem isCoCartesianFibration_projPairs : IsCoCartesianFibration (mapCylinder.projPairs q r) :=
  (isCoCartesianFibration_mapCylinder hq hs hr).of_isPullback
    (IsPullback.of_horiz_isIso (⟨by
      rw [Category.id_comp, Category.assoc, KanExtension.timesJoin_timesSplit, Category.comp_id]⟩ :
        CommSq (𝟙 _) (mapCylinder.projPairs q r) (mapCylinder.proj q r)
          (KanExtension.timesSplit I 1)))

/-- The objects of the values move along coCartesian edges. -/
theorem isCoCartesianEdge_cylinderAct (p : I × Fin 2) (x : (G.obj p).carrier _⦋1⦌)
    (v : (nerve (Under p)) _⦋1⦌) (hx : (G.obj p).carrier.IsInvertibleEdge x) :
    IsCoCartesianEdge (mapCylinder.projPairs q r) ((cylinderAct τ₀ τ₁ p).app _ (x, v)) := by
  have hP := isCoCartesianFibration_projPairs hq hs hr
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP
    (isPullback_projPairs q r) _).2 ?_
  obtain ⟨i, ε⟩ := p
  match ε with
  | 0 =>
    have h := τ₀.isCoCartesianEdge_act i x ((underIndex (i, 0)).app _ v) hx
    exact isCoCartesianEdge_fromSource hq hs _ _ h (hr _ h)
  | 1 =>
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_mapCylinder hq hs hr) (isPullback_fromTarget q r) _).2
        (τ₁.isCoCartesianEdge_act i x ((underIndex (i, 1)).app _ v) hx)

omit hq hs hr in
/-- An equivalence with a fibre of an end of the cylinder is one with a fibre over the pairs. -/
theorem exists_isEquivalence_pairs {Z A : SSet.{u}} {z : Z ⟶ (nerve I : SSet.{u})}
    {t : Z ⟶ mapCylinder q r} {ι : (nerve I : SSet.{u}) ⟶ nerve I ⊗ Δ[1]}
    (sq : IsPullback t z (mapCylinder.proj q r) ι) {i : I} {p : I × Fin 2}
    (hp : (ι ≫ KanExtension.timesJoin I 1).app (op ⦋0⦌) (nerveEquiv.symm i : (nerve I) _⦋0⦌) =
      (nerveEquiv.symm p : (nerve (I × Fin 2) : SSet.{u}) _⦋0⦌))
    {a : A ⟶ Z} {b : A ⟶ mapCylinder q r} (hab : a ≫ t = b)
    (h : ∃ J : A ⟶ (fibre z (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence J ∧ J ≫ (fibre z (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌)).ι = a) :
    ∃ J : A ⟶ (fibre (mapCylinder.projPairs q r)
        (nerveEquiv.symm p : (nerve (I × Fin 2) : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence J ∧ J ≫ (fibre (mapCylinder.projPairs q r)
        (nerveEquiv.symm p : (nerve (I × Fin 2) : SSet.{u}) _⦋0⦌)).ι = b := by
  obtain ⟨J, hJ, rfl⟩ := h
  have sq' := sq.paste_horiz (isPullback_projPairs q r)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq' hp
  have := hJ.2.1
  refine ⟨J ≫ e.hom, hJ.comp (isEquivalence_of_isIso e.hom), ?_⟩
  rw [Category.assoc, he, Category.comp_id, ← hab, Category.assoc]

omit hq hs hr in
/-- The values are the fibres of the cylinder. -/
theorem exists_isEquivalence_cylinderAct (p : I × Fin 2) : ∃ J : (G.obj p).carrier ⟶
      (fibre (mapCylinder.projPairs q r)
        (nerveEquiv.symm p : (nerve (I × Fin 2) : SSet.{u}) _⦋0⦌) : SSet.{u}),
    IsEquivalence J ∧ J ≫ (fibre (mapCylinder.projPairs q r)
        (nerveEquiv.symm p : (nerve (I × Fin 2) : SSet.{u}) _⦋0⦌)).ι =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 p)))) ≫ cylinderAct τ₀ τ₁ p := by
  obtain ⟨i, ε⟩ := p
  match ε with
  | 0 =>
    refine exists_isEquivalence_pairs (isPullback_fromSource q r) (ComposableArrows.ext₀ rfl) ?_
      (τ₀.exists_isEquivalence i)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg₂
      (fun (v : ComposableArrows (Under i) d.unop.len) (w : (Δ[1] : SSet.{u}).obj d) =>
        (fromSource q r).app d ((τ₀.act i).app d (x, v), w)) ?_
      (SSet.stdSimplex.ext _ _ fun l => rfl)
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  | 1 =>
    refine exists_isEquivalence_pairs (isPullback_fromTarget q r) (ComposableArrows.ext₀ rfl) ?_
      (τ₁.exists_isEquivalence i)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg (fun v : ComposableArrows (Under i) d.unop.len =>
      (fromTarget q r).app d ((τ₁.act i).app d (x, v))) ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

include hτ in
/-- **Maps of strict diagrams.**  Let the values of `G` at the two ends act naturally on `X` and on
`Y`, and let `r` commute with the actions and the maps between the ends.  Then `r` is associated to
the elements of every diagram equivalent to `G`. -/
theorem isAssociatedMap_of_strictAction
    {D : SSet.uliftFunctor.{u + 1, u}.obj ((nerve I : SSet.{u}) ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hD : AreNaturallyEquivalent D
      (SSet.uliftFunctor.{u + 1, u}.map (KanExtension.timesJoin I 1) ≫ strictDiagram G)) :
    IsAssociatedMap (catElements.proj D) q r := by
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram
    (isCoCartesianFibration_projPairs hq hs hr) (cylinderAct τ₀ τ₁) (cylinderAct_proj τ₀ τ₁)
    (cylinderAct_natural hτ) (isCoCartesianEdge_cylinderAct hq hs hr)
    exists_isEquivalence_cylinderAct
  let D' := SSet.uliftFunctor.{u + 1, u}.map (KanExtension.timesJoin I 1) ≫ strictDiagram G
  have : Quasicategory (nerve I ⊗ Δ[1] : SSet.{u}) :=
    quasicategory_of_iso (asIso (KanExtension.timesSplit I 1))
  have hC := isCoCartesianFibration_mapCylinder hq hs hr
  have hD' := isCoCartesianFibration_catElementsProj D'
  have hDD := isCoCartesianFibration_catElementsProj D
  have hG := isCoCartesianFibration_catElementsProj (strictDiagram G)
  have := hC.1
  have := hD'.1
  have := hDD.1
  have := hG.1
  have : Quasicategory (mapCylinder q r) := quasicategory_of_innerFibration (mapCylinder.proj q r)
  have : Quasicategory (catElements D') := quasicategory_of_innerFibration (catElements.proj D')
  have : Quasicategory (catElements D) := quasicategory_of_innerFibration (catElements.proj D)
  have : Quasicategory (catElements (strictDiagram G)) :=
    quasicategory_of_innerFibration (catElements.proj (strictDiagram G))
  let a : catElements D' ⟶ catElements (strictDiagram G) :=
    elementsPull CatObj.forget (KanExtension.timesJoin I 1) (strictDiagram G)
  have sq : IsPullback a (catElements.proj D') (catElements.proj (strictDiagram G))
      (KanExtension.timesJoin I 1) := isPullback_elementsPull CatObj.forget _ _
  have : IsIso a := sq.isIso_fst_of_isIso
  have he : IsEquivalenceOver (catElements.proj D') (mapCylinder.proj q r) (a ≫ f) := by
    refine ((isEquivalence_of_isIso a).comp hf.2.isEquivalence).isEquivalenceOver hD' hC ?_
    rw [← cancel_mono (KanExtension.timesJoin I 1), Category.assoc, Category.assoc]
    exact (congrArg (a ≫ ·) hf.2.1).trans sq.w
  obtain ⟨he₀, g, hg, h₁, h₂⟩ := he
  have hg' : IsEquivalenceOver (mapCylinder.proj q r) (catElements.proj D') g :=
    ⟨hg, _, he₀, CatTransfer.areNaturallyEquivalentOver_symm hC h₂,
      CatTransfer.areNaturallyEquivalentOver_symm hD' h₁⟩
  obtain ⟨b, hb⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hD
  exact isAssociatedMap_of_isEquivalenceOver hq hs hr hDD
    ((hg'.isEquivalence.comp hb.isEquivalence).isEquivalenceOver hC hDD (by
      rw [Category.assoc, hb.1, hg]))

end FurtherNotions.AssociatedMap

end
