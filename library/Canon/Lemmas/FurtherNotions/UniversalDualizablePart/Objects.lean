import Canon.Lemmas.HigherCat.InftyNCatPointHom
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.StrictFunctors
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Objects of a symmetric monoidal (∞,n)-category in a model

An object of a `Γ`-object of (∞,n)-categories gives an arrow from the point in every model, and
every arrow from the point to the image of the `Γ`-object is homotopic to one of these.  A functor
between diagrams has a component at `⟨1⟩`, which acts on objects by composition.

## Main definitions and results

* `FurtherNotions.objectEdge`: the arrow of an object; `FurtherNotions.exists_objectEdge`.
* `FurtherNotions.component`: the component of a functor at `⟨1⟩`.
* `FurtherNotions.objectEdgeComp`: the image of a strict map acts on objects as the map does.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat HigherCat HigherCat.InftyNCat CobordismGeneral.Localisation

namespace FurtherNotions

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)
  {A B : SegalGamma ⥤ InftyNCat.{u} n}

/-- The arrow of the model that picks an object. -/
noncomputable def objectEdge (x : (B.obj (1 : ℕ)).obj.Obj) :
    Edge (imagePoint L) ((imageDiagram L B).app _ (SegalGamma.vertex (1 : ℕ))) :=
  ((nerve.edgeMk (pick x)).map L).ofEq rfl (congrArg (L.app _) (ComposableArrows.ext₀ rfl))

section Component

variable {X Y Z : SegalGamma.liftedNerve.{u + 1} ⟶ C}

/-- The component at `⟨1⟩` of a functor between diagrams. -/
noncomputable def component (F : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
    (diagramVertex X) (diagramVertex Y)) :
    Edge (X.app _ (SegalGamma.vertex (1 : ℕ))) (Y.app _ (SegalGamma.vertex (1 : ℕ))) :=
  (F.map (evalAt C (SegalGamma.vertex (1 : ℕ)))).ofEq (evalAt_app_diagramVertex X _)
    (evalAt_app_diagramVertex Y _)

/-- The component of a composite is a composite of the components. -/
noncomputable def componentComp {F : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
    (diagramVertex X) (diagramVertex Y)}
    {G : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C) (diagramVertex Y) (diagramVertex Z)}
    {H : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C) (diagramVertex X) (diagramVertex Z)}
    (s : Edge.CompStruct F G H) : Edge.CompStruct (component F) (component G) (component H) :=
  (s.map (evalAt C (SegalGamma.vertex (1 : ℕ)))).ofEq rfl rfl rfl

end Component

/-- The component of the image of a strict map is the image of its component. -/
theorem component_imageFunctor_edge (φ : A ⟶ B) :
    (component (imageFunctor L φ)).edge = ((nerve.edgeMk (φ.app (1 : ℕ))).map L).edge := by
  change (evalAt C (SegalGamma.vertex (1 : ℕ))).app _ (((ihom (bigNerve SegalGamma)).map L).app _
    (yonedaEquiv (curry (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ φ))))) = _
  rw [← yonedaEquiv_comp, ← curry_natural_right, ← yonedaEquiv_comp, curry_comp_evalAt,
    ← Category.assoc, yonedaEquiv_comp]
  exact congrArg (L.app _) (component_chainFamily φ (1 : ℕ))

/-- The map that picks an object has that object. -/
theorem pointValue_pick {E : InftyNCat.{u} n} (x : E.obj.Obj) : pointValue (pick x) = x := by
  have h₀ : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun _ => Subsingleton.elim _ _
  change yonedaEquiv (yonedaEquiv.symm _) = x
  erw [Equiv.apply_symm_apply, h₀, op_id, E.obj.map_id]
  rfl

/-- The image of a strict map acts on objects as the map does. -/
noncomputable def objectEdgeComp (φ : A ⟶ B) (x : (A.obj (1 : ℕ)).obj.Obj) :
    Edge.CompStruct (objectEdge L x) (component (imageFunctor L φ))
      (objectEdge L (((φ.app (1 : ℕ)).hom.app (op (zeroIndex n))).app _ x)) :=
  (((nerve.nonempty_compStruct_iff (pick x) (φ.app (1 : ℕ)) _).2
    ((pointValue_bijective _).1 (by
      rw [pointValue_comp, pointValue_pick, pointValue_pick]))).some.map L).ofEq rfl
        (component_imageFunctor_edge L φ).symm rfl

variable {L}

/-- Every arrow from the point to the image of a `Γ`-object is homotopic to that of an object. -/
theorem exists_objectEdge (hL : IsModel L)
    (e : Edge (imagePoint L) ((imageDiagram L B).app _ (SegalGamma.vertex (1 : ℕ)))) :
    ∃ x, Nonempty (Edge.CompStruct (objectEdge L x) (Edge.id _) e) := by
  obtain ⟨CSS, f, hf, rfl⟩ := hL
  have := hf.2.1
  have hv : (imageDiagram (CSS.loc ≫ f) B).app _ (SegalGamma.vertex (1 : ℕ)) =
      (CSS.loc ≫ f).app (op ⦋0⦌) (nerveEquiv.symm (B.obj (1 : ℕ))) :=
    congrArg ((CSS.loc ≫ f).app _) (ComposableArrows.ext₀ rfl)
  obtain ⟨p, ⟨s⟩⟩ := exists_homotopicL_of_surjective
    (isLocalizationAt_comp_of_isEquivalence CSS.isLocalization hf)
    (fun φ => exists_Q_map_eq_of_point φ) (e.ofEq rfl hv)
  have hp : pick (pointValue p) = p := (pointValue_bijective _).1 (pointValue_pick _)
  exact ⟨pointValue p, ⟨(Edge.CompStruct.ofTruncated s).ofEq
    (congrArg (fun q => ((nerve.edgeMk q).map (CSS.loc ≫ f)).edge) hp.symm)
    (congrArg (fun v => (Edge.id v).edge) hv.symm) rfl⟩⟩

/-- Strict maps with homotopic images in a localisation have the same class. -/
theorem Q_map_eq_of_compStruct {E : Type (u + 1)} [Category.{u} E] {W : MorphismProperty E}
    {L : nerve E ⟶ C} (hL : IsLocalizationAt (fun e => W (e : ComposableArrows E 1).hom) L)
    {a b : E} {p q : a ⟶ b} (h : Nonempty (Edge.CompStruct ((nerve.edgeMk p).map L) (Edge.id _)
      ((nerve.edgeMk q).map L))) : W.Q.map p = W.Q.map q := by
  obtain ⟨F, ⟨ψ⟩⟩ := exists_extension_of_isLocalizationAt hL W.Q
    fun _ _ _ hf => Localization.inverts W.Q W _ hf
  obtain ⟨s⟩ := h
  have key : (functorOfMap (L ≫ F)).map p = (functorOfMap (L ≫ F)).map q :=
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ((congrArg nerve.homEquiv
      (Edge.map_id _ F)).trans (nerve.homEquiv_id _)).symm)).trans (nerve.homEquiv_comp (s.map F))
  rw [← NatIso.naturality_1 ψ p, ← NatIso.naturality_1 ψ q, key]

/-- Different elements of a `Γ`-set have different arrows. -/
theorem eq_of_objectEdge (hL : IsModel L) {S : SegalGamma ⥤ Type u} {x y : S.obj (1 : ℕ)}
    (h : Nonempty (Edge.CompStruct (objectEdge L (B := S ⋙ discreteObject n) x) (Edge.id _)
      (objectEdge L (B := S ⋙ discreteObject n) y))) : x = y := by
  obtain ⟨CSS, f, hf, rfl⟩ := hL
  obtain ⟨s⟩ := h
  have hv : (imageDiagram (CSS.loc ≫ f) (S ⋙ discreteObject n)).app _
      (SegalGamma.vertex (1 : ℕ)) = (CSS.loc ≫ f).app (op ⦋0⦌)
        (nerveEquiv.symm ((S ⋙ discreteObject n).obj (1 : ℕ))) :=
    congrArg ((CSS.loc ≫ f).app _) (ComposableArrows.ext₀ rfl)
  have key := (Q_map_eq_iff_π₀_of_point _ _).1 (Q_map_eq_of_compStruct
    (isLocalizationAt_comp_of_isEquivalence CSS.isLocalization hf)
    ⟨s.ofEq rfl (congrArg (fun v => (Edge.id v).edge) hv) rfl⟩)
  exact congrArg (π₀DiscreteEquiv (S.obj (1 : ℕ)))
    ((congrArg π₀.mk (pointValue_pick (E := (S ⋙ discreteObject n).obj (1 : ℕ)) x)).symm.trans
      (key.trans (congrArg π₀.mk (pointValue_pick (E := (S ⋙ discreteObject n).obj (1 : ℕ)) y))))

end FurtherNotions
