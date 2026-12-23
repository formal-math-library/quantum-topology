import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.StringSpans

/-!
# The cells of iterated spans given by strings

The strings of spans that a map of spaces gives are natural in the numbers of steps.  So the
bisimplicial space of the simplicial category of strings maps to that of the cells of iterated
spans.

## Main definitions

* `HigherCat.SpanLegs.realize`: chains of maps of strings as grids of iterated spans.
* `HigherCat.SpanLegs.stringCells`: the map of bisimplicial spaces.
* `HigherCat.SpanLegs.cellsUnit`: the Kan replacement of the cells of iterated spans.
-/

open CategoryTheory Simplicial Opposite CobordismGeneral.Algebras Supplements

namespace HigherCat.SpanLegs

noncomputable section

variable {n p : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] {S : Set R}
  {M G : (BaseShape n p m)ᵒᵖ × R ⥤ SSet.{0}} {f : M ⟶ G}

variable (hp : p + 1 < n) (hf : IsSpanLeg S f)

/-- Restriction of diagrams along a monotone map of shapes. -/
abbrev restrictShapes {P Q : Type} [Preorder P] [Preorder Q] (g : P →o Q) :
    (Qᵒᵖ × R ⥤ SSet.{0}) ⥤ Pᵒᵖ × R ⥤ SSet.{0} :=
  (Functor.whiskeringLeft _ _ _).obj (g.monotone.functor.op.prod (𝟭 R))

/-- The strings of spans as grids of iterated spans. -/
def realize (ab : SimplexCategory × SimplexCategory) :
    Core (ComposableArrows (AdjString ab.1) ab.2.len) ⥤
      EquivalenceCategory (IsSpanDiagram S m ((cellIndexFunctor (p + 1) n).obj ab)) :=
  EquivalenceCategory.lift
    (Core.inclusion _ ⋙ stringSpans f ab ⋙ restrictShapes (toCellShape hp ab))
    (fun c => hf.isSpanDiagram_stringSpans hp c.of)
    fun _ _ => isWeakEquivalence_of_isIso _

/-- Functors to the category of equivalences are determined by their diagrams. -/
theorem functor_ext_forget {D : Type} [SmallCategory D] {P : ObjectProperty (D ⥤ SSet.{0})}
    {A : Type*} [Category* A] {Φ Ψ : A ⥤ EquivalenceCategory P}
    (h : Φ ⋙ EquivalenceCategory.forget P = Ψ ⋙ EquivalenceCategory.forget P) : Φ = Ψ := by
  have : (EquivalenceCategory.forget P).Faithful := ⟨fun h => Subtype.ext h⟩
  exact functor_eq_of_comp_eq _ (fun _ _ h => EquivalenceCategory.ext h) h

/-- Reindexing the shapes of cells. -/
theorem restrictShapes_toCellShape {ab ab' : SimplexCategory × SimplexCategory} (θ : ab' ⟶ ab) :
    restrictShapes (R := R) (toCellShape (m := m) hp ab) ⋙
        restrictShapes (SpanShape.map (𝟙 m) ((cellIndexFunctor (p + 1) n).map θ)) =
      restrictShapes (CellShape.map θ) ⋙ restrictShapes (toCellShape hp ab') :=
  congrArg restrictShapes (OrderHom.ext ((toCellShape hp ab).comp
    (SpanShape.map (𝟙 m) ((cellIndexFunctor (p + 1) n).map θ)))
    ((CellShape.map θ).comp (toCellShape hp ab')) (funext (toCellShape_map hp θ)))

/-- The strings of spans are natural. -/
theorem realize_naturality {ab ab' : SimplexCategory × SimplexCategory} (θ : ab' ⟶ ab)
    {K : ComposableArrows (AdjString ab.1) ab.2.len ⥤ ComposableArrows (AdjString ab'.1) ab'.2.len}
    (hK : K ⋙ stringSpans f ab' = stringSpans f ab ⋙ restrictShapes (CellShape.map θ)) :
    K.core ⋙ realize hp hf ab' =
      realize hp hf ab ⋙ spanReindex S (𝟙 m) ((cellIndexFunctor (p + 1) n).map θ) :=
  functor_ext_forget ((congrArg (fun Φ => Core.inclusion _ ⋙ Φ ⋙
      restrictShapes (toCellShape hp ab')) hK).trans (congrArg
    (fun Φ => Core.inclusion _ ⋙ stringSpans f ab ⋙ Φ) (restrictShapes_toCellShape hp θ).symm))

variable (n S m) in
/-- The iterated spans before their Kan replacement. -/
abbrev spanNerves : NUpleSimplicialSpace.{1} n :=
  (Functor.curry.obj (spanNerve n S)).obj m

variable (n S m) in
/-- The Kan replacement of the cells. -/
def cellsUnit (j : ℕ) : (spanNerves n m S).cells j ⟶ ((spans n S).obj m).cells j :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor j n).op
    ((Functor.curry.map (Functor.whiskerLeft (spanNerve n S) kanReplacementUnit)).app m)))

/-- Fewer steps in the second direction. -/
theorem realize_restrictChain {a b b' : SimplexCategory} (θ : b' ⟶ b) :
    (restrictChain (AdjString a) θ).core ⋙ realize hp hf (a, b') = realize hp hf (a, b) ⋙
      spanReindex S (𝟙 m) ((cellIndexFunctor (p + 1) n).map
        (Prod.mkHom (𝟙 a) θ : (a, b') ⟶ (a, b))) :=
  realize_naturality hp hf (ab := (a, b)) (ab' := (a, b')) (Prod.mkHom (𝟙 a) θ) rfl

/-- Fewer steps in the first direction. -/
theorem realize_chainPull {a a' b : SimplexCategory} (θ : a' ⟶ a) :
    ((Functor.whiskeringRight (Fin (b.len + 1)) _ _).obj (adjStrings.map θ.op).toFunctor).core ⋙
      realize hp hf (a', b) = realize hp hf (a, b) ⋙
      spanReindex S (𝟙 m) ((cellIndexFunctor (p + 1) n).map
        (Prod.mkHom θ (𝟙 b) : (a', b) ⟶ (a, b))) :=
  realize_naturality hp hf (ab := (a, b)) (ab' := (a', b)) (Prod.mkHom θ (𝟙 b)) rfl

/-- The cells of iterated spans given by a leg. -/
def stringCells : levelNerves adjStrings ⟶ (spanNerves n m S).cells (p + 1) where
  app a :=
    { app b := nerveMap (realize hp hf (a.unop, b.unop))
      naturality _ _ θ := congrArg nerveMap (realize_restrictChain hp hf θ.unop) }
  naturality _ _ θ := NatTrans.ext (funext fun _ => congrArg nerveMap
    (realize_chainPull hp hf θ.unop))

end

end HigherCat.SpanLegs
