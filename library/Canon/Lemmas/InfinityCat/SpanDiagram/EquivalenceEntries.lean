import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.SpanDiagram.EdgeFactorisation
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleInsertion

/-!
# Correspondences of tuples with entries in a class of maps

Let a map out of the correspondences of tuples invert the edges over invertible maps whose maps of
entries are in a class, such as that of equivalences.  An edge with such backward legs is then
coCartesian as soon as its forward leg is.  Over an inert map with entries in the class the
forward leg reduces to a pure projection, and out of the empty tuple to that of the units.

## Main results

* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_of_forward`
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_forward_of_isInert`
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_forward_of_isEmpty`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}

/-- All maps of entries of a correspondence are in a class. -/
def HasEntriesIn (W : MorphismProperty C) {n : SimplexCategoryᵒᵖ}
    (z : (spanDiagramsOver F toFinPtd).obj n) : Prop :=
  ∀ {x y : SpanShape.{u} n.unop.len} (h : x ≤ y) i j
    (hij : (z.1.1.1.map (homOfLE h)).index i = some j),
      W ((z.1.1.1.map (homOfLE h)).map i j hij)

variable {T : SSet.{u + 1}} {q : T ⟶ nerve FinPtd.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  {W : MorphismProperty C}
  (hinv : ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), IsIso (toFinPtd.map (e.1.1.1.map (homOfLE h)))) →
      HasEntriesIn W e → T.IsInvertibleEdge (Φ.app _ e))
  (hadm : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))
  (hq : InnerFibration q)

include hinv hq

/-- **An edge whose backward leg has entries in the class is coCartesian when its forward leg
is.** -/
theorem isCoCartesianEdge_of_forward (e : (spanDiagramsOver F toFinPtd) _⦋1⦌)
    (hback : ∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last → ∀ i j
      (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
        W ((e.1.1.1.map (homOfLE h)).map i j hij))
    (hfwd : IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁
      (e.1.1.1.map ((SpanShape.initialFunctor 1).map (homOfLE (Fin.zero_le 1)))))))) :
    IsCoCartesianEdge q (Φ.app _ e) :=
  isCoCartesianEdge_of_legs Φ hq e
    (by rw [forwardPart_eq hadm]; exact hfwd)
    (hinv _ (fun h => isIso_map_backwardPart e h) fun h i j hij =>
      hback ((SpanShape.mapEnds OrderHom.id (OrderHom.const (Fin 2) (Fin.last 1))
        fun _ => Fin.le_last _).map (homOfLE h)).le rfl i j hij)

variable [W.ContainsIdentities]

omit hq in
/-- The forward edge of a map over an invertible one with entries in the class is inverted. -/
theorem isInvertibleEdge_forward {X Y : PointedTuple C} (f : X ⟶ Y)
    (hf : IsIso (toFinPtd.map f)) (hW : ∀ i j (h : f.index i = some j), W (f.map i j h)) :
    T.IsInvertibleEdge (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  have hid : ∀ Z : PointedTuple C, IsIso (toFinPtd.map (𝟙 Z)) ∧
      ∀ i j (h : (𝟙 Z : Z ⟶ Z).index i = some j), W ((𝟙 Z : Z ⟶ Z).map i j h) :=
    fun Z => ⟨inferInstance, fun i j h => by
      obtain rfl : i = j := Option.some.inj h
      exact W.id_mem _⟩
  have key : ∀ {a b : Fin 2} (φ : a ⟶ b),
      IsIso (toFinPtd.map ((ComposableArrows.mk₁ f).map φ)) ∧
        ∀ i j (h : ((ComposableArrows.mk₁ f).map φ).index i = some j),
          W (((ComposableArrows.mk₁ f).map φ).map i j h) := by
    intro a b φ
    fin_cases a <;> fin_cases b
    · exact hid X
    · exact ⟨hf, hW⟩
    · exact absurd (leOfHom φ) (by decide)
    · exact hid Y
  exact hinv _ (fun h => (key ((SpanShape.lastFunctor 1).map (homOfLE h))).1)
    fun h => (key ((SpanShape.lastFunctor 1).map (homOfLE h))).2

/-- **Over an inert map a forward leg with entries in the class is coCartesian** when pure
projections are. -/
theorem isCoCartesianEdge_forward_of_isInert
    (hpure : ∀ {X Y : PointedTuple C} (f : X ⟶ Y), FinPtd.IsInert (toFinPtd.map f) →
      (∀ i j (h : f.index i = some j), IsIso (f.map i j h)) →
        IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ f))))
    {X Y : PointedTuple C} (f : X ⟶ Y) (hi : FinPtd.IsInert (toFinPtd.map f))
    (hW : ∀ i j (h : f.index i = some j), W (f.map i j h)) :
    IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  choose ι hι hu using hi
  let M : PointedTuple C := ⟨Y.index, fun j => X.obj (ι j)⟩
  let f₁ : X ⟶ M := ⟨f.index, fun i j h => eqToHom (congrArg X.obj (hu j i h).symm)⟩
  let f₂ : M ⟶ Y := ⟨some, fun j j' h => f.map (ι j) j' (Option.some.inj h ▸ hι j)⟩
  have hf : f = f₁ ≫ f₂ := Hom.ext' (funext fun i => (Option.bind_fun_some _).symm)
    fun i j h h' => by
      refine Eq.trans ?_ (Hom.comp_map f₁ f₂ (j := j) h rfl h').symm
      have hij : i = ι j := hu j i h
      subst hij
      exact (Category.comp_id _).symm
  rw [hf]
  refine isCoCartesianEdge_forward_comp Φ hadm hq f₁ f₂
    (hpure f₁ (fun j => ⟨ι j, hι j, hu j⟩) fun i j h => ?_)
    (isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _)
      (isInvertibleEdge_forward Φ hinv hadm f₂ (inferInstance : IsIso (𝟙 Y.index))
        fun j j' h => hW _ _ _))
  exact (inferInstance : IsIso (eqToHom (congrArg X.obj (hu j i h).symm)))

variable {one : C} (hone : IsTerminal one)

/-- **Out of the empty tuple** a forward leg into entries whose maps to the terminal object are
in the class is coCartesian when that into units is. -/
theorem isCoCartesianEdge_forward_of_isEmpty {X Y : PointedTuple C} (f : X ⟶ Y)
    [IsEmpty (Fin X.index.card)] (hY : ∀ j, W (hone.from (Y.obj j)))
    (hunit : ∀ g : X ⟶ (PointedTuple.units hone).obj Y.index,
      IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ g)))) :
    IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  let f₁ : X ⟶ (PointedTuple.units hone).obj Y.index := ⟨f.index, fun i _ _ => isEmptyElim i⟩
  let f₂ : (PointedTuple.units hone).obj Y.index ⟶ Y := ⟨some, fun j j' _ => hone.from (Y.obj j')⟩
  have hf : f = f₁ ≫ f₂ := Hom.ext' (funext fun i => isEmptyElim i) fun i => isEmptyElim i
  rw [hf]
  exact isCoCartesianEdge_forward_comp Φ hadm hq f₁ f₂ (hunit f₁)
    (isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _)
      (isInvertibleEdge_forward Φ hinv hadm f₂ (inferInstance : IsIso (𝟙 Y.index))
        fun _ j' _ => hY j'))

end InfinityCat.spanDiagramsOver
