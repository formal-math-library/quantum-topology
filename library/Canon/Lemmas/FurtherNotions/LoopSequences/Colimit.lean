import Canon.Lemmas.FurtherNotions.FilteredAlgebras.TruncatedColimits
import Canon.Lemmas.FurtherNotions.LoopSequences.Prestack

/-!
# Sequences of loops do not preserve filtered colimits

Over the field with two elements the families of the algebra with one class in degree one, with a
member for each number from `j` on, form a filtered diagram of `1`-truncated algebras.  The loops at
the single places become constant at stages that have no bound.  So the prestack of sequences of
loops does not preserve the colimit of this diagram.

## Main results

* `FurtherNotions.LoopSequences.isTruncated_places`: the stages are `1`-truncated.
* `FurtherNotions.LoopSequences.loopPrestack.not_preserves_one`
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions.LoopSequences

open animatedAlgebras CocycleAlgebra

/-- The functions on a set with values in an algebra. -/
def functions : Typeᵒᵖ ⥤ CommAlgCat.{0} F₂ ⥤ CommAlgCat.{0} F₂ where
  obj T :=
    { obj := fun B => CommAlgCat.of F₂ (T.unop → B)
      map := fun f => CommAlgCat.ofHom (f.hom.compLeft T.unop) }
  map g :=
    { app := fun B =>
        CommAlgCat.ofHom (AlgHom.pi fun t => Pi.evalAlgHom F₂ (fun _ => B) (g.unop t)) }

/-- The families of the algebra with one class in degree one, on the places from `j` on. -/
def places : ℕ ⥤ SimplicialObject (CommAlgCat.{0} F₂) where
  obj j := algebra 1 ⋙ functions.obj (op {l : ℕ // j ≤ l})
  map f := Functor.whiskerLeft (algebra 1)
    (functions.map (Quiver.Hom.op (↾fun l => ⟨l.1, (leOfHom f).trans l.2⟩)))

/-- The space of elements at a stage. -/
abbrev placesSpace (j : ℕ) : InfinityCat.Kan.{0} :=
  (elements F₂).obj (places.obj j)

variable {K : SSet.{0}} {j : ℕ}

/-- A family of maps, as a map to the space of a stage. -/
def tuple (g : {l : ℕ // j ≤ l} → (K ⟶ (space 1).obj)) : K ⟶ (placesSpace j).obj where
  app d := ↾fun x (i : Fin 1) l => (g l).app d x i
  naturality d e θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun (i : Fin 1) => funext fun l => ?_
    exact congrFun (NatTrans.naturality_apply (g l) θ x) i

/-- The value at a place. -/
def atPlace (l : {l : ℕ // j ≤ l}) : (placesSpace j).obj ⟶ (space 1).obj where
  app d := ↾fun x (i : Fin 1) => x i l

/-- The values of a family at a place. -/
theorem tuple_atPlace (g : {l : ℕ // j ≤ l} → (K ⟶ (space 1).obj)) (l : {l : ℕ // j ≤ l}) :
    tuple g ≫ atPlace l = g l :=
  rfl

/-- A map to the space of a stage extends to the simplex when its values at the places do. -/
theorem extendsToSimplex_iff {m : ℕ} (g : sphere.{0} m ⟶ (placesSpace j).obj) :
    ExtendsToSimplex g ↔ ∀ l, ExtendsToSimplex (g ≫ atPlace l) := by
  refine ⟨fun ⟨G, hG⟩ l => ⟨G ≫ atPlace l, by rw [← hG, Category.assoc]⟩, fun h => ?_⟩
  choose G hG using h
  exact ⟨tuple G, (congrArg tuple (funext hG) :)⟩

/-- A class of maps from a sphere is constant exactly when the map extends to the simplex. -/
theorem isConstantClass_classOf_iff {X : InfinityCat.Kan.{0}} {m : ℕ} (g : sphere.{0} m ⟶ X.obj) :
    IsConstantClass (X := X) (classOf (sphere.{0} m) g) ↔ ExtendsToSimplex g := by
  have : SSet.KanComplex ((ObjectProperty.ι fun Y : SSet.{0} => Y.KanComplex).obj X) := X.property
  refine ⟨?_, fun h => ⟨_, (classOf_eq_of_extends h).symm⟩⟩
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  exact (extendsToSimplex_iff_of_classOf_eq ha.symm).2 ⟨SSet.const x, SSet.comp_const _ _⟩

/-- Where all maps from a sphere extend to the simplex, evaluation of their classes is injective. -/
theorem injective_evaluateClass_of_extends {m : ℕ} {X Y : InfinityCat.Kan.{0}} (e : X = Y)
    (h : ∀ g : sphere.{0} m ⟶ Y.obj, ExtendsToSimplex g) :
    Function.Injective (evaluateClass (basePoint.{0} m) (X := X.obj)) := by
  subst e
  intro c c' hc
  obtain ⟨g, rfl⟩ := classOf_surjective _ c
  obtain ⟨g', rfl⟩ := classOf_surjective _ c'
  rw [evaluateClass_classOf, evaluateClass_classOf] at hc
  rw [classOf_eq_of_extends (h g), classOf_eq_of_extends (h g'), hc]

/-- The stages are `1`-truncated. -/
theorem isTruncated_places (j : ℕ) :
    IsTruncated 1 (simplicialSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (places.obj j))) :=
  fun m hm => (subsingleton_homotopyGroup_iff_injective _ _ m).2
    (injective_evaluateClass_of_extends (kanObj_simplicial (m := op ⦋0⦌) _ _) fun g =>
      (extendsToSimplex_iff (j := j) g).2 fun l => extendsToSimplex (by simpa using hm) _)

/-- The loop at the place `i`, at the stage `j`. -/
def loopAt (i j : ℕ) : sphere.{0} 1 ⟶ (placesSpace j).obj :=
  tuple fun l => if l.1 = i then sphereClass (b := 1) (m := 1) ⟨le_rfl, by simp⟩ else
    SSet.const fun _ : Fin 1 => (0 : TrivSqZeroExt F₂ (cocycles 1 0))

/-- The loop at the place `i` is constant from the stage after `i` on. -/
theorem isConstantClass_loopAt_iff (i j : ℕ) :
    IsConstantClass (X := placesSpace j) (classOf (sphere.{0} 1) (loopAt i j)) ↔ i < j := by
  rw [isConstantClass_classOf_iff, extendsToSimplex_iff]
  refine ⟨fun h => ?_, fun h l => ?_⟩
  · by_contra hij
    have := h ⟨i, not_lt.1 hij⟩
    rw [loopAt, tuple_atPlace, if_pos rfl] at this
    exact not_extendsToSimplex_sphereClass _ this
  · rw [loopAt, tuple_atPlace, if_neg (h.trans_le l.2).ne']
    exact ⟨SSet.const _, SSet.comp_const _ _⟩

/-- The stages, as a map of nerves. -/
def placesMap :
    (nerve (AsSmall.{1} ℕ) : SSet.{1}) ⟶ nerve (SimplicialObject (CommAlgCat.{0} F₂)) where
  app d := ↾fun x : ComposableArrows (AsSmall.{1} ℕ) d.unop.len => x ⋙ AsSmall.down ⋙ places
  naturality _ _ _ := rfl

namespace loopPrestack

/-- The loops of simplicial algebras. -/
theorem ofSimplicialAlgebraFunctor_loopMap :
    ofSimplicialAlgebraFunctor F₂ ≫ loopMap F₂ = nerveMap (elements F₂ ⋙ loops) := by
  rw [loopMap, ← Category.assoc, ofSimplicialAlgebraFunctor_animatedValue,
    Category.assoc]
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_loops d.unop.len _

/-- The loop at the place `i`, up to constant loops. -/
abbrev loop (i j : ℕ) : loops.obj (placesSpace j) :=
  Quotient.mk _ (classOf (sphere.{0} 1) (loopAt i j))

/-- The constant loop at zero. -/
abbrev constantLoop (j : ℕ) : loops.obj (placesSpace j) :=
  Quotient.mk _ (classOf (sphere.{0} 1) (SSet.const (Y := (placesSpace j).obj) fun _ : Fin 1 => 0))

/-- The loop at the place `i` becomes constant at the stage after `i`. -/
theorem loop_eq_iff {i j : ℕ} (f : 0 ⟶ j) :
    loops.map ((elements F₂).map (places.map f)) (loop i 0) =
      loops.map ((elements F₂).map (places.map f)) (constantLoop 0) ↔ i < j := by
  have hc : IsConstantClass (X := placesSpace j) (classOf (sphere.{0} 1)
      (SSet.const (Y := (placesSpace j).obj) fun _ : Fin 1 => 0)) := ⟨π₀.mk fun _ : Fin 1 => 0, rfl⟩
  change loop i j = constantLoop j ↔ i < j
  rw [← isConstantClass_loopAt_iff]
  exact ⟨fun h => (Quotient.exact h).elim (fun e => e ▸ hc) And.left,
    fun h => Quotient.sound (Or.inr ⟨h, hc⟩)⟩

/-- **Sequences of loops do not preserve filtered colimits of `1`-truncated algebras.** -/
theorem not_preserves_one :
    ¬Prestack.PreservesFilteredColimitsOfTruncated 1 (loopPrestack F₂) := fun hY => by
  let p : nerve (AsSmall.{1} ℕ) ⟶ (truncated (k := F₂) 1 : SSet.{1}) :=
    Subcomplex.lift (placesMap ≫ ofSimplicialAlgebraFunctor F₂) (range_le_fullSubcomplex _
      (nerveEquiv.symm.surjective.forall.2 fun ⟨j⟩ => isTruncated_places j))
  obtain ⟨h, x, h₀, hh⟩ := exists_isColimitCocone_truncated p
  refine not_isWeakEquivalence_sequences (x := x.1)
    (t := placesMap ≫ nerveMap (elements F₂ ⋙ loops)) ?_ ?_
    (v := nerveEquiv.symm (AsSmall.up.obj 0)) (fun i => loop i 0) (fun _ => constantLoop 0)
    (fun i => ?_) ?_ (hY ℕ h x hh)
  · rw [← Category.assoc, hh.1]
    rfl
  · rw [← ofSimplicialAlgebraFunctor_loopMap, Category.assoc, ← Category.assoc ι₀, h₀]
    rfl
  · let f : 0 ⟶ i + 1 := homOfLE (Nat.zero_le _)
    exact ⟨_, nerve.edgeMk (AsSmall.up.map f), (loop_eq_iff f).2 i.lt_succ_self⟩
  · refine nerveEquiv.symm.surjective.forall.2 fun ⟨j⟩ e => ?_
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨j, fun h => lt_irrefl j ((loop_eq_iff f.down).1 h)⟩

end loopPrestack

end FurtherNotions.LoopSequences
