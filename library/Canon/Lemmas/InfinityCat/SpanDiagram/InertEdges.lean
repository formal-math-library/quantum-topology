import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion

/-!
# Inert edges of correspondences of tuples

An edge of correspondences is a pure projection if it lies over an inert map, its backward leg is
invertible and all its maps of entries are invertible.  Pushes of degenerate edges along squares
with inert targets and the edges of units over inert maps are pure projections, so a map that
sends pure projections to coCartesian edges satisfies the hypotheses of
`InfinityCat.spanDiagramsOver.toModules`.

## Main results

* `InfinityCat.PointedTuple.isIso_of_isIso_index`: invertible maps of tuples.
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_push_degenerate`,
  `InfinityCat.spanDiagramsOver.isOperadMap_units`: the two hypotheses.
-/

universe v w u

open CategoryTheory Limits SSet Simplicial Opposite

namespace InfinityCat

/-- An identity of pointed sets is inert. -/
theorem FinPtd.isInert_id (m : FinPtd.{w}) : FinPtd.IsInert (𝟙 m) :=
  fun j => ⟨j, rfl, fun _ h => Option.some.inj h⟩

/-- All maps in a chain of one inert map are inert. -/
theorem FinPtd.isInert_map_of_hom {a : ComposableArrows FinPtd.{w} 1}
    (ha : FinPtd.IsInert a.hom) : ∀ {i j : Fin 2} (f : i ⟶ j), FinPtd.IsInert (a.map f) := by
  intro i j f
  fin_cases i <;> fin_cases j
  · rw [show f = 𝟙 _ from Subsingleton.elim _ _, a.map_id]
    exact FinPtd.isInert_id _
  · exact ha
  · exact absurd (leOfHom f) (by decide)
  · rw [show f = 𝟙 _ from Subsingleton.elim _ _, a.map_id]
    exact FinPtd.isInert_id _

namespace PointedTuple

variable {C : Type w} [Category.{v} C]

/-- A map of tuples is invertible when it is so on positions and on entries. -/
theorem isIso_of_isIso_index {X Y : PointedTuple C} (f : X ⟶ Y)
    (hi : IsIso (toFinPtd.map f)) (hm : ∀ i j (h : f.index i = some j), IsIso (f.map i j h)) :
    IsIso f := by
  obtain ⟨g, hg, hg'⟩ := hi
  have hfg : ∀ i, (f.index i).bind g = some i := congrFun hg
  have hgf : ∀ j, (g j).bind f.index = some j := congrFun hg'
  have hback : ∀ {j i}, g j = some i → f.index i = some j := fun {j i} h =>
    (congrArg (fun o => Option.bind o f.index) h).symm.trans (hgf j)
  have := fun j i (h : g j = some i) => hm i j (hback h)
  refine ⟨⟨g, fun j i h => @inv _ _ _ _ (f.map i j (hback h)) (this j i h)⟩,
    Hom.ext' (funext hfg) fun i i' h h' => ?_, Hom.ext' (funext hgf) fun j j' h h' => ?_⟩
  · obtain ⟨j, hf, hj⟩ := Option.bind_eq_some_iff.1 (show (f.index i).bind g = some i' from h)
    obtain rfl : i = i' := Option.some.inj ((hfg i).symm.trans h)
    have := hm i j hf
    refine (Hom.comp_map f ⟨g, _⟩ hf hj h).trans ?_
    exact IsIso.inv_hom_id (f.map i j hf)
  · obtain ⟨i, hi, hf⟩ := Option.bind_eq_some_iff.1 (show (g j).bind f.index = some j' from h)
    obtain rfl : j = j' := Option.some.inj ((hgf j).symm.trans h)
    have := hm i j hf
    refine (Hom.comp_map ⟨g, _⟩ f hi hf h).trans ?_
    exact IsIso.hom_inv_id (f.map i j hf)

/-- The maps of entries of an equality of tuples are invertible. -/
theorem isIso_map_eqToHom {X Y : PointedTuple C} (e : X = Y) :
    ∀ i j (h : (eqToHom e).index i = some j), IsIso ((eqToHom e).map i j h) := by
  subst e
  intro i j h
  exact (inferInstance : IsIso (eqToHom (congrArg X.obj (Option.some.inj h).symm)))

/-- An equality of tuples reaches every position. -/
theorem exists_index_eqToHom {X Y : PointedTuple C} (e : X = Y) (j : Fin Y.index.card) :
    ∃ i, (eqToHom e).index i = some j := by
  subst e
  exact ⟨j, rfl⟩

variable {one : C} (hone : IsTerminal one) {X Y : PointedTuple C} (f : X ⟶ Y)
  {d d' : FinPtd.{w}} {s : X.index ⟶ d} {s' : Y.index ⟶ d'} (hs : FinPtd.IsSemiInert s)
  (hs' : FinPtd.IsSemiInert s') (g : d ⟶ d') (hw : s ≫ g = f.index ≫ s')

/-- A map that is invertible on entries and reaches every position stays so when pushed over an
inert map. -/
theorem isIso_insertMap_map (hm : ∀ i i' (h : f.index i = some i'), IsIso (f.map i i' h))
    (hf : ∀ i', ∃ i, f.index i = some i') (hg : FinPtd.IsInert g) (j : Fin d.card)
    (j' : Fin d'.card) (hj : (insertMap hone f hs hs' g hw).index j = some j') :
    IsIso ((insertMap hone f hs hs' g hw).map j j' hj) := by
  change IsIso (insertMapEntry hone f hs hs' g hw j j' hj)
  by_cases h : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := h
    obtain ⟨i', hii, hi'⟩ := exists_preimage f g hw hi hj
    rw [insertMapEntry_eq hone f hs hs' g hw hi hii hi' hj]
    have := hm i i' hii
    infer_instance
  · have hy : insertEntry one Y s' j' = one := insertEntry_eq_one one fun i' hi' => by
      obtain ⟨i, hi⟩ := hf i'
      have e : (s i).bind g = some j' := by
        have e' : (s i).bind g = (f.index i).bind s' := congrFun hw i
        rwa [hi, Option.bind_some, hi'] at e'
      obtain ⟨j₂, hj₂, hgj₂⟩ := Option.bind_eq_some_iff.1 e
      exact h ⟨i, (hg j').unique hgj₂ hj ▸ hj₂⟩
    have hx : insertEntry one X s j = one := insertEntry_eq_one one fun i hi => h ⟨i, hi⟩
    rw [show insertMapEntry hone f hs hs' g hw j j' hj = eqToHom (hy.trans hx.symm) from
      hom_insertEntry_ext hone hx _ _]
    infer_instance

end PointedTuple

/-- An inclusion of intervals with the same last end is invertible on last ends. -/
theorem SpanShape.isIso_lastFunctor_map {n : ℕ} {x y : SpanShape.{u} n} (h : x ≤ y)
    (hl : x.last = y.last) : IsIso ((SpanShape.lastFunctor.{u} n).map (homOfLE h)) :=
  ⟨homOfLE hl.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

namespace spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}} {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}}
  (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hpure : ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
    NFin.IsInertEdge ((proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge q (Φ.app _ e))

include hpure

/-- **A map that sends pure projections to coCartesian edges does so to pushes of degenerate
edges along squares with inert targets.** -/
theorem isCoCartesianEdge_push_degenerate
    (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
    (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌)
    (hp : p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x)
    (hi : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)) := by
  obtain ⟨⟨v, s⟩, hv⟩ := p
  obtain rfl : v = (spanDiagramsOver F toFinPtd).σ 0 x := hp
  let z : (Pairs F) _⦋1⦌ := ⟨((spanDiagramsOver F toFinPtd).σ 0 x, s), hv⟩
  let D : SpanShape.{u} 1 ⥤ PointedTuple C := z.1.1.1.1.1
  have hsub : ∀ a b : SpanShape.{u} 0, a = b := fun a b =>
    SpanShape.ext (Fin.fin_one_eq_zero _ |>.trans (Fin.fin_one_eq_zero _).symm)
      (Fin.fin_one_eq_zero _ |>.trans (Fin.fin_one_eq_zero _).symm)
  have hD : ∀ {a b : SpanShape.{u} 1} (φ : a ⟶ b),
      ∃ e : D.obj a = D.obj b, D.map φ = eqToHom e := fun {a b} φ => by
    let G : SpanShape.{u} 1 ⥤ SpanShape.{u} 0 := SpanShape.map (SimplexCategory.σ (0 : Fin 1))
    refine ⟨congrArg x.1.1.1.obj (hsub (G.obj a) (G.obj b)), ?_⟩
    change x.1.1.1.map (G.map φ) = _
    rw [show G.map φ = eqToHom (hsub (G.obj a) (G.obj b)) from Subsingleton.elim _ _, eqToHom_map]
    rfl
  let g : ComposableArrows FinPtd.{u + 1} 1 := semiInertArrows.target.app _ s
  have hg : ∀ {a b : SpanShape.{u} 1} (φ : a ⟶ b),
      FinPtd.IsInert (g.map ((SpanShape.lastFunctor 1).map φ)) := fun φ =>
    FinPtd.isInert_map_of_hom hi _
  have hent : ∀ {a b : SpanShape.{u} 1} (φ : a ⟶ b) i j
      (h : ((pushDiagram hone z).map φ).index i = some j),
      IsIso (((pushDiagram hone z).map φ).map i j h) := fun {a b} φ i j h => by
    obtain ⟨e, he⟩ := hD φ
    refine isIso_insertMap_map hone (D.map φ) _ _ _ _ ?_ ?_ (hg φ) i j h
    · rw [he]
      exact isIso_map_eqToHom e
    · rw [he]
      exact exists_index_eqToHom e
  refine hpure _ hi (fun {a b} h hl => ?_) fun h => hent (homOfLE h)
  refine isIso_of_isIso_index _ ?_ (hent (homOfLE h))
  have := SpanShape.isIso_lastFunctor_map h hl
  exact Functor.map_isIso g ((SpanShape.lastFunctor 1).map (homOfLE h))

variable (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))

include hΦ in
/-- **The units are a map of infinity-operads** once pure projections go to coCartesian edges. -/
theorem isOperadMap_units : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ) := by
  have hq : (units hone hunits ≫ Φ) ≫ q = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (units hone hunits ≫ ·) hΦ).trans
      (units_proj hone hunits))
  refine ⟨hq, fun e he => ⟨?_, hpure _ he.1 (fun {a b} h hl => ?_) fun _ _ _ _ => ?_⟩⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) e).symm ▸ he.1
  · have := SpanShape.isIso_lastFunctor_map h hl
    have := Functor.map_isIso (e : ComposableArrows FinPtd.{u + 1} 1)
      ((SpanShape.lastFunctor 1).map (homOfLE h))
    exact Functor.map_isIso (PointedTuple.units hone) _
  · exact (inferInstance : IsIso (𝟙 one))

end spanDiagramsOver

end InfinityCat
