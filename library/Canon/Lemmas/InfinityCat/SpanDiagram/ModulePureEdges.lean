import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.SpanDiagram.EdgeFactorisation
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges

/-!
# Modules send pure projections to coCartesian edges

The values of the module of a pure projection at semi-inert maps with constant target are pushes
that are pure projections again, so if a map out of correspondences of tuples sends pure
projections to coCartesian edges then so does the map to modules over the units.

See more: Lurie, *Higher algebra*, Section 3.3.3.

## Main results

* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_toModules_of_pure`
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_toModules_forward_of_pure`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}} {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}}
  (hq : InnerFibration q) (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hpure : ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
    NFin.IsInertEdge ((proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge q (Φ.app _ e))
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))

include hq hpure

/-- **The map to modules over the units sends pure projections to coCartesian edges** if the map
out of correspondences does. -/
theorem isCoCartesianEdge_toModules_of_pure (e : (spanDiagramsOver F toFinPtd) _⦋1⦌)
    (hi : NFin.IsInertEdge ((proj F toFinPtd :
      spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e))
    (hent : ∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) :
    IsCoCartesianEdge (commutativeModulesOver.proj q (algebraOfOperadMap hsec))
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ e) := by
  let A := algebraOfOperadMap hsec
  have hproj := congrArg (fun φ : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1} => φ.app _ e)
    (toModules_proj hone hunits hadm Φ hΦ hinert hsec)
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A) ?_
  refine commutativeModules.isCoCartesianEdge_proj_of_inert _
    ((congrArg NFin.IsInertEdge hproj).mpr hi) fun s h ⟨T', hT⟩ => ?_
  let z : (Pairs F) _⦋1⦌ := ⟨(e, s), hproj.symm.trans h⟩
  have hval : commutativeModules.value
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ e).1 s h =
        Φ.app _ ((push hone hadm).app _ z) :=
    congrArg (fun w => Φ.app _ ((push hone hadm).app _ w))
      (Subtype.ext (Prod.ext (SSet.yonedaEquiv.apply_symm_apply e) rfl))
  refine (congrArg (IsCoCartesianEdge q) hval).mpr ?_
  let g : ComposableArrows FinPtd.{u + 1} 1 := semiInertArrows.target.app _ s
  have hg₁ : FinPtd.IsInert g.hom := by
    dsimp only [g]
    rw [hT]
    change FinPtd.IsInert ((T' : ComposableArrows FinPtd.{u + 1} 0).map (𝟙 0))
    exact (congrArg FinPtd.IsInert
      ((T' : ComposableArrows FinPtd.{u + 1} 0).map_id (0 : Fin 1))).mpr (FinPtd.isInert_id _)
  let D : SpanShape.{u} 1 ⥤ PointedTuple C := e.1.1.1
  have hD : ∀ {a b : SpanShape.{u} 1} (φ : a ⟶ b) j, ∃ i, (D.map φ).index i = some j :=
    fun {a b} φ j => by
      have key : ∀ {p q' : FinPtd.{u + 1}} {a' b' : FinPtd.{u + 1}} (ha : p = a') (hb : b' = q')
          (f : a' ⟶ b'), FinPtd.IsInert f →
          ∀ j, ∃ i, (eqToHom ha ≫ f ≫ eqToHom hb : p ⟶ q') i = some j := by
        rintro p q' _ _ rfl rfl f hf j
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (hf j).exists
      obtain ⟨i, hij⟩ := key (Functor.congr_obj e.2 a) (Functor.congr_obj e.2 b).symm _
        (FinPtd.isInert_map_of_hom (a := e.1.2) hi ((SpanShape.lastFunctor 1).map φ)) j
      exact ⟨i, (congrFun (Functor.congr_hom e.2 φ) i).trans hij⟩
  have hpush : ∀ {a b : SpanShape.{u} 1} (φ : a ⟶ b) i j
      (h' : ((pushDiagram hone z).map φ).index i = some j),
      IsIso (((pushDiagram hone z).map φ).map i j h') := fun {a b} φ i j h' =>
    isIso_insertMap_map hone (D.map φ) _ _ _ _ (fun i i' => hent φ.le i i') (hD φ)
      (FinPtd.isInert_map_of_hom hg₁ _) i j h'
  refine hpure _ hg₁ (fun {a b} hab hl => ?_) fun hab => hpush (homOfLE hab)
  refine isIso_of_isIso_index _ ?_ (hpush (homOfLE hab))
  have := SpanShape.isIso_lastFunctor_map hab hl
  exact Functor.map_isIso g ((SpanShape.lastFunctor 1).map (homOfLE hab))

/-- The forward edge of a pure projection goes to a coCartesian edge of modules. -/
theorem isCoCartesianEdge_toModules_forward_of_pure
    (hfor : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
      SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))
    {X Y : PointedTuple C} (f : X ⟶ Y) (hf : FinPtd.IsInert (toFinPtd.map f))
    (hm : ∀ i j (h : f.index i = some j), IsIso (f.map i j h)) :
    IsCoCartesianEdge (commutativeModulesOver.proj q (algebraOfOperadMap hsec))
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _
        (forward hfor (n := ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  refine isCoCartesianEdge_toModules_of_pure hone hq Φ hpure hΦ hunits hadm hinert hsec _ hf ?_
  have key : ∀ {a b : Fin 2} (φ : a ⟶ b) i j
      (h : ((ComposableArrows.mk₁ f).map φ).index i = some j),
      IsIso (((ComposableArrows.mk₁ f).map φ).map i j h) := by
    intro a b φ
    fin_cases a <;> fin_cases b
    · exact isIso_map_eqToHom rfl
    · exact hm
    · exact absurd (leOfHom φ) (by decide)
    · exact isIso_map_eqToHom rfl
  exact fun {x y} h => key ((SpanShape.lastFunctor 1).map (homOfLE h))

end InfinityCat.spanDiagramsOver

end
