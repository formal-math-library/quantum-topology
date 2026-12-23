import Canon.Lemmas.InfinityCat.SpanDiagram.ForwardAdmissible
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion
import Canon.Lemmas.InfinityCat.SpanDiagram.PushedExchange

/-!
# Pushes of admissible correspondences are admissible

For an entrywise functor of tuples with right adjoints for all maps of entries and the projection
formula, the push of an admissible diagram of tuples along semi-inert maps is admissible, and so
are the diagrams of units: correspondences of tuples are modules over the units.

## Main results

* `InfinityCat.PointedTuple.IsEntrywise.isAdmissible_insertDiagram`.
* `InfinityCat.spanDiagramsOver.isAdmissible_pushDiagram`,
  `InfinityCat.spanDiagramsOver.isAdmissible_units`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}}

namespace PointedTuple

/-- A push over an identity of pointed sets fixes positions. -/
theorem fixesPositions_insertMap_of_eqToHom {X X' : PointedTuple C} {d d' : FinPtd.{u + 1}}
    {s : X.index ⟶ d} {s' : X'.index ⟶ d'} (hs : FinPtd.IsSemiInert s)
    (hs' : FinPtd.IsSemiInert s') (b : X ⟶ X') {γ : d ⟶ d'} {e : d = d'} (hγ : γ = eqToHom e)
    (hw : s ≫ γ = b.index ≫ s') : FixesPositions (insertMap hone b hs hs' γ hw) :=
  ⟨e, hγ⟩

namespace IsEntrywise

variable (hF : IsEntrywise F) (hadj : ∀ {A' A : C} (k : A' ⟶ A), hF.EntryHasRightAdjoint k)
  (hfold : ∀ {A' A : C} (k : A' ⟶ A), KeepsFoldLeft F k)

include hF hadj hfold

/-- Pushes of squares keep universal arrows, over identities of pointed sets. -/
theorem keepsHomUniversal_insertMap_of_eqToHom {X X' Y Y' : PointedTuple C}
    {d d' dY dY' : FinPtd.{u + 1}} {s : X.index ⟶ d} {s' : X'.index ⟶ d'} {t : Y.index ⟶ dY}
    {t' : Y'.index ⟶ dY'} (hs : FinPtd.IsSemiInert s) (hs' : FinPtd.IsSemiInert s')
    (ht : FinPtd.IsSemiInert t) (ht' : FinPtd.IsSemiInert t') {b : X ⟶ X'} {bY : Y ⟶ Y'}
    (hb : FixesPositions b) (hbY : FixesPositions bY) {γ : d ⟶ d'} {γY : dY ⟶ dY'}
    {e : d = d'} (hγ : γ = eqToHom e) {eY : dY = dY'} (hγY : γY = eqToHom eY)
    (hw : s ≫ γ = b.index ≫ s') (hwY : t ≫ γY = bY.index ≫ t') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : d ⟶ dY} {g' : d' ⟶ dY'} (hg : g ≫ γY = γ ≫ g') (hwf : s ≫ g = f.index ≫ t)
    (hwf' : s' ≫ g' = f'.index ≫ t') (wf : f ≫ bY = b ≫ f')
    (hk : KeepsHomUniversal (F.map b) (F.map bY) (F.map f) (F.map f')) :
    KeepsHomUniversal (F.map (insertMap hone b hs hs' γ hw))
      (F.map (insertMap hone bY ht ht' γY hwY)) (F.map (insertMap hone f hs ht g hwf))
      (F.map (insertMap hone f' hs' ht' g' hwf')) := by
  subst e eY
  rw [eqToHom_refl] at hγ hγY
  subst hγ hγY
  rw [Category.comp_id, Category.id_comp] at hg
  subst hg
  exact hF.keepsHomUniversal_insertMap hone hs hs' hb hw ht ht' hbY hwY hwf hwf' wf hadj hfold hk

/-- **Pushes of admissible diagrams are admissible.** -/
theorem isAdmissible_insertDiagram {n : ℕ} {D : SpanShape.{u} n ⥤ PointedTuple C}
    {a₀ : Fin (n + 1) ⥤ FinPtd.{u + 1}} (hD : D ⋙ toFinPtd = SpanShape.lastFunctor n ⋙ a₀)
    (hA : SpanShape.IsAdmissible F D) (a : Fin (n + 1) ⥤ FinPtd.{u + 1})
    (σ : ∀ x, (D.obj x).index ⟶ (SpanShape.lastFunctor n ⋙ a).obj x)
    (hσ : ∀ x, FinPtd.IsSemiInert (σ x))
    (hnat : ∀ {x y : SpanShape.{u} n} (φ : x ⟶ y),
      σ x ≫ (SpanShape.lastFunctor n ⋙ a).map φ = (D.map φ).index ≫ σ y) :
    SpanShape.IsAdmissible F (insertDiagram hone D (SpanShape.lastFunctor n ⋙ a) σ hσ hnat) := by
  have := fun T => hF.quasicategory T
  have hlast : ∀ (c : Fin (n + 1) ⥤ FinPtd.{u + 1}) {x x' : SpanShape.{u} n} (φ : x ⟶ x')
      (e : x.last = x'.last),
      (SpanShape.lastFunctor n ⋙ c).map φ = eqToHom (congrArg c.obj e) := fun c {x x'} φ e => by
    exact (congrArg c.map (Subsingleton.elim ((SpanShape.lastFunctor n).map φ) (eqToHom e))).trans
      (eqToHom_map c e)
  have hfix : ∀ {x x' : SpanShape.{u} n} (φ : x ⟶ x'), x.last = x'.last →
      FixesPositions (D.map φ) := fun {x x'} φ e => by
    refine ⟨(Functor.congr_obj hD x).trans
      ((congrArg a₀.obj e).trans (Functor.congr_obj hD x').symm), ?_⟩
    refine (Functor.congr_hom hD φ).trans ?_
    rw [hlast a₀ φ e]
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hterm : ∀ {x x' : SpanShape.{u} n} (h : x ≤ x'), x.last = x'.last → HasTerminalArrows
      (F.map ((insertDiagram hone D (SpanShape.lastFunctor n ⋙ a) σ hσ hnat).map (homOfLE h))) :=
    fun h e => hF.hasTerminalArrows_map
      (fixesPositions_insertMap_of_eqToHom hone _ _ _ (hlast a (homOfLE h) e) _)
      fun _ _ _ => hadj _
  refine ⟨hterm, fun {x x' y y'} hx hy h h' e₁ e₂ e₃ e₄ c α hc hα => ?_⟩
  have wf : D.map (homOfLE h) ≫ D.map (homOfLE hy) = D.map (homOfLE hx) ≫ D.map (homOfLE h') :=
    (D.map_comp _ _).symm.trans ((congrArg D.map (Subsingleton.elim _ _)).trans (D.map_comp _ _))
  have hk : KeepsHomUniversal (F.map (D.map (homOfLE hx))) (F.map (D.map (homOfLE hy)))
      (F.map (D.map (homOfLE h))) (F.map (D.map (homOfLE h'))) :=
    KeepsHomUniversal.of_exchange (hA.terminal hx e₁) (hA.terminal hy e₂)
      (hA.exchange hx hy h h' e₁ e₂ e₃ e₄)
  let E := insertDiagram hone D (SpanShape.lastFunctor n ⋙ a) σ hσ hnat
  refine KeepsHomUniversal.isTerminalArrow ?_ (hterm hx e₁) (hterm hy e₂) ?_ hc hα
  · exact hF.keepsHomUniversal_insertMap_of_eqToHom hone hadj hfold (hσ x) (hσ x') (hσ y) (hσ y')
      (hfix _ e₁) (hfix _ e₂) (hlast a _ e₁) (hlast a _ e₂) (hnat _) (hnat _)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg (SpanShape.lastFunctor n ⋙ a).map
        (Subsingleton.elim _ _)).trans (Functor.map_comp _ _ _)))
      (hnat _) (hnat _) wf hk
  · rw [← F.map_comp, ← F.map_comp, ← E.map_comp, ← E.map_comp]
    exact congrArg F.map (congrArg E.map (Subsingleton.elim _ _))

end IsEntrywise

end PointedTuple

namespace spanDiagramsOver

open PointedTuple

variable (hF : IsEntrywise F) (hadj : ∀ {A' A : C} (k : A' ⟶ A), hF.EntryHasRightAdjoint k)
  (hfold : ∀ {A' A : C} (k : A' ⟶ A), KeepsFoldLeft F k)

include hF hadj hfold in
/-- **Pushes of correspondences are admissible.** -/
theorem isAdmissible_pushDiagram (n : SimplexCategoryᵒᵖ) (z : (Pairs F).obj n) :
    SpanShape.IsAdmissible F (pushDiagram hone z) :=
  hF.isAdmissible_insertDiagram hone hadj hfold (index_eq z) z.1.1.1.1.2 _ _ _ _

include hF in
/-- **The correspondences of units are admissible.** -/
theorem isAdmissible_units (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n) :
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone) :=
  have := fun T => hF.quasicategory T
  SpanShape.isAdmissible_lastFunctor_comp (a ⋙ PointedTuple.units hone)

end spanDiagramsOver

end InfinityCat
