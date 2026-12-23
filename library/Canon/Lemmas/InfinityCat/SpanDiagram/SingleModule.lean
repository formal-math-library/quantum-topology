import Canon.Lemmas.InfinityCat.SpanDiagram.ForwardDiagrams

/-!
# The module of one entry and the regular module of constant tuples

For a map back `e : Y ⟶ X₀` whose forward edge goes to an invertible edge, the module over the
units of the correspondence with the one entry `X₀` has an edge to the regular module of the
algebra of constant tuples `Y`, over the map of algebras and invertible on underlying objects: so
it is the restriction of that regular module.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.singleVertex`, `InfinityCat.spanDiagramsOver.entryEdge`.
* `InfinityCat.spanDiagramsOver.exists_edge_toModules_everywhere`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Maps of marked pointed sets with equal ends agree when their underlying maps do. -/
theorem MarkedPointed.hom_heq {a b a' b' : MarkedPointed.{u}} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f.right g.right) : HEq f g := by
  subst ha hb
  exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))

/-- A chain marked at the base point is the one of its targets. -/
theorem MarkedPointed.comp_nullMarked {n : ℕ} (x : ComposableArrows MarkedPointed.{u} n)
    (hx : ∀ i, FinPtd.IsNull (x.obj i).hom) :
    (x ⋙ Under.forget _) ⋙ PointedTuple.nullMarked = x := by
  have h₀ : ∀ i, PointedTuple.nullMarked.obj (x.obj i).right = x.obj i := fun i => by
    refine Eq.trans ?_ (Comma.ext rfl rfl (heq_of_eq ?_) : Under.mk (x.obj i).hom = x.obj i)
    · exact congrArg Under.mk (funext fun l => (hx i l).symm)
    · rfl
  refine CategoryTheory.Functor.hext h₀ fun i j f => ?_
  exact MarkedPointed.hom_heq (h₀ i) (h₀ j) HEq.rfl

/-- Functors to a finite linear order agree when they do on objects. -/
theorem functor_fin_ext {J : Type*} [Category J] {n : ℕ} (G G' : J ⥤ Fin n)
    (h : ∀ x, G.obj x = G'.obj x) : G = G' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

namespace spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}}
  (hfwd : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))

/-- The correspondence with one entry. -/
def singleVertex (X₀ : C) : (spanDiagramsOver F toFinPtd) _⦋0⦌ :=
  ⟨(⟨SpanShape.lastFunctor 0 ⋙
      ComposableArrows.mk₀ (⟨FinPtd.of.{u + 1} 1, fun _ => X₀⟩ : PointedTuple C),
      hfwd 0 (ComposableArrows.mk₀ _)⟩,
    ComposableArrows.mk₀ (⟨FinPtd.of.{u + 1} 1, fun _ => X₀⟩ : PointedTuple C) ⋙ toFinPtd), rfl⟩

/-- It lies over `⟨1⟩`. -/
theorem singleVertex_proj (X₀ : C) :
    (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _
      (singleVertex hfwd X₀) = NFin.pt 1 :=
  ComposableArrows.ext₀ rfl

/-- The forward edge of a map back between single entries. -/
def entryEdge {X₀ Y : C} (e : Y ⟶ X₀) : (spanDiagramsOver F toFinPtd) _⦋1⦌ :=
  ⟨(⟨SpanShape.lastFunctor 1 ⋙ ComposableArrows.mk₁ ((PointedTuple.constant 1).map e.op),
      hfwd 1 (ComposableArrows.mk₁ _)⟩,
    ComposableArrows.mk₁ ((PointedTuple.constant 1).map e.op) ⋙ toFinPtd), rfl⟩

/-- The correspondences between a pushed entry and constant tuples. -/
def levelFamily {X₀ Y : C} (e : Y ⟶ X₀) :
    nerve MarkedPointed.{u + 1} ⊗ Δ[1] ⟶ spanDiagramsOver F toFinPtd :=
  KanExtension.timesJoin MarkedPointed.{u + 1} 1 ≫ ofTuples hfwd (levelTuples hone e)

/-- At the marked point it is the forward edge of `e`. -/
theorem levelFamily_base {X₀ Y : C} (e : Y ⟶ X₀) :
    (levelFamily hone hfwd e).app (op ⦋1⦌)
      ((SSet.const MarkedPointed.base : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
        (SSet.yonedaEquiv (𝟙 Δ[1])), SSet.yonedaEquiv (𝟙 Δ[1])) = entryEdge hfwd e := by
  let b : MarkedPointed.{u + 1} := Under.mk (𝟙 (FinPtd.of.{u + 1} 1))
  let a : ComposableArrows (MarkedPointed.{u + 1} × Fin (1 + 1)) 1 :=
    (KanExtension.timesJoin MarkedPointed.{u + 1} 1).app (op ⦋1⦌)
      ((SSet.const MarkedPointed.base : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
        (SSet.yonedaEquiv (𝟙 Δ[1])), SSet.yonedaEquiv (𝟙 Δ[1]))
  have key : a ⋙ levelTuples hone e =
      ComposableArrows.mk₁ ((PointedTuple.constant 1).map e.op) := by
    have h₀ : levelEntry one X₀ Y (b, (0 : Fin (1 + 1))) = fun _ => X₀ := funext fun j =>
      (levelEntry_zero (a := (b, 0)) rfl j).trans
        (insertEntry_eq one (X := ⟨FinPtd.of.{u + 1} 1, fun _ => X₀⟩) (i := j)
          (MarkedPointed.isSemiInert_hom b) rfl)
    have h₁ : levelEntry one X₀ Y (b, (1 : Fin (1 + 1))) = fun _ => Y :=
      funext fun j => levelEntry_one (a := (b, 1)) (show (1 : Fin (1 + 1)) ≠ 0 by decide) j
    refine ComposableArrows.ext₁ (congrArg (PointedTuple.mk _) h₀)
      (congrArg (PointedTuple.mk _) h₁) ?_
    refine eqToHom_comp_eqToHom h₀ h₁ ((PointedTuple.constant 1).map e.op) _ rfl
      fun i j h _ => ?_
    change levelMap hone e (a.map (homOfLE (Fin.zero_le (1 : Fin 2)))) i j h = _ ≫ e ≫ _
    refine ((dif_neg (show ¬ (1 : Fin (1 + 1)) = 0 by decide)).trans (congrArg (eqToHom _ ≫ ·)
      ((dif_pos (show (0 : Fin (1 + 1)) = 0 from rfl)).trans
        (congrArg (· ≫ eqToHom _) (toEntry_eq hone e (m := b) (i := i) rfl))))).trans ?_
    simp only [Category.assoc]
    erw [eqToHom_trans]
    rfl
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (SpanShape.lastFunctor 1 ⋙ ·) key))
    (congrArg (· ⋙ toFinPtd) key))

variable {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hpure : ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
    NFin.IsInertEdge ((proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge q (Φ.app _ e))
  (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))

include hpure in
/-- **The module of one entry has an edge to the regular module of constant tuples** over the map
of algebras, invertible on underlying objects when the forward edge of `e` goes to an invertible
edge. -/
theorem exists_edge_toModules_everywhere {X₀ Y : C} (e : Y ⟶ X₀)
    (hinv : IsInvertibleEdge (Edge.mk' (Φ.app _ (entryEdge hfwd e)))) :
    ∃ d : Edge (X := commutativeModules q)
        ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ (singleVertex hfwd X₀)).1
        (regularModule q
          (algebraOfOperadMap (isOperadMap_everywhere hfwd Φ hpure hΦ Y))).1.1,
      (commutativeModules.toAlgebras q).app _ d.edge =
          (everywhereEdge hone hfwd Φ hpure hΦ hunits hsec Y).edge ∧
        (commutativeModules.toFinPointed q).app _ d.edge = NFin.{u + 1}.σ 0 (NFin.pt 1) ∧
        IsInvertibleEdge (d.map (commutativeModules.forget q)) := by
  obtain ⟨φ, hφa, hφp, hfam⟩ := MarkedPointed.exists_ofFamily
    (everywhereMap hone hfwd Φ hpure hΦ Y) (levelFamily hone hfwd e ≫ Φ)
    ((Category.assoc _ _ _).trans (congrArg (levelFamily hone hfwd e ≫ ·) hΦ))
    (fun d x t hx => by
      refine Eq.trans (congrArg (Φ.app d) ?_)
        (algebraEval_everywhereMap hone hfwd Φ hpure hΦ Y t _).symm
      let x' : ComposableArrows MarkedPointed.{u + 1} d.unop.len := x
      let T' := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
      refine ofTuples_congr hfwd (G := levelTuples hone e) (G' := algebraTuples hone Y) ?_
      refine (congrArg (fun c => Functor.prod' c T' ⋙ levelTuples hone e)
        (MarkedPointed.comp_nullMarked x' hx).symm).trans ?_
      exact congrArg (fun G => Functor.prod' (x' ⋙ Under.forget _) T' ⋙ G)
        (levelTuples_nullMarked hone e))
    (fun t a ha => isCoCartesianEdge_levelTuples hone hfwd Φ hpure e
      ((KanExtension.timesJoin MarkedPointed.{u + 1} 1).app _
        (a, (SSet.const t : nerve MarkedPointed.{u + 1} ⟶ (Δ[1] : SSet.{u + 1})).app _ a)) rfl ha)
  -- the values at the two levels
  have hval : ∀ (i : Fin 2) Δ
      (p : (matchedPairs (CommutativeModuleSimplex.chain (φ.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i))) semiInertArrows.source : SSet.{u + 1}).obj Δ),
      ∃ b : ComposableArrows MarkedPointed.{u + 1} Δ.unop.len,
        (∀ l, (b.obj l).right = ((show ComposableArrows FinPtd.SemiInertArrow.{u + 1} _ from
          p.1.2).obj l).obj.right) ∧
        (∃ hp, b = MarkedPointed.ofMatched.app Δ
          (⟨p.1, hp⟩ : (matchedPairs (SSet.const (NFin.pt.{u + 1} 1) :
            stdSimplex.{u + 1}.obj ⦋0⦌ ⟶ NFin.{u + 1}) semiInertArrows.source :
              SSet.{u + 1}).obj Δ)) ∧
        (CommutativeModuleSimplex.map (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).app Δ p =
          Φ.app Δ ((ofTuples hfwd (levelTuples hone e)).app Δ
            (Functor.prod' b ((Functor.const _).obj i))) := by
    intro i Δ p
    have hp := MarkedPointed.mem_matchedPairs_congr
      (MarkedPointed.chain_eq hφp (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) p.2
    refine ⟨_, fun _ => rfl, ⟨hp, rfl⟩, ?_⟩
    refine (hfam (op ⦋0⦌) _ Δ p ⟨p.1, hp⟩ rfl).trans (congrArg (Φ.app Δ) ?_)
    refine congrArg ((ofTuples hfwd (levelTuples hone e)).app Δ) ?_
    exact congrArg (Functor.prod' _) (functor_fin_ext _ _ fun l => rfl)
  have hδ : ∀ (i : Fin 2), (commutativeModules q).δ i (SSet.yonedaEquiv φ) =
      φ.app _ (stdSimplex.obj₀Equiv.symm i.rev) := fun i =>
    (SSet.δ_naturality_apply φ i _).symm.trans
      (congrArg _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl))
  have hsrc : φ.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ (singleVertex hfwd X₀)).1 := by
    refine CommutativeModuleSimplex.ext ((MarkedPointed.chain_eq hφp _ _).trans
      (SSet.yonedaEquiv.injective ?_)) (SSet.yonedaEquiv.injective ?_) fun Δ p p' hpp => ?_
    · refine (yonedaEquiv_const _).trans ?_
      exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).trans
        (singleVertex_proj hfwd X₀) |>.symm
    · refine ((congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ _ =>
          ψ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) hφa).trans
        (everywhereMap_zero hone hfwd Φ hpure hΦ hunits hsec Y)).trans (yonedaEquiv_const _).symm
    obtain ⟨b, -, ⟨hp, hb⟩, hv⟩ := hval 0 Δ p
    refine hv.trans (congrArg (Φ.app Δ) ?_)
    let z : (Pairs F).obj Δ := (matchedPairs.map
      (SSet.yonedaEquiv.symm (singleVertex hfwd X₀)) _ semiInertArrows.source).app Δ p'
    have hz : (arrows z : ComposableArrows _ _) = p.1.2 := (congrArg Prod.snd hpp).symm
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · change SpanShape.lastFunctor _ ⋙ Functor.prod' b ((Functor.const _).obj 0) ⋙
        levelTuples hone e = pushDiagram hone z
      obtain ⟨⟨v, s⟩, hs⟩ := p'
      obtain ⟨p₁, hp₁⟩ := p
      obtain rfl : p₁ = (v, s) := hpp
      subst hb
      exact levelTuples_zero hone e (SpanShape.lastFunctor Δ.unop.len ⋙
        MarkedPointed.ofMatched.app Δ ⟨(v, s), hp⟩) z.1.1.1.1.1
        (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
          ((Category.id_comp _).trans (Category.id_comp (𝟙 _))).symm) _ _ _ fun _ => HEq.rfl
    · subst hb
      exact congrArg (semiInertArrows.target.app Δ) (congrArg Prod.snd hpp)
  have htgt : φ.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = (regularModule q
      (algebraOfOperadMap (isOperadMap_everywhere hfwd Φ hpure hΦ Y))).1.1 := by
    refine CommutativeModuleSimplex.ext (MarkedPointed.chain_eq hφp _ _)
      (SSet.yonedaEquiv.injective (((congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ _ =>
          ψ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) hφa).trans
        (everywhereMap_one hone hfwd Φ hpure hΦ Y)).trans (yonedaEquiv_const _).symm))
      fun Δ p p' hpp => ?_
    obtain ⟨b, -, ⟨hp, hb⟩, hv⟩ := hval 1 Δ p
    refine hv.trans (Eq.trans ?_ (congrArg (fun ψ : NFin.{u + 1} ⟶ T =>
      ψ.app Δ (semiInertArrows.target.app Δ p'.1.2))
        (algebraSection_algebraOfOperadMap (isOperadMap_everywhere hfwd Φ hpure hΦ Y))).symm)
    rw [← hpp]
    subst hb
    refine congrArg (Φ.app Δ) (ofTuples_congr hfwd (G := levelTuples hone e)
      (G' := everywhere Y) ?_)
    exact levelTuples_one hone e _
  refine ⟨Edge.mk (SSet.yonedaEquiv φ) ((hδ 1).trans hsrc) ((hδ 0).trans htgt), ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp φ _).symm.trans (congrArg SSet.yonedaEquiv hφa)
  · exact (SSet.yonedaEquiv_comp φ _).symm.trans (congrArg SSet.yonedaEquiv hφp)
  · refine isInvertibleEdge_of_edge_eq ?_ hinv
    refine Eq.trans ?_ ((SSet.yonedaEquiv_comp φ (commutativeModules.forget q)).symm.trans
      (congrArg SSet.yonedaEquiv (hfam.forget hφp))).symm
    exact congrArg (Φ.app _) (levelFamily_base hone hfwd e).symm

end spanDiagramsOver

end InfinityCat
