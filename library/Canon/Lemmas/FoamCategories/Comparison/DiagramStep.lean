/-
The steps of a diagram on the values of the functor of the factorizations.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramLayerWords
import Canon.Lemmas.FoamCategories.Comparison.DiagramUnit
import Canon.Lemmas.FoamCategories.Comparison.PathStepValue
import Canon.Lemmas.FoamCategories.Comparison.StageBoundaries

/-!
# The steps of a diagram on values

In the forms of the summands of the mirror diagram the map that changes one layer is the foam of
the step of that layer between the words of the stage.  So on the values it is a unit of the layer
and the two states times the step of the family, with the sign of the degrees before the layer.

* `FoamCat.layerFoam_mem`: the foam of a layer lies between the words of its stage layer.
* `FoamCat.IsFoamation.stageValue_pathStep`: **one step on values**.
* `FoamCat.IsFoamation.exists_pathSteps`: **the units of the steps**.
-/

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody
  FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {n M s : ℕ}

omit [CharZero k] in
/-- **The foam of a layer lies between the words of its stage layer.** -/
theorem layerFoam_mem (hn : 0 < n) (hnM : n ≤ M) (l : LinkLayer n) (hfw : IsForwardLayer l)
    (hd : (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s)
    (he : Even (l.dom Strand.reverse PEmpty.elim).length) (r : k) (t t' : LayerState l)
    (htt : layerDegree l t = layerDegree l t' + 1) (L : TokenLayer n) (T T' : TokenLayer.State L)
    (heq : (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
      ⟨_, (layerStateEquiv s l).toFun t ⟨0, length_layerTokens_pos s l⟩,
        (layerStateEquiv s l).toFun t' ⟨0, length_layerTokens_pos s l⟩⟩)
    (hT : TokenLayer.Fitting L T) (hT' : TokenLayer.Fitting L T') :
    layerFoam k s M l r t t' ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
      (some ((TokenLayer.dom L).map tokenLabel)) (TokenLayer.word L T) (TokenLayer.word L T') := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · simp [layerDegree] at htt
  · simp [layerDegree] at htt
  have hp : p.length < 2 * s - 1 := by
    simp [Layer.dom, Piece.dom] at hd
    omega
  have e₁ : (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
      ⟨(p.map some, Piece.cross x y over,
        q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none), t, t'⟩ :=
    heq.trans rfl
  cases e₁
  obtain ⟨hlam, key⟩ := crossingLayer_words (p := p) (q := q) (x := x) (y := y) (M := M)
    (over := over) hn hnM hp hd he hfw.1 hfw.2
  obtain ⟨hw, eX⟩ := key t hT.2.2
  obtain ⟨hw', eX'⟩ := key t' hT'.2.2
  have hmem := (stateStepDiagram_mem (k := k) (s := s)
    (mirrorLayer ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n)) hfw hd
    ((layerMirrorEquiv _).toFun t) ((layerMirrorEquiv _).toFun t') (by
      refine (layerDegree_layerMirrorEquiv _ t').trans
        (Eq.trans ?_ (congrArg (· + 1) (layerDegree_layerMirrorEquiv _ t).symm))
      omega)).1
  have eA : ∀ u : CrossingState y.colour x.colour, nodeWord (2 * s)
      (stateLetters s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) u) =
        crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (u.1 : ℕ) :=
    fun u => nodeWord_crossingLetters hp
  have eM : ∀ u : CrossingState y.colour x.colour, nodeWord (2 * s) (stateLetters s
      (mirrorLayer ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n))
        ((layerMirrorEquiv _).toFun u)) =
      crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (u.1 : ℕ) :=
    fun u => (congrArg (nodeWord (2 * s)) (stateLetters_layerMirrorEquiv s
      ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) u)).trans (eA u)
  rw [eM t, eM t'] at hmem
  show _ ∈ foamCells k M _ _ _
  rw [← hlam, ← eX, ← eX', layerFoam, eA t, eA t']
  exact mul_mem_cells (mul_mem_cells (retractUp_spec (k := k) respectsRelations _ _ hw).1
    (diagramFoam_mem (Submodule.smul_mem _ r hmem)))
    (retractUp_spec (k := k) respectsRelations _ _ hw').2.1

omit [CharZero k] in
/-- The foam of a step of a mirrored layer between its words is the foam of the layer. -/
theorem layerFoam_of_states {l : LinkLayer n} {t t' : LayerState l} {l' : LinkLayer n}
    {u u' : LayerState l'} {R : k}
    (e : (⟨l', u, u'⟩ : Σ l : LinkLayer n, LayerState l × LayerState l) =
      ⟨mirrorLayer l, (layerMirrorEquiv l).toFun t, (layerMirrorEquiv l).toFun t'⟩) :
    retractUp k M (nodeWord (2 * s) (stateLetters s l' u))
          (stageWeight s (l'.dom Strand.reverse PEmpty.elim)) *
        diagramFoam M k (stageWeight s (l'.dom Strand.reverse PEmpty.elim))
          (R • stateStepDiagram k s l' u u') *
        retractDown k M (nodeWord (2 * s) (stateLetters s l' u'))
          (stageWeight s (l'.dom Strand.reverse PEmpty.elim)) =
      layerFoam k s M l R t t' := by
  cases e
  have hdom : (mirrorLayer l).dom Strand.reverse PEmpty.elim =
      l.dom Strand.reverse PEmpty.elim := by
    obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals rfl
  simp only [Equiv.toFun_as_coe, stateLetters_layerMirrorEquiv, hdom, layerFoam]

/-- A tuple of the mirror diagram at a place against its mirror image there. -/
theorem mirrorStateEquiv_symm_spec {D : LinkDiagram n} (τ τ' : PathState (mirrorDiagram D).1)
    (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length) :
    layerDegree _ (τ ⟨c, hc⟩) = -layerDegree _ ((mirrorStateEquiv D.1).symm τ c) ∧
      (τ' ⟨c, hc⟩ = τ ⟨c, hc⟩ ↔
        (mirrorStateEquiv D.1).symm τ' c = (mirrorStateEquiv D.1).symm τ c) ∧
      (⟨_, τ ⟨c, hc⟩, τ' ⟨c, hc⟩⟩ : Σ l : LinkLayer n, LayerState l × LayerState l) =
        ⟨mirrorLayer (D.1[(c : ℕ)]'c.isLt),
          (layerMirrorEquiv _).toFun ((mirrorStateEquiv D.1).symm τ c),
          (layerMirrorEquiv _).toFun ((mirrorStateEquiv D.1).symm τ' c)⟩ := by
  obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
  obtain ⟨σ', rfl⟩ := (mirrorStateEquiv D.1).surjective τ'
  simp only [Equiv.symm_apply_apply]
  exact ⟨layerDegree_mirrorStateEquiv D.1 σ c hc, mirrorStateEquiv_apply_eq_iff D.1 σ' σ c hc,
    mirrorStateEquiv_states D.1 σ σ' c hc⟩

/-- The thick words around a crossing at any tuple of the mirror diagram. -/
theorem thickWord_around_mirrorLayer (hn : 0 < n) {D : LinkDiagram n} (hf : FitsStage s D.1)
    (τ : PathState (mirrorDiagram D).1)
    (hτ : ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i))
    (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length)
    (hcross : ∃ t : LayerState (D.1[(c : ℕ)]'c.isLt),
      layerDegree _ t ≠ layerDegree _ ((mirrorStateEquiv D.1).symm τ c))
    {pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hW : nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ) =
      pre ++ nodeWord (2 * s) (stateLetters s _ (τ ⟨c, hc⟩)) ++ suf)
    (hsuf : suf = nodeWord (2 * s) (beforeLetters s (mirrorDiagram D).1 τ ⟨c, hc⟩)) :
    let S := diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ)
    let mu := stageWeight s (((mirrorDiagram D).1[(c : ℕ)]'hc).dom Strand.reverse PEmpty.elim)
    let A := nodeWord (2 * s) (stateLetters s _ (τ ⟨c, hc⟩))
    thickWord suf (stageWeight s ([] : List (Strand n))) =
        wordsBefore S (stageIndex s D.1 c) ∧
      thickWord pre (wordAct (act (glRoot (2 * s))) (plainWord A) mu) =
        wordsFrom S (stageIndex s D.1 c + 1) := by
  obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
  simp only [Equiv.symm_apply_apply] at hτ hcross ⊢
  exact ⟨(thickWord_around_layer hn hf σ hτ c hc hcross hW hsuf).1,
    (thickWord_around_layer hn hf σ hτ c hc hcross hW hsuf).2.2⟩

variable {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)

/-- The units of the layers of a diagram. -/
theorem exists_layerUnits (hn : 0 < n) (hnM : n ≤ M) (D : LinkDiagram n) (hf : FitsStage s D.1)
    (R : ∀ c : Fin D.1.length,
      LayerState (D.1[(c : ℕ)]'c.isLt) → LayerState (D.1[(c : ℕ)]'c.isLt) → k) :
    ∃ w : ∀ c : Fin D.1.length,
      LayerState (D.1[(c : ℕ)]'c.isLt) → LayerState (D.1[(c : ℕ)]'c.isLt) → kˣ,
      ∀ (c : Fin D.1.length) (t t' : LayerState (D.1[(c : ℕ)]'c.isLt)), R c t t' ≠ 0 →
      layerDegree _ t = layerDegree _ t' + 1 →
      ∀ (L : TokenLayer n) (T T' : TokenLayer.State L),
        (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
          ⟨_, (layerStateEquiv s _).toFun t ⟨0, length_layerTokens_pos s _⟩,
            (layerStateEquiv s _).toFun t' ⟨0, length_layerTokens_pos s _⟩⟩ →
        ∀ (hT : TokenLayer.Fitting L T) (hT' : TokenLayer.Fitting L T')
          (hm : ((TokenLayer.dom L).map tokenLabel).sum ≤ M)
          (hρ : layerFoam k s M (D.1[(c : ℕ)]'c.isLt) (R c t t') t t' ∈ cells k (webAct M)
            FoamGen.reg FoamGen.dom FoamGen.cod (some ((TokenLayer.dom L).map tokenLabel))
            (TokenLayer.word L T) (TokenLayer.word L T'))
          (P : MvPolynomial (TokenLayer.pieceWeb L T (.inr (.inr ()))).Var k),
          foamQuotMap (wordAct_layer hn hnM L T hT) (wordAct_layer hn hnM L T' hT') hx hm n
              (layerFoam k s M (D.1[(c : ℕ)]'c.isLt) (R c t t') t t') hρ
              (bimoduleClass _ n (layerPieceHom hn hnM L T hT (.inr (.inr ())) P)) =
            bimoduleClass _ n (layerPieceHom hn hnM L T' hT' (.inr (.inr ()))
              (TokenLayer.pieceStep (fun a b pos v v' =>
                  (w c t t' : k) • crossingDifferential k n a b pos v v') L T T' (.inr (.inr ()))
                (Finsupp.single ∅ P) ∅)) := by
  classical
  choose w hw using fun (c : Fin D.1.length) (t t' : LayerState (D.1[(c : ℕ)]'c.isLt))
      (hr : R c t t' ≠ 0) (hd : layerDegree _ t = layerDegree _ t' + 1) =>
    exists_layerUnit (hz := hx) hn hnM _ (hf _ (List.getElem_mem c.isLt)).1
      (IsTanglePath.even_dom D.2 Even.zero _ (List.getElem_mem c.isLt)) hr t t' hd
  refine ⟨fun c t t' => if h : R c t t' ≠ 0 ∧ layerDegree _ t = layerDegree _ t' + 1 then
    w c t t' h.1 h.2 else 1, fun c t t' hr hd L T T' e hT hT' hm hρ P => ?_⟩
  simp only [dif_pos (And.intro hr hd)]
  exact hw c t t' hr hd L T T' e hT hT' hm hρ P

/-- Between values at tuples of which one does not fit every map is zero. -/
theorem map_value_eq_zero {D : LinkDiagram n} (hD : ∀ l ∈ D.1, IsForwardLayer l)
    (hf : FitsStage s D.1) (hL : 0 < (stageLayers s D.1).length)
    {τ τ' : PathState (mirrorDiagram D).1} {ε : ZMod 2} {d d' : ℤ} {A B : Type} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] (g : A →ₗ[k] B)
    (v : A ≃ₗ[k] homologyPart (splitTerms (stageSplit D hD hf hL k)
      (stageTupleEquiv D hD hf hL k τ)) MarkedWeb.varDegree ε 0 d)
    (v' : B ≃ₗ[k] homologyPart (splitTerms (stageSplit D hD hf hL k)
      (stageTupleEquiv D hD hf hL k τ')) MarkedWeb.varDegree ε 0 d')
    (hnot : (¬ ∀ i, TokenLayer.Fitting _
        (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)) ∨
      ¬ ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ') i))
    (y : A) : v' (g y) = 0 := by
  rcases hnot with h | h
  · have := (subsingleton_of_not_fitting (k := k) hD hf hL τ ε d h).1
    rw [show y = 0 from v.injective (Subsingleton.elim _ _), map_zero, map_zero]
  · have := (subsingleton_of_not_fitting (k := k) hD hf hL τ' ε d' h).1
    exact Subsingleton.elim _ _

variable {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k M)} {ι : FoamationIso Φ}

/-- **One step on values.**  In forms of two summands a map that changes one layer and whose foam
of that layer acts on the middle as a unit times the differential acts on the values of the stage
as that unit times the step of the family, with the sign of the degrees before the layer. -/
theorem IsFoamation.stageValue_pathStep (h : IsFoamation M Φ) (hι : IsCoherent ι)
    (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k
      (stageWeight s ([] : List (Strand n))))))) =
        some ((stageTokens (n := n) s []).map tokenLabel))
    (hl : ((stageTokens (n := n) s []).map tokenLabel).sum ≤ M) (hn : 0 < n) (hM : n ≤ M)
    {D : LinkDiagram n} (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
    (hL : 0 < (stageLayers s D.1).length) (ε : ZMod 2) (j : ℤ)
    {τ τ' : PathState (mirrorDiagram D).1} (c : Fin D.1.length)
    (hc : (c : ℕ) < (mirrorDiagram D).1.length)
    (hoff : ∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d)
    (hdeg : layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
      layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1)
    (hτ : ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i))
    (hτ' : ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ') i))
    {hw : ∀ τ, stageWeight s ([] : List (Strand n)) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) = stageWeight s []}
    (φ : ∀ τ, pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ ≅
      (toKilled (k := k) n _ _).obj (glDivPowObj
        (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) _ _ (hw τ) (-pathDegree τ)))
    {R : k}
    {f : glDivPowObj (k := k) (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) _ _
        (hw τ) (-pathDegree τ) ⟶ glDivPowObj (k := k)
          (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ')) _ _ (hw τ') (-pathDegree τ')}
    {pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)} {hcell : _}
    (hsuf : suf = nodeWord (2 * s) (beforeLetters s (mirrorDiagram D).1 τ ⟨c, hc⟩))
    (hA : nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ) =
      pre ++ nodeWord (2 * s) (stateLetters s _ (τ ⟨c, hc⟩)) ++ suf)
    (hA' : nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ') =
      pre ++ nodeWord (2 * s) (stateLetters s _ (τ' ⟨c, hc⟩)) ++ suf)
    (hsufwt : stageWeight s ([] : List (Strand n)) + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) suf =
      stageWeight s (((mirrorDiagram D).1[(c : ℕ)]'hc).dom Strand.reverse PEmpty.elim))
    (hg : (φ τ).inv ≫ pathMap k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ'
        (layerStepFamily τ τ' ⟨c, hc⟩) ≫ (φ τ').hom = (toKilled n _ _).map f)
    (hfe : divEntry f = KacMoody.divIdem
        (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) _ _ (hw τ) ≫
      cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s)))
          (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) _ _ (hw τ))
        (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s)))
          (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ')) _ _ (hw τ'))
        (whisk k (plainWord pre) (plainWord suf)
          (R • stateStepDiagram k s _ (τ ⟨c, hc⟩) (τ' ⟨c, hc⟩))) hcell ≫
      KacMoody.divIdem (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ')) _ _ (hw τ'))
    {u : k}
    (hu : ∀ (L : TokenLayer n) (T T' : TokenLayer.State L),
      (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
        ⟨_, (layerStateEquiv s _).toFun ((mirrorStateEquiv D.1).symm τ c)
            ⟨0, length_layerTokens_pos s _⟩,
          (layerStateEquiv s _).toFun ((mirrorStateEquiv D.1).symm τ' c)
            ⟨0, length_layerTokens_pos s _⟩⟩ →
      ∀ (hT : TokenLayer.Fitting L T) (hT' : TokenLayer.Fitting L T')
        (hm : ((TokenLayer.dom L).map tokenLabel).sum ≤ M)
        (hρ : layerFoam k s M (D.1[(c : ℕ)]'c.isLt) R ((mirrorStateEquiv D.1).symm τ c)
            ((mirrorStateEquiv D.1).symm τ' c) ∈ cells k (webAct M) FoamGen.reg FoamGen.dom
          FoamGen.cod (some ((TokenLayer.dom L).map tokenLabel)) (TokenLayer.word L T)
          (TokenLayer.word L T'))
        (P : MvPolynomial (TokenLayer.pieceWeb L T (.inr (.inr ()))).Var k),
        foamQuotMap (wordAct_layer hn hM L T hT) (wordAct_layer hn hM L T' hT') hx hm n
            (layerFoam k s M (D.1[(c : ℕ)]'c.isLt) R ((mirrorStateEquiv D.1).symm τ c)
              ((mirrorStateEquiv D.1).symm τ' c)) hρ
            (bimoduleClass _ n (layerPieceHom hn hM L T hT (.inr (.inr ())) P)) =
          bimoduleClass _ n (layerPieceHom hn hM L T' hT' (.inr (.inr ()))
            (TokenLayer.pieceStep (fun a b pos v v' =>
                u • crossingDifferential k n a b pos v v') L T T' (.inr (.inr ()))
              (Finsupp.single ∅ P) ∅)))
    (hbd : WordBounded M
      (plainWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)))
      (stageWeight s ([] : List (Strand n))))
    (hbd' : WordBounded M
      (plainWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ')))
      (stageWeight s ([] : List (Strand n))))
    {hW : wordAct (webAct M) (thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
        (stageWeight s ([] : List (Strand n))))
        (some ((stageTokens (n := n) s []).map tokenLabel)) =
      some ((stageTokens (n := n) s []).map tokenLabel)}
    {hW' : wordAct (webAct M)
        (thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ'))
          (stageWeight s ([] : List (Strand n))))
        (some ((stageTokens (n := n) s []).map tokenLabel)) =
      some ((stageTokens (n := n) s []).map tokenLabel)}
    (hWτ : thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
        (stageWeight s ([] : List (Strand n))) =
      stageWord _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ)))
    (hWτ' : thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ'))
        (stageWeight s ([] : List (Strand n))) =
      stageWord _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ')))
    (y : (h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).obj
      (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ))
    (x' : ColouredKR.Total (mappedResolution n (stageKill D k) (stageDiagramPlaces D hD hf hL k)
      (stageTupleEquiv D hD hf hL k τ)))
    (hqx : (stageValue (isTokenPath_stageLayers D.2 hf) hL hτ hn hM n hWτ hW
        (wordStageEquiv (isTokenPath_stageLayers D.2 hf) hL _ hτ hn hM hWτ hW) ε
        (j - -pathDegree τ)
        (h.thickValueEquiv ha ha (RingHom.ker constantCoeff) hx hl ε j hι (hw τ) hbd hW
          (-pathDegree τ)
          ((h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).map
            (φ τ).hom y))).1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage (isTokenPath_stageLayers D.2 hf)
        hL (exists_fitting_stageLayers s D.1 hD) k n _ hτ) x')) :
    (stageValue (isTokenPath_stageLayers D.2 hf) hL hτ' hn hM n hWτ' hW'
        (wordStageEquiv (isTokenPath_stageLayers D.2 hf) hL _ hτ' hn hM hWτ' hW') ε
        (j - -pathDegree τ')
        (h.thickValueEquiv ha ha (RingHom.ker constantCoeff) hx hl ε j hι (hw τ') hbd' hW'
          (-pathDegree τ')
          ((h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).map (φ τ').hom
            ((h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).map
              (pathMap k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ'
                (layerStepFamily τ τ' ⟨c, hc⟩)) y)))).1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage (isTokenPath_stageLayers D.2 hf)
          hL (exists_fitting_stageLayers s D.1 hD) k n _ hτ')
        ((u * ((∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
            (stageDiagramPlaces D hD hf hL k l).degree
              (stageTupleEquiv D hD hf hL k τ l)).negOnePow : ℤ)) •
          mappedStep n (crossingDifferential k n) (stageKill D k)
            (stageDiagramPlaces D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)
            (stageTupleEquiv D hD hf hL k τ') x')) := by
  have hoff' : ∀ d ≠ (⟨c, hc⟩ : Fin (mirrorDiagram D).1.length), τ' d = τ d := fun d hd =>
    (mirrorStateEquiv_symm_spec τ τ' ⟨d, lt_of_lt_of_eq d.isLt (List.length_map mirrorLayer)⟩
      d.isLt).2.1.2 (hoff _ fun e => hd (Fin.ext (congrArg Fin.val e :)))
  have hdeg' : layerDegree _ (τ' ⟨c, hc⟩) = layerDegree _ (τ ⟨c, hc⟩) + 1 :=
    (mirrorStateEquiv_symm_spec τ' τ c hc).1.trans
      (Eq.trans (by omega) (congrArg (· + 1) (mirrorStateEquiv_symm_spec τ τ' c hc).1.symm))
  have key := h.thickValueEquiv_pathMap ha ha (RingHom.ker constantCoeff) hx hl ε j hι
    (isForwardLayer_mirrorDiagram hD) (fitsStage_mirrorDiagram (s := s) (D := D) hf) φ hoff' hdeg'
    hA hA' hsufwt hbd hbd' hW hW' hg hfe y
  have hρ := layerFoam_mem (k := k) (M := M) hn hM _ (hD _ (List.getElem_mem c.isLt))
    (hf _ (List.getElem_mem c.isLt)).1
    (IsTanglePath.even_dom D.2 Even.zero _ (List.getElem_mem c.isLt)) R _ _ hdeg
    _ _ _ (stageIndex_states s D.1 _ _ c) (hτ _) (hτ' _)
  refine stageValue_foam (isTokenPath_stageLayers D.2 hf) hL
    (exists_fitting_stageLayers s D.1 hD) (c := stageIndex s D.1 c) ?_ hτ hτ' hn hM hWτ hWτ' ?_
    (hg := key.fst) (hρ := hρ) (hm := ?_) ?_ ?_ ε ?_ _ _ key.snd x' hqx
  · obtain ⟨e₁, e₂, -⟩ := diagramStateEquiv_apply s D.1 hD ((mirrorStateEquiv D.1).symm τ')
      ((mirrorStateEquiv D.1).symm τ)
    intro i hi
    by_cases hm : i ∈ Set.range (stageIndex s D.1)
    · obtain ⟨d, rfl⟩ := hm
      exact (e₂ d).2 (hoff d fun e => hi (congrArg _ e))
    · exact (e₁ i hm).1
  · rw [(diagramStateEquiv_apply s D.1 hD _ ((mirrorStateEquiv D.1).symm τ)).2.2 c,
      (diagramStateEquiv_apply s D.1 hD _ ((mirrorStateEquiv D.1).symm τ')).2.2 c]
    omega
  · rw [← tokensAt_eq_dom (isTokenPath_stageLayers D.2 hf) _ (stageIndex s D.1 c).isLt]
    exact (sum_eq_of_wordAct_webAct (wordAct_wordsBefore hn hM (isTokenPath_stageLayers D.2 hf) _
      hτ (stageIndex s D.1 c) (stageIndex s D.1 c).isLt.le)).trans_le hl
  · obtain ⟨hb, hfrom⟩ := thickWord_around_mirrorLayer hn hf τ hτ c hc
      ⟨(mirrorStateEquiv D.1).symm τ' c, by omega⟩ hA hsuf
    exact congr (congrArg₂ (fun P U => ⇑(whisk k P U)) hfrom hb)
      (layerFoam_of_states (mirrorStateEquiv_symm_spec τ τ' c hc).2.2)
  · exact fun P => hu _ _ _ (stageIndex_states s D.1 _ _ c) (hτ _) (hτ' _) _ _ P
  · have e := Finset.sum_sub_distrib (s := Finset.univ) (fun i => layerDegree _ (τ' i))
      (fun i => layerDegree _ (τ i))
    rw [Fintype.sum_eq_single (⟨c, hc⟩ : Fin (mirrorDiagram D).1.length)
      fun d hd => by rw [hoff' d hd, sub_self]] at e
    simp only [pathDegree]
    omega

/-- **The values and the units of the steps.**  The summands of the mirror diagram have values on
which the maps that change one layer are, up to a unit of the layer and the two states and the
sign of the degrees before it, the steps of the family of the stage. -/
theorem IsFoamation.exists_pathSteps (h : IsFoamation M Φ) (hι : IsCoherent ι)
    (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k
      (stageWeight s ([] : List (Strand n))))))) =
        some ((stageTokens (n := n) s []).map tokenLabel))
    (hl : ((stageTokens (n := n) s []).map tokenLabel).sum ≤ M) (hn : 0 < n) (hM : n ≤ M)
    (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
    (hL : 0 < (stageLayers s D.1).length) (ε : ZMod 2) (j : ℤ) :
    ∃ (value : ∀ τ, (h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).obj
        (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ) ≃ₗ[k]
      homologyPart (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))
        MarkedWeb.varDegree ε 0 (j + pathDegree τ))
      (w : ∀ c : Fin D.1.length,
        LayerState (D.1[(c : ℕ)]'c.isLt) → LayerState (D.1[(c : ℕ)]'c.isLt) → kˣ),
      ∀ τ τ' (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length),
      (∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d) →
      layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
        layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1 →
      ∀ (y : (h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).obj
          (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ))
        (x' : ColouredKR.Total
          (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))),
        (value τ y).1 = Submodule.Quotient.mk x' →
        (value τ' ((h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).map
            (pathMap k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ'
              (layerStepFamily τ τ' ⟨c, hc⟩)) y)).1 =
          Submodule.Quotient.mk (((w c ((mirrorStateEquiv D.1).symm τ c)
              ((mirrorStateEquiv D.1).symm τ' c) : k) *
              ((∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
                (stageDiagramPlaces D hD hf hL k l).degree
                  (stageTupleEquiv D hD hf hL k τ l)).negOnePow : ℤ)) •
            splitStep (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)
              (stageTupleEquiv D hD hf hL k τ') x') := by
  classical
  have σ₀ : PathState D.1 :=
    (diagramStateEquiv s D.1).symm fun c => (exists_fitting_stageLayers s D.1 hD c).choose
  have hlen : ∀ c : Fin D.1.length, (c : ℕ) < (mirrorDiagram D).1.length :=
    fun c => c.isLt.trans_eq (List.length_map mirrorLayer).symm
  refine Exists.elim (exists_pathForm (k := k) (s := s) (mirrorDiagram D).1 [] []
    (mirrorDiagram D).2 (isForwardLayer_mirrorDiagram hD)
    (fitsStage_mirrorDiagram (s := s) (D := D) hf) Even.zero) fun hw e₁ => e₁.elim fun φ e₂ =>
      e₂.elim fun r hform => ?_
  choose value hvalue using fun τ =>
    h.exists_pathValue hx hι ha hl hn hM D hD hf hL ε j τ (hw τ) (φ τ)
  let R : ∀ c : Fin D.1.length,
      LayerState (D.1[(c : ℕ)]'c.isLt) → LayerState (D.1[(c : ℕ)]'c.isLt) → k := fun c t t' =>
    r ⟨c, hlen c⟩ (mirrorStateEquiv D.1 (Function.update σ₀ c t) ⟨c, hlen c⟩)
      (mirrorStateEquiv D.1 (Function.update σ₀ c t') ⟨c, hlen c⟩)
  refine Exists.elim (exists_layerUnits hx hn hM D hf R) fun w hwu => ?_
  refine ⟨value, w, fun τ τ' c hc hoff hdeg y x' hy => ?_⟩
  by_cases hfit : (∀ i, TokenLayer.Fitting _
      (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)) ∧
      ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ') i)
  swap
  · refine (?_ : (_ : _ ⧸ _) = 0).trans
      (mk_splitStep_stage_eq_zero hD hf hL (not_and_or.1 hfit) (value τ y) hy _).symm
    exact congrArg Subtype.val
      (map_value_eq_zero hD hf hL _ (value τ) (value τ') (not_and_or.1 hfit) y)
  have hτ := hfit.1
  have hτ' := hfit.2
  have hoff' : ∀ d ≠ (⟨c, hc⟩ : Fin (mirrorDiagram D).1.length), τ' d = τ d := fun d hd =>
    (mirrorStateEquiv_symm_spec τ τ' ⟨d, d.isLt.trans_eq (List.length_map mirrorLayer)⟩
      d.isLt).2.1.2 (hoff _ fun e => hd (Fin.ext (congrArg Fin.val e :)))
  have hdeg' : layerDegree _ (τ' ⟨c, hc⟩) = layerDegree _ (τ ⟨c, hc⟩) + 1 :=
    (mirrorStateEquiv_symm_spec τ' τ c hc).1.trans
      (Eq.trans (by omega) (congrArg (· + 1) (mirrorStateEquiv_symm_spec τ τ' c hc).1.symm))
  refine Exists.elim (hform τ τ' ⟨c, hc⟩ hoff' hdeg') fun f h₁ => h₁.elim fun pre h₂ =>
    h₂.elim fun suf h₃ => h₃.elim fun hcell h₄ => ?_
  have sp := mirrorWord_spec (M := M) hn hM hf τ hτ
  have sp' := mirrorWord_spec (M := M) hn hM hf τ' hτ'
  have he : ∀ ρ : PathState (mirrorDiagram D).1,
      mirrorStateEquiv D.1 (Function.update σ₀ c ((mirrorStateEquiv D.1).symm ρ c)) ⟨c, hlen c⟩ =
        ρ ⟨c, hc⟩ := fun ρ =>
    (mirrorStateEquiv_symm_spec ρ _ c hc).2.1.2
      (by rw [Equiv.symm_apply_apply, Function.update_self])
  refine (hvalue τ' hτ' sp'.1 sp'.2.1 sp'.2.2 _ _).2
    (h.stageValue_pathStep hx hι ha hl hn hM hD hf hL ε j c hc hoff hdeg hτ hτ' φ h₄.2.1 h₄.2.2.1
      h₄.2.2.2.1 h₄.2.2.2.2.1 h₄.2.2.2.2.2.1 h₄.2.2.2.2.2.2 (fun L T T' e => ?_) sp.1 sp'.1
      sp.2.2 sp'.2.2 y x' ((hvalue τ hτ sp.1 sp.2.1 sp.2.2 y x').1 hy))
  have eR : R c _ _ = r ⟨c, hc⟩ (τ ⟨c, hc⟩) (τ' ⟨c, hc⟩) :=
    congrArg₂ (r ⟨c, hc⟩) (he τ) (he τ')
  have hu := hwu c _ _ (eR.trans_ne h₄.1) hdeg L T T' e
  rw [eR] at hu
  exact hu

end FoamCat

end
