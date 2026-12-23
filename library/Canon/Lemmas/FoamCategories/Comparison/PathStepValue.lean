/-
The steps between tuples of states on the values of the functor of the factorizations.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramForms
import Canon.Lemmas.FoamCategories.Comparison.ModelDifferential
import Canon.Lemmas.FoamCategories.Comparison.WhiskeredSteps

/-!
# Steps of a diagram in the model

In the form of the summands of a diagram a step between two tuples of states is the cup or the
cap of one layer with the words of the other layers beside it, cut down by idempotents.  So
between the values at thick words the functor of the factorizations takes it to the map of the
foam of that cup or cap between the thick words of its layer, with the thick words of the other
layers written beside it.

* `FoamCat.stateStepDiagram_mem`: the diagram of a step lies between the words of its layer, in
  the degree of a step.
* `FoamCat.IsFoamation.thickValueEquiv_step`: **a step acts by the whiskered foam of its layer**.
* `FoamCat.IsFoamation.thickValueEquiv_pathMap`: the same for the step of a diagram at one layer.
-/

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody
  Diagram.Layered

noncomputable section

namespace FoamCat

universe u

/-- The diagram of a step of a layer lies between the words of its two states, and its degree is
that of a step. -/
theorem stateStepDiagram_mem {k : Type u} [Field k] {n s : ℕ} :
    ∀ (l : LinkLayer n), IsForwardLayer l → (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
      ∀ t t' : LayerState l, layerDegree l t' = layerDegree l t + 1 →
    stateStepDiagram k s l t t' ∈
        glCells k (stageWeight s (l.dom Strand.reverse PEmpty.elim))
          (plainWord (nodeWord (2 * s) (stateLetters s l t)))
          (plainWord (nodeWord (2 * s) (stateLetters s l t'))) ∧
      stateStepDiagram k s l t t' ∈ PreCell.homogeneousPart k (glDegree (2 * s))
        (divShift (QuantumGroup.glCartan (2 * s)) (nodeWord (2 * s) (stateLetters s l t)) -
          divShift (QuantumGroup.glCartan (2 * s)) (nodeWord (2 * s) (stateLetters s l t')) + 1)
  | (_, .inl f, _), _, _, _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, _, _, h => absurd h (by simp [layerDegree])
  | (_, .inr (.inr (.inl _)), _), _, _, _, _, h => absurd h (by simp [layerDegree])
  | (p, .inr (.inr (.inr (x, y, over))), q), hl, hd, t, t', h => by
    simp only [Layer.dom, Piece.dom, List.length_append, List.length_cons, List.length_nil] at hd
    have hp : p.length < 2 * s - 1 := by omega
    have ht := t.2
    have ht' := t'.2
    have hd' : bif over then (t.1 : ℕ) = t'.1 + 1 else (t'.1 : ℕ) = t.1 + 1 := by
      cases over <;> simp [layerDegree, ColouredKR.signOf] at h ⊢ <;> omega
    have hD : stateStepDiagram k s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t t' =
        crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
          (stageWeight s (p ++ [x, y] ++ q)) := dif_pos hp
    have hW : ∀ t : CrossingState y.colour x.colour, nodeWord (2 * s)
        (stateLetters s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t) =
          crossingBlocks ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) :=
      fun t => nodeWord_crossingLetters hp
    rw [hD, hW t, hW t']
    refine ⟨crossingStepDiagram_mem ht ht' hd' _, ?_⟩
    have hco := coroot_stageWeight_forward (q := q) hp hl.1 hl.2
    have hone : (QuantumGroup.glCartan (2 * s)).d (⟨p.length, hp⟩ : Fin (2 * s - 1)) = 1 := by
      simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
        QuantumGroup.CartanDatum.ofSymm]
    have hroot := fun a b => (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot_root a b
    cases over <;> simp only [cond_true, cond_false] at hd' <;>
      simp only [crossingStepDiagram, cond_true, cond_false]
    · refine mem_homogeneousPart_of_eq (cupDiagram_mem_homogeneousPart (QuantumGroup.glCartan
        (2 * s)) hroot _ 1 ⟨p.length, hp⟩ _ _ (by push_cast [hco]; omega)) ?_
      rw [divShift_twoBlock, divShift_twoBlock, hone, hd',
        show y.colour + (t.1 + 1) - x.colour = y.colour + t.1 - x.colour + 1 by omega,
        Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
        Nat.choose_one_right]
      push_cast
      ring
    · refine mem_homogeneousPart_of_eq (capDiagram_mem_homogeneousPart (QuantumGroup.glCartan
        (2 * s)) hroot _ 1 ⟨p.length, hp⟩ _ _ (by push_cast [hco]; omega)) ?_
      rw [divShift_twoBlock, divShift_twoBlock, hone, hd',
        show y.colour + (t'.1 + 1) - x.colour = y.colour + t'.1 - x.colour + 1 by omega,
        Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
        Nat.choose_one_right]
      push_cast
      ring

variable {k : Type} [Field k] [CharZero k]

section Step

variable {m M : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)} {ι : FoamationIso Φ}
  {lam mu : Fin m → ℤ} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) = some l)
  (hb : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k mu)))) = some l') {n : ℕ}
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ)

/-- **A step acts by the whiskered foam of its layer.**  In forms of two objects at products of
divided powers, a map that is the class of a diagram between two blocks with the same blocks
beside it, cut down by the idempotents, acts between the values by the foam of that diagram
between the thick words of the blocks, with the other thick words beside it. -/
theorem IsFoamation.thickValueEquiv_step (h : IsFoamation M Φ) (hι : IsCoherent ι)
    {w w' pre A A' suf : List (ℤˣ × Fin (m - 1) × ℕ)}
    {hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu}
    {hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu}
    (hA : w = pre ++ A ++ suf) (hA' : w' = pre ++ A' ++ suf)
    (hbd : WordBounded M (plainWord w) lam) (hbd' : WordBounded M (plainWord w') lam)
    (hW : wordAct (webAct M) (thickWord w lam) (some l) = some l')
    (hW' : wordAct (webAct M) (thickWord w' lam) (some l) = some l') {t t' : ℤ}
    {D : GlCell k m} {nu : Fin m → ℤ} (hnu : wordAct (act (glRoot m)) (plainWord suf) lam = nu)
    (hD : D ∈ glCells k nu (plainWord A) (plainWord A'))
    (hd : D ∈ PreCell.homogeneousPart k (glDegree m)
      (divShift (QuantumGroup.glCartan m) A - divShift (QuantumGroup.glCartan m) A' + (t - t')))
    {X X' : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    (e : X ≅ (toKilled n lam mu).obj (glDivPowObj w lam mu hw t))
    (e' : X' ≅ (toKilled n lam mu).obj (glDivPowObj w' lam mu hw' t')) {g : X ⟶ X'}
    {f : glDivPowObj (k := k) w lam mu hw t ⟶ glDivPowObj (k := k) w' lam mu hw' t'}
    (hg : e.inv ≫ g ≫ e'.hom = (toKilled n lam mu).map f) {hN : _}
    (hf : divEntry f = KacMoody.divIdem w lam mu hw ≫
      cell (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w lam mu hw)
        (seqHom (relU (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m)) w' lam mu hw') (whisk k (plainWord pre) (plainWord suf) D) hN ≫
      KacMoody.divIdem w' lam mu hw')
    (y : (h.modelPiece (n := n) ha hb J hx hl ε j).obj X) :
    ∃ hρ : whisk k (thickWord pre (wordAct (act (glRoot m)) (plainWord A) nu))
          (thickWord suf lam)
          (retractUp k M A nu * diagramFoam M k nu D * retractDown k M A' nu) ∈
        cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) (thickWord w lam)
          (thickWord w' lam),
      (h.thickValueEquiv ha hb J hx hl ε j hι hw' hbd' hW' t'
          ((h.modelPiece (n := n) ha hb J hx hl ε j).map e'.hom
            ((h.modelPiece (n := n) ha hb J hx hl ε j).map g y))).1 =
        Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n _ hρ)
          (h.thickValueEquiv ha hb J hx hl ε j hι hw hbd hW t
            ((h.modelPiece (n := n) ha hb J hx hl ε j).map e.hom y)).1 := by
  have hγ : whisk k (plainWord pre) (plainWord suf) D ∈
      glCells k lam (plainWord w) (plainWord w') :=
    Hom₂.whisk_mem_cells_of_eq _ _ hnu (by simp [hA, plainWord_append])
      (by simp [hA', plainWord_append]) hD
  have hγd : whisk k (plainWord pre) (plainWord suf) D ∈ PreCell.homogeneousPart k (glDegree m)
      (divShift (QuantumGroup.glCartan m) w + t -
        (divShift (QuantumGroup.glCartan m) w' + t')) := by
    refine mem_homogeneousPart_of_eq (whisk_mem_homogeneousPart _ _ hd) ?_
    rw [hA, hA']
    simp only [divShift_append]
    ring
  have e₁ : w = pre ++ (A ++ suf) := hA.trans (List.append_assoc ..)
  have e₂ : w' = pre ++ (A' ++ suf) := hA'.trans (List.append_assoc ..)
  subst hnu
  have hwh := retractUp_whisk_retractDown (k := k) respectsRelations (lam := lam) (e₁ ▸ hbd)
    (e₂ ▸ hbd') hD
  rw [← e₁, ← e₂, plainWord_append (w := A), wordAct_append,
    show weightLabels M lam = some l from hι.eraseObject_obj.symm.trans ha] at hwh
  refine ⟨hwh.mem_cells (retract_diagramFoam_mem ha hι hbd hbd' hγ), ?_⟩
  have hsq : g ≫ e'.hom = e.hom ≫ (toKilled n lam mu).map f := (Iso.inv_comp_eq e).1 hg
  refine (congrArg (fun z => (h.thickValueEquiv ha hb J hx hl ε j hι hw' hbd' hW' t' z).1)
    ((ConcreteCategory.congr_hom
      ((Functor.map_comp _ g e'.hom).symm.trans
        ((congrArg (h.modelPiece (n := n) ha hb J hx hl ε j).map hsq).trans
          (Functor.map_comp _ _ _))) y))).trans ?_
  refine (h.thickValueEquiv_map ha hb J hx hl ε j hι hbd hbd' hW hW' f hγ hγd hf _).trans ?_
  exact LinearMap.congr_fun
    (congrArg (Koszul.Stabilisation.homologyMap J) (foamQuotMap_congr hW hW' hwh)) _

end Step

section Path

variable {n s M : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k M)}
  {ι : FoamationIso Φ} {ls : List (LinkLayer n)} {u v : List (Strand n)}
  {htp : IsTanglePath u ls v} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label
    (underObj (Φ.obj (glWeight k (stageWeight s u))))) = some l)
  (hb : eraseObject (FoamTwoCategory.label
    (underObj (Φ.obj (glWeight k (stageWeight s v))))) = some l')
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ)

/-- **The step at one layer of a sequence of layers on values.**  In the forms of `HasPathForm` it
is the foam of the multiple of the diagram of the step between the thick words of the layer, with
the thick words of the other layers beside it. -/
theorem IsFoamation.thickValueEquiv_pathMap (h : IsFoamation M Φ) (hι : IsCoherent ι)
    (hfwd : ∀ l ∈ ls, IsForwardLayer l) (hs : FitsStage s ls)
    {W : PathState ls → List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {hw : ∀ τ, stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W τ) = stageWeight s v}
    (φ : ∀ τ, pathTerm k s ls u v htp τ ≅ (toKilled (k := k) n _ _).obj
      (glDivPowObj (W τ) _ _ (hw τ) (-pathDegree τ)))
    {τ τ' : PathState ls} {i : Fin ls.length} (hoff : ∀ c ≠ i, τ' c = τ c)
    (hi : layerDegree _ (τ' i) = layerDegree _ (τ i) + 1)
    {pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hτ : W τ = pre ++ nodeWord (2 * s) (stateLetters s _ (τ i)) ++ suf)
    (hτ' : W τ' = pre ++ nodeWord (2 * s) (stateLetters s _ (τ' i)) ++ suf)
    (hsuf : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) suf =
      stageWeight s (ls[(i : ℕ)].dom Strand.reverse PEmpty.elim))
    (hbd : WordBounded M (plainWord (W τ)) (stageWeight s u))
    (hbd' : WordBounded M (plainWord (W τ')) (stageWeight s u))
    (hW : wordAct (webAct M) (thickWord (W τ) (stageWeight s u)) (some l) = some l')
    (hW' : wordAct (webAct M) (thickWord (W τ') (stageWeight s u)) (some l) = some l') {r : k}
    {f : glDivPowObj (k := k) (W τ) _ _ (hw τ) (-pathDegree τ) ⟶
      glDivPowObj (k := k) (W τ') _ _ (hw τ') (-pathDegree τ')} {hD : _}
    (hg : (φ τ).inv ≫ pathMap k s ls u v htp τ τ' (layerStepFamily τ τ' i) ≫ (φ τ').hom =
      (toKilled n _ _).map f)
    (hf : divEntry f = KacMoody.divIdem (W τ) _ _ (hw τ) ≫
      cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) (W τ) _ _ (hw τ))
        (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) (W τ') _ _ (hw τ'))
        (whisk k (plainWord pre) (plainWord suf)
          (r • stateStepDiagram k s _ (τ i) (τ' i))) hD ≫
      KacMoody.divIdem (W τ') _ _ (hw τ'))
    (y : (h.modelPiece (n := n) ha hb J hx hl ε j).obj (pathTerm k s ls u v htp τ)) :
    let mu := stageWeight s (ls[(i : ℕ)].dom Strand.reverse PEmpty.elim)
    let A := nodeWord (2 * s) (stateLetters s _ (τ i))
    let A' := nodeWord (2 * s) (stateLetters s _ (τ' i))
    ∃ hρ : whisk k (thickWord pre (wordAct (act (glRoot (2 * s))) (plainWord A) mu))
          (thickWord suf (stageWeight s u))
          (retractUp k M A mu * diagramFoam M k mu (r • stateStepDiagram k s _ (τ i) (τ' i)) *
            retractDown k M A' mu) ∈
        cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l)
          (thickWord (W τ) (stageWeight s u)) (thickWord (W τ') (stageWeight s u)),
      (h.thickValueEquiv ha hb J hx hl ε j hι (hw τ') hbd' hW' (-pathDegree τ')
          ((h.modelPiece (n := n) ha hb J hx hl ε j).map (φ τ').hom
            ((h.modelPiece (n := n) ha hb J hx hl ε j).map
              (pathMap k s ls u v htp τ τ' (layerStepFamily τ τ' i)) y))).1 =
        Koszul.Stabilisation.homologyMap J (foamQuotMap hW hW' hx hl n _ hρ)
          (h.thickValueEquiv ha hb J hx hl ε j hι (hw τ) hbd hW (-pathDegree τ)
            ((h.modelPiece (n := n) ha hb J hx hl ε j).map (φ τ).hom y)).1 := by
  intro mu A A'
  have hmu : wordAct (act (glRoot (2 * s))) (plainWord suf) (stageWeight s u) = mu :=
    (wordAct_plainWord _ suf _).trans hsuf
  have hmem := stateStepDiagram_mem (k := k) (s := s) _ (hfwd _ (List.getElem_mem i.isLt))
    (hs _ (List.getElem_mem i.isLt)).1 (τ i) (τ' i) hi
  have hdeg : -pathDegree τ - -pathDegree τ' = 1 := by
    have e : pathDegree τ' - pathDegree τ = layerDegree _ (τ' i) - layerDegree _ (τ i) := by
      rw [pathDegree, pathDegree, ← Finset.sum_sub_distrib]
      exact Fintype.sum_eq_single i fun c hc => by rw [hoff c hc, sub_self]
    omega
  have key := h.thickValueEquiv_step ha hb J hx hl ε j hι hτ hτ' hbd hbd' hW hW'
    (t := -pathDegree τ) (t' := -pathDegree τ') (D := r • stateStepDiagram k s _ (τ i) (τ' i))
    hmu (Submodule.smul_mem _ r hmem.1)
    (by rw [hdeg]; exact Submodule.smul_mem _ r hmem.2) (φ τ) (φ τ') hg hf y
  exact key

end Path

end FoamCat

end
